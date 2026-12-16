//========================================
//
// Copyright (c) 2026 PEZY Computing, K.K.
//
//========================================

//! The tests: `PzCoreBusTestBase` builds the testbench (the env and the
//! scoreboard `SB`, which the DUT's tests are made with) and
//! waits, at the end, for what the masters sent to reach the slaves; the
//! tests made from it run their sequences on every master at once. The
//! variations are specs of the base, registered with the tests under the
//! names the test modules start.

use std::cell::Cell;
use std::ops::Range;
use std::rc::Rc;

use pzvip_pzcorebus::{
    PzCoreBusCommand, PzCoreBusConfig, PzCoreBusItemHandle, PzCoreBusMasterSequencer,
};
use verald::prelude::*;
use verald::random::rand_fn;
use verald::tb::runtime::{Event, fork_scope};
use verald_vip_common::DelayConfig;

use crate::common::env::{PzCoreBusEnv, PzCoreBusEnvConfig};
use crate::common::scoreboard::{
    CsrBusAdapterScoreboard, CsrBusUpsizerScoreboard, DummySlaveScoreboard,
    ManyToOneSwitchScoreboard, OneToManySwitchScoreboard, PassThroughScoreboard,
    PzCoreBusScoreboard, WidthConverterScoreboard,
};
use crate::common::sequence::{
    REGIONS, RandomSequence, WriteReadSequence, ZeroByteEnableWriteSequence,
};

/// The requests of each master in [`RandomTest`].
pub const RANDOM_REQUESTS: u32 = 200;

/// The requests of each master in [`ZeroByteEnableWriteTest`].
pub const ZERO_BYTE_ENABLE_WRITES: u32 = 96;

/// The test's configuration, which the specs change.
pub struct Setup {
    pub env: PzCoreBusEnvConfig,
    /// The commands the random requests take, of the scoreboard's: all
    /// without ([`Only`]).
    pub only: Option<&'static [PzCoreBusCommand]>,
}

/// The base of the tests: the env, the scoreboard `SB`, and the masters'
/// sequencers; the slaves answer on their own.
#[component(test, base)]
pub struct PzCoreBusTestBase<SB: PzCoreBusScoreboard> {
    /// The DUT's scoreboard.
    pub scoreboard: Instance<SB>,
    masters: Vec<SequencerHandle<PzCoreBusMasterSequencer>>,
    /// Each master's longest atomic: the one its bus and every bus the DUT
    /// carries its requests onto take (a narrower bus behind a downsizer
    /// takes shorter atomics, a beat of its own at most).
    max_atomic_lengths: Vec<u32>,
    /// Each master's IDs (an m-to-1 switch returns the responses by them).
    ids: Vec<Range<u32>>,
    /// The commands of each master's random requests.
    commands: Vec<Vec<PzCoreBusCommand>>,
    /// On while the slaves have seen as many items as the masters: waited
    /// for before the end, so that what the masters sent has reached the
    /// slaves (a posted write ends on the master's side before it reaches
    /// the slave's).
    arrived: Event,
}

#[component(test, base)]
impl<SB: PzCoreBusScoreboard> Component for PzCoreBusTestBase<SB> {
    type Context = Setup;

    fn setup(setup_context: &mut SetupContext) -> Result<Setup, TestError> {
        Ok(Setup {
            env: PzCoreBusEnvConfig::from_setup(setup_context)?,
            only: None,
        })
    }

    fn build(scope: &Scope, setup: Setup) -> Result<Self, TestError> {
        let max_atomic_lengths = setup
            .env
            .masters
            .iter()
            .enumerate()
            .map(|(index, master)| {
                SB::destinations(&setup.env, index)
                    .into_iter()
                    .map(|slave| setup.env.slaves[slave].max_atomic_length())
                    .fold(master.max_atomic_length(), u32::min)
            })
            .collect();
        let commands = (0..setup.env.masters.len())
            .map(|index| {
                let mut commands = SB::commands(&setup.env, index);
                if let Some(only) = setup.only {
                    commands.retain(|command| only.contains(command));
                }
                commands
            })
            .collect();
        let ids = (0..setup.env.masters.len())
            .map(|index| SB::ids(&setup.env, index))
            .collect();
        let env: Instance<PzCoreBusEnv> = scope.create_instance("env", setup.env.clone())?;
        let scoreboard: Instance<SB> =
            scope.create_instance("scoreboard", SB::context(&setup.env))?;
        env.connect(&scoreboard);
        Ok(PzCoreBusTestBase {
            scoreboard,
            masters: env.master_sequencers(),
            max_atomic_lengths,
            ids,
            arrived: count_arrivals::<SB>(&env, &setup.env),
            commands,
        })
    }

    async fn post_run(&mut self, _run_context: &mut RunContext) -> Result<(), TestError> {
        // What is still going through the DUT.
        self.arrived.wait_on().await;
        Ok(())
    }
}

impl<SB: PzCoreBusScoreboard> PzCoreBusTestBase<SB> {
    /// The first of the `index`th master's regions: each master has
    /// `REGIONS` of its own.
    pub fn base_region(&self, index: usize) -> u64 {
        index as u64 * REGIONS
    }

    /// The `index`th master's longest atomic.
    pub fn max_atomic_length(&self, index: usize) -> u32 {
        self.max_atomic_lengths[index]
    }

    /// The `index`th master's IDs.
    pub fn ids(&self, index: usize) -> Range<u32> {
        self.ids[index].clone()
    }

    /// Runs `body` on every master at once, given the master's index and
    /// its sequencer; the first error ends them all and is returned.
    pub async fn run_on_masters(
        &self,
        body: impl AsyncFn(usize, &SequencerHandle<PzCoreBusMasterSequencer>) -> Result<(), TestError>,
    ) -> Result<(), TestError> {
        let body = &body;
        fork_scope(async |scope| {
            for (index, sequencer) in self.masters.iter().enumerate() {
                scope.fork(body(index, sequencer));
            }
        })
        .await
    }
}

/// Runs [`WriteReadSequence`] on every master.
#[component(test(base = PzCoreBusTestBase<SB>, run))]
pub struct WriteReadTest<SB: PzCoreBusScoreboard> {}

impl<SB: PzCoreBusScoreboard> WriteReadTest<SB> {
    async fn run(&mut self, _run_context: &mut RunContext) -> Result<(), TestError> {
        let base = &self.base;
        base.run_on_masters(async |index, sequencer| {
            WriteReadSequence::new(base.base_region(index))
                .start(sequencer)
                .await
        })
        .await
    }
}

/// Runs [`RandomSequence`] of `RANDOM_REQUESTS` requests on every master.
#[component(test(base = PzCoreBusTestBase<SB>, run))]
pub struct RandomTest<SB: PzCoreBusScoreboard> {}

impl<SB: PzCoreBusScoreboard> RandomTest<SB> {
    async fn run(&mut self, _run_context: &mut RunContext) -> Result<(), TestError> {
        let base = &self.base;
        base.run_on_masters(async |index, sequencer| {
            if base.commands[index].is_empty() {
                return Ok(());
            }
            RandomSequence::new(
                RANDOM_REQUESTS,
                base.max_atomic_length(index),
                base.ids(index),
                base.commands[index].clone(),
            )
            .start(sequencer)
            .await
        })
        .await
    }
}

/// Runs [`ZeroByteEnableWriteSequence`] of `ZERO_BYTE_ENABLE_WRITES`
/// requests on every master.
#[component(test(base = PzCoreBusTestBase<SB>, run))]
pub struct ZeroByteEnableWriteTest<SB: PzCoreBusScoreboard> {}

impl<SB: PzCoreBusScoreboard> ZeroByteEnableWriteTest<SB> {
    async fn run(&mut self, _run_context: &mut RunContext) -> Result<(), TestError> {
        self.base
            .run_on_masters(async |_, sequencer| {
                ZeroByteEnableWriteSequence::new(ZERO_BYTE_ENABLE_WRITES)
                    .start(sequencer)
                    .await
            })
            .await
    }
}

/// An event on while the slaves' monitors have seen as many items as the
/// masters'.
fn count_arrivals<SB: PzCoreBusScoreboard>(
    env: &PzCoreBusEnv,
    buses: &PzCoreBusEnvConfig,
) -> Event {
    let arrived = Event::new();
    // Nothing sent yet: all arrived.
    arrived.trigger();
    let counts = Rc::new(Cell::new((0usize, 0usize)));
    let update = |sent: Box<dyn Fn(&PzCoreBusItemHandle) -> usize>, seen: usize| {
        let (arrived, counts) = (arrived.clone(), counts.clone());
        move |item: &PzCoreBusItemHandle| {
            let (s, r) = counts.get();
            let (s, r) = (s + sent(item), r + seen);
            counts.set((s, r));
            if r >= s {
                if !arrived.is_on() {
                    arrived.trigger();
                }
            } else {
                arrived.reset();
            }
        }
    };
    for (index, master) in env.masters.iter().enumerate() {
        let buses = buses.clone();
        master.analysis_port().subscribe(update(
            Box::new(move |item| SB::slave_items(&buses, index, &item.borrow())),
            0,
        ));
    }
    for slave in &env.slaves {
        slave.analysis_port().subscribe(update(Box::new(|_| 0), 1));
    }
    arrived
}

/// Delays of 0 to 10 cycles, zero, short and long weighted 3, 2 and 1.
fn sample_delay() -> Knob<DelayConfig> {
    Knob::new(DelayConfig::new(0, 10).with_weights(3, 2, 1))
}

/// Delays on both sides of every bus, and the accepts low at rest.
pub struct Delay;

impl<SB: PzCoreBusScoreboard> Spec<PzCoreBusTestBase<SB>> for Delay {
    fn pre_build(&self, setup: &mut Setup) {
        let env = &mut setup.env;
        for config in env.masters.iter_mut().chain(env.slaves.iter_mut()) {
            config.request_start_delay = sample_delay();
            config.response_start_delay = sample_delay();
            config.response_delay = sample_delay();
            config.command_accept_delay = sample_delay();
            config.response_accept_delay = sample_delay();
            if config.is_memory() {
                config.data_delay = sample_delay();
                config.data_accept_delay = sample_delay();
            }
        }
        for config in &mut env.masters {
            config.default_response_accept = Knob::new(false);
        }
        for config in &mut env.slaves {
            config.default_data_accept = Knob::new(false);
        }
    }
}

/// Write data ending before its command: the masters' commands start late,
/// and the slaves accept them late.
pub struct DataFirst;

impl<SB: PzCoreBusScoreboard> Spec<PzCoreBusTestBase<SB>> for DataFirst {
    fn pre_build(&self, setup: &mut Setup) {
        let env = &mut setup.env;
        for config in &mut env.masters {
            config.request_start_delay = Knob::new(DelayConfig::new(4, 16));
        }
        for config in &mut env.slaves {
            config.default_command_accept = Knob::new(false);
            config.command_accept_delay = Knob::new(DelayConfig::new(4, 16));
        }
    }
}

/// The writes.
pub const WRITES: &[PzCoreBusCommand] = &[
    PzCoreBusCommand::Write,
    PzCoreBusCommand::WriteNp,
    PzCoreBusCommand::Broadcast,
];

/// The posted commands.
pub const POSTED: &[PzCoreBusCommand] = &[
    PzCoreBusCommand::Write,
    PzCoreBusCommand::Atomic,
    PzCoreBusCommand::Message,
    PzCoreBusCommand::Broadcast,
];

/// The random requests take the commands `.0` alone, of those the
/// scoreboard gives (a master of none of them sends nothing); the spec `S`
/// is applied too.
pub struct Only<S>(pub &'static [PzCoreBusCommand], pub S);

impl<SB: PzCoreBusScoreboard, S: Spec<PzCoreBusTestBase<SB>>> Spec<PzCoreBusTestBase<SB>>
    for Only<S>
{
    fn pre_build(&self, setup: &mut Setup) {
        self.1.pre_build(setup);
        setup.only = Some(self.0);
    }
}

/// The dummy slaves' responses of `SERROR` 0 and the data
/// `CUSTOM_SDATA_WORD` (`pzcorebus_dummy_slave_test.veryl`'s DUTs with
/// `SERROR: false`, `CUSTOM_SDATA: true` and that `SDATA_WORD`); the spec
/// `S` is applied too.
pub struct CustomResponse<S>(pub S);

/// The word of [`CustomResponse`]'s data.
pub const CUSTOM_SDATA_WORD: u32 = 0x1234_5678;

impl<S: Spec<PzCoreBusTestBase<DummySlaveScoreboard>>> Spec<PzCoreBusTestBase<DummySlaveScoreboard>>
    for CustomResponse<S>
{
    fn pre_build(&self, setup: &mut Setup) {
        self.0.pre_build(setup);
    }

    fn post_build(&self, test: &mut PzCoreBusTestBase<DummySlaveScoreboard>) {
        self.0.post_build(test);
        test.scoreboard
            .borrow_mut()
            .expect(false, Some(CUSTOM_SDATA_WORD));
    }
}

/// The slaves answer out of order, interleaving the responses on
/// MEMORY_H.
pub struct ResponseInterleaving;

impl<SB: PzCoreBusScoreboard> Spec<PzCoreBusTestBase<SB>> for ResponseInterleaving {
    fn pre_build(&self, setup: &mut Setup) {
        for config in &mut setup.env.slaves {
            // Only a solver's failure would stop it, on constraints that
            // always hold together.
            interleave_responses(config, ()).expect("the outstanding accesses");
        }
    }
}

/// A slave answering out of order: 10 to 20 non-posted accesses
/// outstanding, and from 10 to as many responses being sent; the
/// responses interleaved on MEMORY_H.
#[rand_fn]
fn interleave_responses(
    config: &mut PzCoreBusConfig,
    #[rand] outstanding_non_posted_accesses: u32,
    #[rand] outstanding_responses: u32,
) {
    #[constraint]
    let accesses = || {
        outstanding_non_posted_accesses >= 10;
        outstanding_non_posted_accesses <= 20;
    };
    #[constraint]
    let responses = || {
        outstanding_responses >= 10;
        outstanding_responses <= outstanding_non_posted_accesses;
    };

    config.in_order_response = false;
    config.outstanding_non_posted_accesses = outstanding_non_posted_accesses;
    config.outstanding_responses = outstanding_responses;
    config.enable_response_interleaving = config.is_memory_h();
}

// The tests of each scoreboard, under its name: a DUT's test module starts
// those of its scoreboard.
register_test!(
    PassThroughWriteRead,
    WriteReadTest<PassThroughScoreboard>,
    ()
);
register_test!(
    PassThroughWriteReadDelay,
    WriteReadTest<PassThroughScoreboard>,
    Delay
);
register_test!(
    PassThroughWriteReadDataFirst,
    WriteReadTest<PassThroughScoreboard>,
    DataFirst
);
register_test!(
    PassThroughWriteReadResponseInterleaving,
    WriteReadTest<PassThroughScoreboard>,
    ResponseInterleaving
);
register_test!(PassThroughRandom, RandomTest<PassThroughScoreboard>, ());
register_test!(
    PassThroughRandomDelay,
    RandomTest<PassThroughScoreboard>,
    Delay
);
register_test!(
    PassThroughRandomDataFirst,
    RandomTest<PassThroughScoreboard>,
    DataFirst
);
register_test!(
    PassThroughRandomResponseInterleaving,
    RandomTest<PassThroughScoreboard>,
    ResponseInterleaving
);

register_test!(
    WidthConverterRandom,
    RandomTest<WidthConverterScoreboard>,
    ()
);
register_test!(
    WidthConverterRandomDelay,
    RandomTest<WidthConverterScoreboard>,
    Delay
);
register_test!(
    WidthConverterRandomDataFirst,
    RandomTest<WidthConverterScoreboard>,
    DataFirst
);
register_test!(
    WidthConverterRandomResponseInterleaving,
    RandomTest<WidthConverterScoreboard>,
    ResponseInterleaving
);

register_test!(
    OneToManySwitchRandom,
    RandomTest<OneToManySwitchScoreboard>,
    ()
);
register_test!(
    OneToManySwitchRandomDelay,
    RandomTest<OneToManySwitchScoreboard>,
    Delay
);
register_test!(
    OneToManySwitchRandomDataFirst,
    RandomTest<OneToManySwitchScoreboard>,
    DataFirst
);
register_test!(
    OneToManySwitchRandomResponseInterleaving,
    RandomTest<OneToManySwitchScoreboard>,
    ResponseInterleaving
);

register_test!(
    ManyToOneSwitchRandom,
    RandomTest<ManyToOneSwitchScoreboard>,
    ()
);
register_test!(
    ManyToOneSwitchRandomDelay,
    RandomTest<ManyToOneSwitchScoreboard>,
    Delay
);
register_test!(
    ManyToOneSwitchRandomDataFirst,
    RandomTest<ManyToOneSwitchScoreboard>,
    DataFirst
);
register_test!(
    ManyToOneSwitchRandomResponseInterleaving,
    RandomTest<ManyToOneSwitchScoreboard>,
    ResponseInterleaving
);

register_test!(CsrBusAdapterRandom, RandomTest<CsrBusAdapterScoreboard>, ());
register_test!(
    CsrBusAdapterRandomDelay,
    RandomTest<CsrBusAdapterScoreboard>,
    Delay
);
register_test!(
    CsrBusAdapterRandomDataFirst,
    RandomTest<CsrBusAdapterScoreboard>,
    DataFirst
);
register_test!(
    CsrBusAdapterRandomResponseInterleaving,
    RandomTest<CsrBusAdapterScoreboard>,
    ResponseInterleaving
);
register_test!(
    CsrBusAdapterWriteRandom,
    RandomTest<CsrBusAdapterScoreboard>,
    Only(WRITES, ())
);
register_test!(
    CsrBusAdapterWriteRandomDelay,
    RandomTest<CsrBusAdapterScoreboard>,
    Only(WRITES, Delay)
);
register_test!(
    CsrBusAdapterZeroByteEnableWrite,
    ZeroByteEnableWriteTest<CsrBusAdapterScoreboard>,
    ()
);
register_test!(
    CsrBusAdapterZeroByteEnableWriteDelay,
    ZeroByteEnableWriteTest<CsrBusAdapterScoreboard>,
    Delay
);
register_test!(CsrBusUpsizerRandom, RandomTest<CsrBusUpsizerScoreboard>, ());
register_test!(
    CsrBusUpsizerRandomDelay,
    RandomTest<CsrBusUpsizerScoreboard>,
    Delay
);
register_test!(
    CsrBusUpsizerZeroByteEnableWrite,
    ZeroByteEnableWriteTest<CsrBusUpsizerScoreboard>,
    ()
);
register_test!(DummySlaveRandom, RandomTest<DummySlaveScoreboard>, ());
register_test!(
    DummySlaveRandomDelay,
    RandomTest<DummySlaveScoreboard>,
    Delay
);
register_test!(
    DummySlaveRandomDataFirst,
    RandomTest<DummySlaveScoreboard>,
    DataFirst
);
register_test!(
    DummySlaveMessageNp,
    RandomTest<DummySlaveScoreboard>,
    Only(&[PzCoreBusCommand::MessageNp], ())
);
register_test!(
    DummySlaveWithDataNpDelay,
    RandomTest<DummySlaveScoreboard>,
    Only(
        &[PzCoreBusCommand::WriteNp, PzCoreBusCommand::AtomicNp],
        Delay
    )
);
register_test!(
    DummySlavePostedRandom,
    RandomTest<DummySlaveScoreboard>,
    Only(POSTED, ())
);
register_test!(
    DummySlavePostedRandomDelay,
    RandomTest<DummySlaveScoreboard>,
    Only(POSTED, Delay)
);
register_test!(
    DummySlaveCustomResponseRandom,
    RandomTest<DummySlaveScoreboard>,
    CustomResponse(())
);
register_test!(
    DummySlaveCustomResponseRandomDelay,
    RandomTest<DummySlaveScoreboard>,
    CustomResponse(Delay)
);
