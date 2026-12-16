//========================================
//
// Copyright (c) 2026 PEZY Computing, K.K.
//
//========================================

use pzvip_pzcorebus::{
    PzCoreBusConfig, PzCoreBusContext, PzCoreBusItemHandle, PzCoreBusMasterAgent,
    PzCoreBusMasterSequencer, PzCoreBusParams, PzCoreBusSlaveAgent, PzCoreBusSlaveSequencer,
};
use verald::prelude::*;

/// A side of the DUT, as the VIP sees it: the VIP masters drive the DUT's
/// slave ports, the VIP slaves answer its master ports.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Side {
    Master,
    Slave,
}

impl Side {
    /// The prefix of the names the common testbench registers its buses
    /// under.
    pub fn prefix(self) -> &'static str {
        match self {
            Side::Master => "master",
            Side::Slave => "slave",
        }
    }
}

/// A bus of the testbench: its side and its index on that side. The
/// scoreboards' port IDs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BusPort {
    pub side: Side,
    pub index: usize,
}

impl BusPort {
    pub fn master(index: usize) -> Self {
        BusPort {
            side: Side::Master,
            index,
        }
    }

    pub fn slave(index: usize) -> Self {
        BusPort {
            side: Side::Slave,
            index,
        }
    }

    /// The name the bus is registered under: `master[<i>]` or `slave[<i>]`,
    /// as its agent is named.
    pub fn name(self) -> String {
        format!("{}[{}]", self.side.prefix(), self.index)
    }

    /// The name of one of its registrations (`<name>.<member>`). The VIP's
    /// configuration keeps the names as `&'static str`: the few names a
    /// test makes are leaked.
    pub fn member(self, member: &str) -> &'static str {
        Box::leak(format!("{}.{member}", self.name()).into_boxed_str())
    }
}

/// The agents' configurations, one per bus of each side.
#[derive(Clone)]
pub struct PzCoreBusEnvConfig {
    pub masters: Vec<PzCoreBusConfig>,
    pub slaves: Vec<PzCoreBusConfig>,
}

impl PzCoreBusEnvConfig {
    /// The configurations of the buses the common testbench registered:
    /// their numbers (`masters`, `slaves`) and each bus's configuration
    /// (`<name>.params`).
    pub fn from_setup(setup_context: &SetupContext) -> Result<Self, TestError> {
        let masters = setup_context.get::<u32>("masters")? as usize;
        let slaves = setup_context.get::<u32>("slaves")? as usize;
        let configs = |count: usize, port: fn(usize) -> BusPort| {
            (0..count)
                .map(|index| {
                    let port = port(index);
                    let params: PzCoreBusParams =
                        setup_context.get(&format!("{}.params", port.name()))?;
                    Ok(PzCoreBusConfig {
                        driver_if: port.member("driver_if"),
                        monitor_if: port.member("monitor_if"),
                        ..PzCoreBusConfig::from_params(&params)
                    })
                })
                .collect::<Result<Vec<_>, TestError>>()
        };
        Ok(PzCoreBusEnvConfig {
            masters: configs(masters, BusPort::master)?,
            slaves: configs(slaves, BusPort::slave)?,
        })
    }

    pub fn validate(&self) -> Result<(), TestError> {
        for config in self.masters.iter().chain(&self.slaves) {
            config
                .validate()
                .map_err(|e| TestError::new(e.to_string()))?;
        }
        Ok(())
    }
}

/// A VIP master agent on each of the DUT's slave ports, and a VIP slave
/// agent, answering on its own from its memory, on each of its master
/// ports.
#[component(env)]
pub struct PzCoreBusEnv {
    pub masters: Vec<Instance<PzCoreBusMasterAgent>>,
    pub slaves: Vec<Instance<PzCoreBusSlaveAgent>>,
}

#[component(env, passive)]
impl Component for PzCoreBusEnv {
    type Context = PzCoreBusEnvConfig;

    fn build(scope: &Scope, config: PzCoreBusEnvConfig) -> Result<Self, TestError> {
        config.validate()?;
        let masters = scope.create_instances::<PzCoreBusMasterAgent>(
            "master",
            config.masters.into_iter().map(PzCoreBusContext::from),
        )?;
        let slaves = scope.create_instances::<PzCoreBusSlaveAgent>(
            "slave",
            config.slaves.into_iter().map(PzCoreBusContext::from),
        )?;
        Ok(PzCoreBusEnv { masters, slaves })
    }
}

impl PzCoreBusEnv {
    /// Connects every agent's monitor to the scoreboard, the bus's port as
    /// the ID.
    pub fn connect<SB>(&self, scoreboard: &Instance<SB>)
    where
        SB: Component + Subscriber<PzCoreBusItemHandle, Id = BusPort>,
    {
        for (index, master) in self.masters.iter().enumerate() {
            master
                .analysis_port()
                .connect(scoreboard, BusPort::master(index));
        }
        for (index, slave) in self.slaves.iter().enumerate() {
            slave
                .analysis_port()
                .connect(scoreboard, BusPort::slave(index));
        }
    }

    pub fn master_sequencers(&self) -> Vec<SequencerHandle<PzCoreBusMasterSequencer>> {
        self.masters.iter().map(|m| m.sequencer_handle()).collect()
    }

    pub fn slave_sequencers(&self) -> Vec<SequencerHandle<PzCoreBusSlaveSequencer>> {
        self.slaves.iter().map(|s| s.sequencer_handle()).collect()
    }
}
