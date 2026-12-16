//========================================
//
// Copyright (c) 2026 PEZY Computing, K.K.
//
//========================================

//! The masters' sequences, after the VIP's example: writes, and reads of
//! what they wrote, checked through the slaves' memories.

use std::ops::Range;

use pzvip_pzcorebus::{
    CSR_COMMANDS, MEMORY_COMMANDS, PzCoreBusCommand, PzCoreBusConfig, PzCoreBusItem,
    PzCoreBusMasterSeqBase, PzCoreBusMasterSequence, PzCoreBusMasterSequencer, is_atomic_command,
    is_write_command,
};
use verald::bnum::cast::As;
use verald::bnum::types::U512;
use verald::prelude::*;
use verald::tb::runtime::fork_scope;
use verald_vip_common::IdPool;

/// The number of address regions (the address's bits above the low 16) a
/// master's [`WriteReadSequence`] uses; the master `i` uses the regions
/// from `i * REGIONS`, so that the masters' accesses do not overlap and
/// what is read back is what the master wrote. [`RandomSequence`] reads
/// nothing back, and takes any address.
pub const REGIONS: u64 = 64;

/// The regions of a master's writes and reads back: `0..WRITE_READ_REGIONS`
/// from its first; its random requests take the rest.
pub const WRITE_READ_REGIONS: u64 = 40;

/// Writes and reads back, in two rounds: 20 writes sent at once, then their
/// reads; 20 writes and reads back in parallel, each waiting for its
/// response. Each access has a region of its own. Then requests of every
/// command of the profile, 20 one at a time and 8 at once.
#[sequence(sequencer = PzCoreBusMasterSequencer, base = PzCoreBusMasterSeqBase)]
pub struct WriteReadSequence {
    /// The first region.
    base_region: u64,
}

impl Sequence for WriteReadSequence {
    async fn body(&mut self, run_context: &mut RunContext) -> Result<(), TestError> {
        let config = self.config();
        let base = self.base_region;
        let mut writes = Vec::new();
        for region in 0..20 {
            writes.push(self.send(write_request(&config, base + region)?).await?);
        }
        for write in &writes {
            write.end_event().wait_on().await;
        }
        let mut reads = Vec::new();
        for write in &writes {
            let read = {
                let write = write.borrow();
                self.request(PzCoreBusCommand::Read, write.address, write.length)?
            };
            reads.push(self.send(read).await?);
        }
        for (write, read) in writes.iter().zip(&reads) {
            read.end_event().wait_on().await;
            compare(&config, &write.borrow(), &read.borrow(), run_context);
        }

        let sequencer = &self.sequencer_handle().clone();
        let parent: &Self = self;
        fork_scope(async |scope| {
            for region in 20..40 {
                scope.fork(async move {
                    WriteReadAccess::new(base + region)
                        .start_from(sequencer, parent)
                        .await
                });
            }
        })
        .await?;

        // Requests of every command of the profile, in the regions the
        // writes and reads back do not use.
        let all = commands(&config).to_vec();
        let (first, last) = (base + WRITE_READ_REGIONS, base + REGIONS);
        let random_request = || {
            let mut item = PzCoreBusItem::master();
            randomize_with!(item, &config, {
                command.inside({ all.clone() });
                address >> 16 >= { first };
                address >> 16 < { last };
                address & 0xffff <= 0xff00;
            })
            .map_err(|e| TestError::new(e.report()))?;
            Ok::<_, TestError>(item)
        };
        for _ in 0..20 {
            let item = random_request()?;
            self.access(item).await?;
        }
        let mut sent = Vec::new();
        for _ in 0..8 {
            let item = random_request()?;
            sent.push(self.send(item).await?);
        }
        for item in sent {
            item.end_event().wait_on().await;
        }
        Ok(())
    }
}

/// A write within `region` and a read of it, each waiting for its response.
#[sequence(sequencer = PzCoreBusMasterSequencer, base = PzCoreBusMasterSeqBase)]
pub struct WriteReadAccess {
    region: u64,
}

impl Sequence for WriteReadAccess {
    async fn body(&mut self, run_context: &mut RunContext) -> Result<(), TestError> {
        let config = self.config();
        let write = self.access(write_request(&config, self.region)?).await?;
        let read = self
            .access(self.request(PzCoreBusCommand::Read, write.address, write.length)?)
            .await?;
        compare(&config, &write, &read, run_context);
        Ok(())
    }
}

pub fn commands(config: &PzCoreBusConfig) -> &'static [PzCoreBusCommand] {
    if config.is_csr() {
        &CSR_COMMANDS
    } else {
        &MEMORY_COMMANDS
    }
}

/// A random write within `region`, not crossing its end.
pub fn write_request(config: &PzCoreBusConfig, region: u64) -> Result<PzCoreBusItem, TestError> {
    let writes: Vec<PzCoreBusCommand> = commands(config)
        .iter()
        .copied()
        .filter(|&command| is_write_command(command))
        .collect();
    let mut item = PzCoreBusItem::master();
    randomize_with!(item, config, {
        command.inside({ writes.clone() });
        address >> 16 == { region };
        address & 0xffff <= 0xff00;
    })
    .map_err(|e| TestError::new(e.report()))?;
    Ok(item)
}

/// Compares the bytes `write` wrote (its byte enables, on each beat's
/// lanes) with those `read` read.
pub fn compare(
    config: &PzCoreBusConfig,
    write: &PzCoreBusItem,
    read: &PzCoreBusItem,
    run_context: &RunContext,
) {
    for beat in 0..write.burst_length as usize {
        let enable = write.byte_enable_at(beat, config);
        let read_data = read.response_data.get(beat).copied().unwrap_or_default();
        let differs = (0..config.params.data_width / 8)
            .filter(|lane| enable >> lane & 1 != 0)
            .any(|lane| byte(&write.request_data[beat], lane) != byte(&read_data, lane));
        if differs {
            run_context.error(format!(
                "{:#x} beat {beat}: read {:#x}, written {:#x} (byte enable {enable:#x})",
                write.address, read_data, write.request_data[beat]
            ));
            return;
        }
    }
}

fn byte(data: &U512, lane: u32) -> u8 {
    (*data >> (8 * lane)).as_()
}

/// Random requests of every command of the profile, at random addresses
/// (none crossing a 64 KiB boundary, so not the masters' regions, nor the
/// address map's): `count` of them, some sent at once, some waiting for
/// their ends; an atomic of `max_atomic_length` units at most (one beat on
/// every bus the DUT carries it onto: the other requests' lengths, counted
/// in `max_data_width`, hold on every bus of the path). Nothing is read
/// back; the scoreboard and the assertions check them.
#[sequence(sequencer = PzCoreBusMasterSequencer, base = PzCoreBusMasterSeqBase)]
pub struct RandomSequence {
    count: u32,
    max_atomic_length: u32,
    /// The IDs to give the requests.
    ids: Range<u32>,
    /// The commands to give the requests.
    commands: Vec<PzCoreBusCommand>,
}

impl RandomSequence {
    /// Sends `item` and waits for its end, then gives its ID back to `ids`.
    /// A sequence has one request at a time between `start_item` and
    /// `finish_item`: `item` is sent by a sequence of its own
    /// ([`RandomAccess`]), so that the requests forked go on at once.
    async fn access_and_put(&self, item: PzCoreBusItem, ids: &IdPool) -> Result<(), TestError> {
        let id = item.id;
        let result = RandomAccess::new(item)
            .start_from(self.sequencer_handle(), self)
            .await;
        ids.put(id);
        result
    }
}

impl Sequence for RandomSequence {
    async fn body(&mut self, _run_context: &mut RunContext) -> Result<(), TestError> {
        let config = self.config();
        let all = self.commands.clone();
        let atomics: Vec<PzCoreBusCommand> = all
            .iter()
            .copied()
            .filter(|&command| is_atomic_command(command))
            .collect();
        let max_atomic_length = self.max_atomic_length;
        // Each request takes an ID none of the requests going on has, given
        // back at its end: the same ID's responses keep the requests'
        // order, which a DUT carrying them to different slaves (a 1-to-m
        // switch) cannot keep. With none free, the next request waits.
        let ids = &IdPool::new(self.ids.clone());
        let count = self.count;
        let this: &Self = self;
        // The requests forked are waited for at the scope's end.
        fork_scope(async |scope| {
            for _ in 0..count {
                let id = ids.get().await;
                let mut item = PzCoreBusItem::master();
                randomize_with!(item, &config, {
                    command.inside({ all.clone() });
                    id == { id };
                    address & 0xffff <= 0xff00;
                    if command.inside({ atomics.clone() }) {
                        length <= { max_atomic_length };
                    }
                })
                .map_err(|e| TestError::new(e.report()))?;
                // Some going on at once, some waited for.
                randcase! {
                    3 => { scope.fork(this.access_and_put(item, ids)); },
                    1 => { this.access_and_put(item, ids).await?; },
                }
            }
            Ok(())
        })
        .await?
    }
}

/// A request of [`RandomSequence`], waiting for its end.
#[sequence(sequencer = PzCoreBusMasterSequencer, base = PzCoreBusMasterSeqBase)]
pub struct RandomAccess {
    item: PzCoreBusItem,
}

impl Sequence for RandomAccess {
    async fn body(&mut self, _run_context: &mut RunContext) -> Result<(), TestError> {
        self.access(self.item.clone()).await?;
        Ok(())
    }
}

/// `count` writes (`WRITE` and `WRITE_NP`) of no byte enabled, of random
/// lengths and addresses: a `WRITE_NP` whose units are all skipped still
/// has its response, and a `WRITE` none (also made non-posted by the
/// DUT). Half are sent one at a time, each waiting for its end; half, of
/// one unit, in eights at once: their responses come close together, and
/// wait while the bus does not accept them.
#[sequence(sequencer = PzCoreBusMasterSequencer, base = PzCoreBusMasterSeqBase)]
pub struct ZeroByteEnableWriteSequence {
    count: u32,
}

impl ZeroByteEnableWriteSequence {
    /// A write of no byte enabled, of `max_length` units at most.
    fn request(config: &PzCoreBusConfig, max_length: u32) -> Result<PzCoreBusItem, TestError> {
        let writes = vec![PzCoreBusCommand::Write, PzCoreBusCommand::WriteNp];
        let mut item = PzCoreBusItem::master();
        randomize_with!(item, config, {
            command.inside({ writes.clone() });
            address & 0xffff <= 0xff00;
            length <= { max_length };
        })
        .map_err(|e| TestError::new(e.report()))?;
        item.byte_enable.fill(0);
        Ok(item)
    }
}

impl Sequence for ZeroByteEnableWriteSequence {
    async fn body(&mut self, _run_context: &mut RunContext) -> Result<(), TestError> {
        let config = self.config();
        for _ in 0..self.count / 2 {
            self.access(Self::request(&config, config.params.max_length)?)
                .await?;
        }
        for _ in 0..self.count / 2 / 8 {
            let mut sent = Vec::new();
            for _ in 0..8 {
                sent.push(self.send(Self::request(&config, 1)?).await?);
            }
            for item in sent {
                item.end_event().wait_on().await;
            }
        }
        Ok(())
    }
}
