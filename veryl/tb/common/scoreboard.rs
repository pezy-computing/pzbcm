//========================================
//
// Copyright (c) 2026 PEZY Computing, K.K.
//
//========================================

//! The scoreboards, each going with its DUTs. Each takes the items every
//! agent's monitor saw, the bus's port as the ID, and checks what came out
//! of the DUT against what went in, as its DUT transforms the requests and
//! the responses, comparing them its own way. The items of the two sides
//! are matched in any order (the DUT may reorder the accesses of different
//! IDs, and the monitors end items at different times on the two sides);
//! what is left at the end is reported.

use std::collections::HashMap;
use std::fmt;
use std::ops::Range;

use pzvip_pzcorebus::{
    PzCoreBusCommand, PzCoreBusConfig, PzCoreBusItem, PzCoreBusItemHandle, PzCoreBusResponseType,
    initial_offset,
};
use verald::bnum::cast::As;
use verald::bnum::types::U512;
use verald::prelude::*;

use crate::common::env::{BusPort, PzCoreBusEnvConfig, Side};
use crate::common::sequence::commands;

/// A scoreboard a DUT's tests are made with (the tests are generic over
/// it): it takes the items of every agent's monitor, the bus's port as
/// the ID, and is made from the agents' configurations.
pub trait PzCoreBusScoreboard:
    Component + Subscriber<PzCoreBusItemHandle, Id = BusPort> + 'static
{
    /// Its configuration, from the agents'.
    fn context(buses: &PzCoreBusEnvConfig) -> Self::Context;

    /// The VIP slaves the DUT carries the `master`th VIP master's requests
    /// onto: the slave of its index, where there is one.
    fn destinations(buses: &PzCoreBusEnvConfig, master: usize) -> Vec<usize> {
        if master < buses.slaves.len() {
            vec![master]
        } else {
            Vec::new()
        }
    }

    /// The IDs the `master`th VIP master gives its requests: every ID of
    /// its bus.
    fn ids(buses: &PzCoreBusEnvConfig, master: usize) -> Range<u32> {
        0..1 << buses.masters[master].params.id_width
    }

    /// The commands the `master`th VIP master's random requests take:
    /// every command of its profile.
    fn commands(buses: &PzCoreBusEnvConfig, master: usize) -> Vec<PzCoreBusCommand> {
        commands(&buses.masters[master]).to_vec()
    }

    /// The items the VIP slaves see for `item`, a request of the `master`th
    /// VIP master: one. At the end, the test waits for the slaves to have
    /// seen as many as the masters' items make.
    fn slave_items(_buses: &PzCoreBusEnvConfig, _master: usize, _item: &PzCoreBusItem) -> usize {
        1
    }
}

/// The scoreboard of a DUT passing the accesses through unchanged (a
/// slicer, a FIFO, ..): what the VIP master `i` sent is seen on the VIP
/// slave `i`, with the same response, and the other way around.
#[component(scoreboard)]
pub struct PassThroughScoreboard {
    /// The items of each side not matched yet, by the bus's index.
    unmatched: HashMap<BusPort, Vec<PzCoreBusItem>>,
    matched: usize,
}

#[component(scoreboard, passive)]
impl Component for PassThroughScoreboard {
    type Context = ();

    fn build(_scope: &Scope, (): ()) -> Result<Self, TestError> {
        Ok(PassThroughScoreboard {
            unmatched: HashMap::new(),
            matched: 0,
        })
    }

    fn check(&mut self, check_context: &mut CheckContext) {
        report_unmatched(&self.unmatched, check_context);
        if self.matched == 0 {
            check_context.error("no item was checked");
        }
    }

    fn report(&self, report_context: &ReportContext) {
        report_context.info(format!("{} items matched", self.matched));
    }
}

impl PzCoreBusScoreboard for PassThroughScoreboard {
    fn context(_buses: &PzCoreBusEnvConfig) {}
}

impl Subscriber<PzCoreBusItemHandle> for PassThroughScoreboard {
    type Id = BusPort;

    /// An item of one side matches the same item (`==`: what the bus
    /// carries) on the bus of the other side and of its index.
    fn write(&mut self, port: BusPort, item: &PzCoreBusItemHandle, _run_context: &mut RunContext) {
        let item = item.borrow().clone();
        let found = find_match(&self.unmatched, port, |other| *other == item);
        if settle(&mut self.unmatched, port, item, found) {
            self.matched += 1;
        }
    }
}

/// The scoreboard of a DUT converting the data width (a downsizer, an
/// upsizer): the VIP master `i` and the VIP slave `i` are buses of
/// different widths, an access the same on both. The commands are compared
/// as the item does (`match_command`); the data, which the beats carry
/// differently on the two, as the bytes of the request's units, and the
/// response's error and information by the beats of the wider bus, which
/// the converter makes of the narrower's (an error any of them has, the
/// first's information).
#[component(scoreboard)]
pub struct WidthConverterScoreboard {
    buses: PzCoreBusEnvConfig,
    /// The items of each side not matched yet, by the bus's index.
    unmatched: HashMap<BusPort, Vec<PzCoreBusItem>>,
    matched: usize,
}

#[component(scoreboard, passive)]
impl Component for WidthConverterScoreboard {
    type Context = PzCoreBusEnvConfig;

    fn build(_scope: &Scope, buses: PzCoreBusEnvConfig) -> Result<Self, TestError> {
        if buses.masters.len() != buses.slaves.len() {
            return Err(TestError::new(format!(
                "{} masters and {} slaves: a width converter's buses are in pairs",
                buses.masters.len(),
                buses.slaves.len()
            )));
        }
        Ok(WidthConverterScoreboard {
            buses,
            unmatched: HashMap::new(),
            matched: 0,
        })
    }

    fn check(&mut self, check_context: &mut CheckContext) {
        report_unmatched(&self.unmatched, check_context);
        if self.matched == 0 {
            check_context.error("no item was checked");
        }
    }

    fn report(&self, report_context: &ReportContext) {
        report_context.info(format!("{} items matched", self.matched));
    }
}

impl PzCoreBusScoreboard for WidthConverterScoreboard {
    fn context(buses: &PzCoreBusEnvConfig) -> PzCoreBusEnvConfig {
        buses.clone()
    }
}

impl Subscriber<PzCoreBusItemHandle> for WidthConverterScoreboard {
    type Id = BusPort;

    /// An item of one side matches the item of the same command and data
    /// on the bus of the other side and of its index.
    fn write(&mut self, port: BusPort, item: &PzCoreBusItemHandle, _run_context: &mut RunContext) {
        let item = item.borrow().clone();
        let other = opposite(port);
        let found = find_match(&self.unmatched, port, |o| {
            self.matches(port, &item, other, o)
        });
        if settle(&mut self.unmatched, port, item, found) {
            self.matched += 1;
        }
    }
}

impl WidthConverterScoreboard {
    /// Whether `item` on the bus of `port` and `other` on the bus of
    /// `other_port` are the same access: the same command (as the item
    /// compares it), and the same data as the beats of each carry it.
    fn matches(
        &self,
        port: BusPort,
        item: &PzCoreBusItem,
        other_port: BusPort,
        other: &PzCoreBusItem,
    ) -> bool {
        item.match_command(other)
            && item.response_type == other.response_type
            && self.write_bytes(port, item) == self.write_bytes(other_port, other)
            && self.read_bytes(port, item) == self.read_bytes(other_port, other)
            && self.response_by_beats(port, item) == self.response_by_beats(other_port, other)
    }

    /// The bus of `port`, and the wider bus of its pair.
    fn configs(&self, port: BusPort) -> (&PzCoreBusConfig, &PzCoreBusConfig) {
        let (master, slave) = (
            &self.buses.masters[port.index],
            &self.buses.slaves[port.index],
        );
        let config = match port.side {
            Side::Master => master,
            Side::Slave => slave,
        };
        let wide = if master.params.data_width >= slave.params.data_width {
            master
        } else {
            slave
        };
        (config, wide)
    }

    /// Each byte of the request's units in `item`'s request data on the bus
    /// of `port`: its value if enabled.
    fn write_bytes(&self, port: BusPort, item: &PzCoreBusItem) -> Vec<Option<u8>> {
        write_bytes(self.configs(port).0, item)
    }

    /// Each byte of the request's units in `item`'s response data on the
    /// bus of `port`.
    fn read_bytes(&self, port: BusPort, item: &PzCoreBusItem) -> Vec<u8> {
        read_bytes(self.configs(port).0, item)
    }

    /// The error and the information of `item`'s response on the bus of
    /// `port`, by the beats of the wider bus, which the converter makes of
    /// the narrower's: an error any of the beats in one of the wider has,
    /// the information of the first.
    fn response_by_beats(&self, port: BusPort, item: &PzCoreBusItem) -> (Vec<bool>, Vec<u32>) {
        let (config, wide) = self.configs(port);
        let beats = Self::response_beats(item, config);
        let in_group =
            |&(first, units, _): &(usize, usize, usize),
             &(group_first, group_units, _): &(usize, usize, usize)| {
                // A response without data: its one beat.
                group_units == 0
                    || (first < group_first + group_units && group_first < first + units.max(1))
            };
        let groups = Self::response_beats(item, wide);
        let errors = groups
            .iter()
            .map(|group| {
                beats
                    .iter()
                    .zip(&item.error)
                    .any(|(beat, &error)| error && in_group(beat, group))
            })
            .collect();
        let response_info = groups
            .iter()
            .map(|group| {
                beats
                    .iter()
                    .zip(&item.response_info)
                    .find(|(beat, _)| in_group(beat, group))
                    .map_or(0, |(_, &info)| info)
            })
            .collect();
        (errors, response_info)
    }

    /// The beats of `item`'s response on a bus of `config`: each the first
    /// of the request's units it carries, their number and the lane (in
    /// units) of the first in the beat. One beat of no unit for a response
    /// without data, none for a posted request.
    fn response_beats(
        item: &PzCoreBusItem,
        config: &PzCoreBusConfig,
    ) -> Vec<(usize, usize, usize)> {
        if !item.needs_response() {
            return Vec::new();
        }
        if !item.needs_response_data() {
            return vec![(0, 0, 0)];
        }
        let data_size = config.data_size() as usize;
        let offset = initial_offset(config, item.command, item.address, false) as usize;
        let length = item.length as usize;
        let mut beats = Vec::new();
        let mut index = 0;
        while index < length {
            let lane = (offset + index) % data_size;
            let units = (data_size - lane).min(length - index);
            beats.push((index, units, lane));
            index += units;
        }
        beats
    }
}

/// The scoreboard of CSR upsizers (`pzcorebus_csrbus_upsizer`): the VIP
/// master `i` is on the narrower CSR bus of the `i`th, the VIP slave `i` on
/// the wider. An access is the same command on both, with the same
/// response's error and information. On the wider bus, the narrower's write
/// data are in each of its lanes, enabled in the lane the address selects
/// (by the narrower's byte enables, every byte without them) and in no
/// other; the read data are those of that lane.
#[component(scoreboard)]
pub struct CsrBusUpsizerScoreboard {
    buses: PzCoreBusEnvConfig,
    /// The items of each side not matched yet, by the bus's index.
    unmatched: HashMap<BusPort, Vec<PzCoreBusItem>>,
    matched: usize,
}

#[component(scoreboard, passive)]
impl Component for CsrBusUpsizerScoreboard {
    type Context = PzCoreBusEnvConfig;

    fn build(_scope: &Scope, buses: PzCoreBusEnvConfig) -> Result<Self, TestError> {
        if buses.masters.len() != buses.slaves.len() {
            return Err(TestError::new(format!(
                "{} masters and {} slaves: an upsizer's buses are in pairs",
                buses.masters.len(),
                buses.slaves.len()
            )));
        }
        Ok(CsrBusUpsizerScoreboard {
            buses,
            unmatched: HashMap::new(),
            matched: 0,
        })
    }

    fn check(&mut self, check_context: &mut CheckContext) {
        report_unmatched(&self.unmatched, check_context);
        if self.matched == 0 {
            check_context.error("no item was checked");
        }
    }

    fn report(&self, report_context: &ReportContext) {
        report_context.info(format!("{} items matched", self.matched));
    }
}

impl PzCoreBusScoreboard for CsrBusUpsizerScoreboard {
    fn context(buses: &PzCoreBusEnvConfig) -> PzCoreBusEnvConfig {
        buses.clone()
    }
}

impl Subscriber<PzCoreBusItemHandle> for CsrBusUpsizerScoreboard {
    type Id = BusPort;

    /// An item of one side matches the item of the same access on the bus
    /// of the other side and of its index.
    fn write(&mut self, port: BusPort, item: &PzCoreBusItemHandle, _run_context: &mut RunContext) {
        let item = item.borrow().clone();
        let found = find_match(&self.unmatched, port, |other| match port.side {
            Side::Master => self.matches(port.index, &item, other),
            Side::Slave => self.matches(port.index, other, &item),
        });
        if settle(&mut self.unmatched, port, item, found) {
            self.matched += 1;
        }
    }
}

impl CsrBusUpsizerScoreboard {
    /// Whether `narrow` on the narrower bus of the `index`th upsizer and
    /// `wide` on its wider are the same access.
    fn matches(&self, index: usize, narrow: &PzCoreBusItem, wide: &PzCoreBusItem) -> bool {
        let (narrow_config, wide_config) = (&self.buses.masters[index], &self.buses.slaves[index]);
        let bytes = (narrow_config.params.data_width / 8) as usize;
        let lanes = (wide_config.params.data_width / narrow_config.params.data_width) as usize;
        let lane = (narrow.address as usize / bytes) % lanes;
        let write_matches = match (narrow.request_data.first(), wide.request_data.first()) {
            (None, None) => true,
            (Some(narrow_data), Some(wide_data)) => {
                let byte_enable = narrow.byte_enable_at(0, narrow_config) << (lane * bytes);
                wide.byte_enable_at(0, wide_config) == byte_enable
                    && (0..lanes * bytes)
                        .all(|byte| byte_of(wide_data, byte) == byte_of(narrow_data, byte % bytes))
            }
            _ => false,
        };
        let read_matches = match (narrow.response_data.first(), wide.response_data.first()) {
            (None, None) => true,
            (Some(narrow_data), Some(wide_data)) => (0..bytes)
                .all(|byte| byte_of(narrow_data, byte) == byte_of(wide_data, lane * bytes + byte)),
            _ => false,
        };
        narrow.match_command(wide)
            && narrow.response_type == wide.response_type
            && narrow.error == wide.error
            && narrow.response_info == wide.response_info
            && write_matches
            && read_matches
    }
}

/// The scoreboard of 1-to-m switches deciding the destination from the
/// address (`pzcorebus_1_to_m_switch` of its default `SELECT_LSB`): the
/// VIP master `i` is on the slave port of the `i`th switch, whose master
/// ports are the VIP slaves from `i * ports` (`ports` as many as the VIP
/// slaves are per VIP master). A request goes, unchanged, to the port the
/// address's top `$clog2(ports)` bits give, with its response.
#[component(scoreboard)]
pub struct OneToManySwitchScoreboard {
    buses: PzCoreBusEnvConfig,
    ports: usize,
    /// The masters' items not seen yet, by the VIP slave expected.
    expected: HashMap<usize, Vec<PzCoreBusItem>>,
    /// The slaves' items no master's has matched yet, by the VIP slave.
    observed: HashMap<usize, Vec<PzCoreBusItem>>,
    matched: usize,
}

#[component(scoreboard, passive)]
impl Component for OneToManySwitchScoreboard {
    type Context = PzCoreBusEnvConfig;

    fn build(_scope: &Scope, buses: PzCoreBusEnvConfig) -> Result<Self, TestError> {
        let (masters, slaves) = (buses.masters.len(), buses.slaves.len());
        if masters == 0 || slaves % masters != 0 || slaves / masters < 2 {
            return Err(TestError::new(format!(
                "{masters} masters and {slaves} slaves: each switch has as many ports, 2 or more"
            )));
        }
        Ok(OneToManySwitchScoreboard {
            ports: slaves / masters,
            buses,
            expected: HashMap::new(),
            observed: HashMap::new(),
            matched: 0,
        })
    }

    fn check(&mut self, check_context: &mut CheckContext) {
        for slave in sorted_keys(&self.expected) {
            for item in &self.expected[&slave] {
                check_context.error(format!(
                    "master[{}]: not seen on slave[{slave}]: {item:?}",
                    slave / self.ports
                ));
            }
        }
        for slave in sorted_keys(&self.observed) {
            for item in &self.observed[&slave] {
                check_context.error(format!(
                    "slave[{slave}]: not sent to it by master[{}]: {item:?}",
                    slave / self.ports
                ));
            }
        }
        if self.matched == 0 {
            check_context.error("no item was checked");
        }
    }

    fn report(&self, report_context: &ReportContext) {
        report_context.info(format!("{} items matched", self.matched));
    }
}

impl PzCoreBusScoreboard for OneToManySwitchScoreboard {
    fn context(buses: &PzCoreBusEnvConfig) -> PzCoreBusEnvConfig {
        buses.clone()
    }

    fn destinations(buses: &PzCoreBusEnvConfig, master: usize) -> Vec<usize> {
        let ports = buses.slaves.len() / buses.masters.len().max(1);
        (master * ports..(master + 1) * ports).collect()
    }
}

impl Subscriber<PzCoreBusItemHandle> for OneToManySwitchScoreboard {
    type Id = BusPort;

    /// A master's item matches the same item (`==`) on the VIP slave its
    /// address selects; a slave's the same item of the master of its
    /// switch, selecting it.
    fn write(&mut self, port: BusPort, item: &PzCoreBusItemHandle, _run_context: &mut RunContext) {
        let item = item.borrow().clone();
        let (slave, mine, others) = match port.side {
            Side::Master => {
                let slave = port.index * self.ports + self.select(port.index, &item);
                (slave, &mut self.expected, &mut self.observed)
            }
            Side::Slave => (port.index, &mut self.observed, &mut self.expected),
        };
        if match_or_keep(slave, item, mine, others) {
            self.matched += 1;
        }
    }
}

impl OneToManySwitchScoreboard {
    /// The port of the `master`th switch `item`'s address selects: its top
    /// bits, `SELECT_LSB`'s default being `address_width - SELECT_WIDTH`.
    fn select(&self, master: usize, item: &PzCoreBusItem) -> usize {
        let width = self.ports.next_power_of_two().trailing_zeros();
        let lsb = self.buses.masters[master].params.address_width - width;
        ((item.address >> lsb) & ((1 << width) - 1)) as usize
    }
}

/// The scoreboard of m-to-1 switches deciding a response's destination
/// from its ID (`pzcorebus_m_to_1_switch` of its default `SELECT_LSB`): the
/// VIP slave `i` is on the master port of the `i`th switch, whose slave
/// ports are the VIP masters from `i * ports` (`ports` as many as the VIP
/// masters are per VIP slave). A request goes, unchanged, to the switch's
/// master port, and its response back to the slave port the ID's top
/// `$clog2(ports)` bits give: the VIP master of the port `p` takes the IDs
/// of those bits `p` ([`ids`](PzCoreBusScoreboard::ids)).
#[component(scoreboard)]
pub struct ManyToOneSwitchScoreboard {
    buses: PzCoreBusEnvConfig,
    ports: usize,
    /// The masters' items not seen yet, by the VIP slave expected.
    expected: HashMap<usize, Vec<PzCoreBusItem>>,
    /// The slaves' items no master's has matched yet, by the VIP slave.
    observed: HashMap<usize, Vec<PzCoreBusItem>>,
    matched: usize,
}

#[component(scoreboard, passive)]
impl Component for ManyToOneSwitchScoreboard {
    type Context = PzCoreBusEnvConfig;

    fn build(_scope: &Scope, buses: PzCoreBusEnvConfig) -> Result<Self, TestError> {
        let (masters, slaves) = (buses.masters.len(), buses.slaves.len());
        if slaves == 0 || masters % slaves != 0 || masters / slaves < 2 {
            return Err(TestError::new(format!(
                "{masters} masters and {slaves} slaves: each switch has as many ports, 2 or more"
            )));
        }
        Ok(ManyToOneSwitchScoreboard {
            ports: masters / slaves,
            buses,
            expected: HashMap::new(),
            observed: HashMap::new(),
            matched: 0,
        })
    }

    fn check(&mut self, check_context: &mut CheckContext) {
        for slave in sorted_keys(&self.expected) {
            for item in &self.expected[&slave] {
                check_context.error(format!(
                    "master[{}]: not seen on slave[{slave}]: {item:?}",
                    self.master(slave, item)
                ));
            }
        }
        for slave in sorted_keys(&self.observed) {
            for item in &self.observed[&slave] {
                check_context.error(format!(
                    "slave[{slave}]: not sent to it by master[{}]: {item:?}",
                    self.master(slave, item)
                ));
            }
        }
        if self.matched == 0 {
            check_context.error("no item was checked");
        }
    }

    fn report(&self, report_context: &ReportContext) {
        report_context.info(format!("{} items matched", self.matched));
    }
}

impl PzCoreBusScoreboard for ManyToOneSwitchScoreboard {
    fn context(buses: &PzCoreBusEnvConfig) -> PzCoreBusEnvConfig {
        buses.clone()
    }

    fn destinations(buses: &PzCoreBusEnvConfig, master: usize) -> Vec<usize> {
        let ports = buses.masters.len() / buses.slaves.len().max(1);
        vec![master / ports.max(1)]
    }

    /// The IDs whose top `$clog2(ports)` bits are the master's port.
    fn ids(buses: &PzCoreBusEnvConfig, master: usize) -> Range<u32> {
        let ports = buses.masters.len() / buses.slaves.len().max(1);
        let width = ports.next_power_of_two().trailing_zeros();
        let lsb = buses.masters[master].params.id_width - width;
        let port = (master % ports) as u32;
        port << lsb..(port + 1) << lsb
    }
}

impl Subscriber<PzCoreBusItemHandle> for ManyToOneSwitchScoreboard {
    type Id = BusPort;

    /// A master's item matches the same item (`==`) on the VIP slave of its
    /// switch; a slave's the same item of one of its switch's masters.
    fn write(&mut self, port: BusPort, item: &PzCoreBusItemHandle, _run_context: &mut RunContext) {
        let item = item.borrow().clone();
        let (slave, mine, others) = match port.side {
            Side::Master => (
                port.index / self.ports,
                &mut self.expected,
                &mut self.observed,
            ),
            Side::Slave => (port.index, &mut self.observed, &mut self.expected),
        };
        if match_or_keep(slave, item, mine, others) {
            self.matched += 1;
        }
    }
}

impl ManyToOneSwitchScoreboard {
    /// The VIP master, of the `slave`th switch, `item`'s ID belongs to.
    fn master(&self, slave: usize, item: &PzCoreBusItem) -> usize {
        let width = self.ports.next_power_of_two().trailing_zeros();
        let lsb = self.buses.slaves[slave].params.id_width - width;
        slave * self.ports + ((item.id >> lsb) as usize & ((1 << width) - 1))
    }
}

/// The scoreboard of CSR bus adapters (`pzcorebus_csrbus_adapter`): the
/// VIP master `i`, on a MEMORY_H bus, and the VIP slave `i`, on a CSR bus of
/// its unit's width, are the two sides of the `i`th adapter. A request is a
/// CSR access for each of its units, the units of a write whose bytes are
/// all disabled left out: of the unit's address (its low `address_width`
/// bits of the CSR bus), a write of the unit's bytes (`WRITE_NP` for a
/// `WRITE_NP`, either for a `WRITE`: `i_force_np_write` changes it) or a
/// read whose response data is the unit's in the request's response, with
/// the request's information. The responses' errors are not compared.
#[component(scoreboard)]
pub struct CsrBusAdapterScoreboard {
    buses: PzCoreBusEnvConfig,
    /// The CSR accesses the masters' requests make, not seen yet, by the
    /// adapter.
    expected: HashMap<usize, Vec<CsrAccess>>,
    /// The CSR accesses seen on the slaves, no request's yet, by the
    /// adapter.
    observed: HashMap<usize, Vec<(CsrAccess, PzCoreBusItem)>>,
    matched: usize,
    /// The masters' requests of no CSR access: writes of no byte enabled.
    without_access: usize,
}

/// A CSR access: what the scoreboard compares of it.
#[derive(Clone, Debug, PartialEq)]
struct CsrAccess {
    address: u64,
    info: u32,
    kind: CsrAccessKind,
}

#[derive(Clone, Debug, PartialEq)]
enum CsrAccessKind {
    Read(Vec<u8>),
    /// The bytes and whether it is non-posted; `None` for either.
    Write(Vec<Option<u8>>, Option<bool>),
}

impl CsrAccess {
    /// Whether `self`, expected, is the access `seen`.
    fn matches(&self, seen: &CsrAccess) -> bool {
        self.address == seen.address
            && self.info == seen.info
            && match (&self.kind, &seen.kind) {
                (CsrAccessKind::Read(a), CsrAccessKind::Read(b)) => a == b,
                (CsrAccessKind::Write(a, np), CsrAccessKind::Write(b, seen_np)) => {
                    a == b && np.is_none_or(|np| Some(np) == *seen_np)
                }
                _ => false,
            }
    }
}

#[component(scoreboard, passive)]
impl Component for CsrBusAdapterScoreboard {
    type Context = PzCoreBusEnvConfig;

    fn build(_scope: &Scope, buses: PzCoreBusEnvConfig) -> Result<Self, TestError> {
        if buses.masters.len() != buses.slaves.len() {
            return Err(TestError::new(format!(
                "{} masters and {} slaves: an adapter's buses are in pairs",
                buses.masters.len(),
                buses.slaves.len()
            )));
        }
        Ok(CsrBusAdapterScoreboard {
            buses,
            expected: HashMap::new(),
            observed: HashMap::new(),
            matched: 0,
            without_access: 0,
        })
    }

    fn check(&mut self, check_context: &mut CheckContext) {
        for index in sorted_keys(&self.expected) {
            for access in &self.expected[&index] {
                check_context.error(format!(
                    "master[{index}]: a CSR access not seen on slave[{index}]: {access:?}"
                ));
            }
        }
        for index in sorted_keys(&self.observed) {
            for (_, item) in &self.observed[&index] {
                check_context.error(format!(
                    "slave[{index}]: not a CSR access of master[{index}]'s requests: {item:?}"
                ));
            }
        }
        if self.matched == 0 && self.without_access == 0 {
            check_context.error("no item was checked");
        }
    }

    fn report(&self, report_context: &ReportContext) {
        report_context.info(format!(
            "{} CSR accesses matched, {} requests of no CSR access",
            self.matched, self.without_access
        ));
    }
}

impl PzCoreBusScoreboard for CsrBusAdapterScoreboard {
    fn context(buses: &PzCoreBusEnvConfig) -> PzCoreBusEnvConfig {
        buses.clone()
    }

    /// The adapter takes reads and writes alone.
    fn commands(_buses: &PzCoreBusEnvConfig, _master: usize) -> Vec<PzCoreBusCommand> {
        vec![
            PzCoreBusCommand::Read,
            PzCoreBusCommand::Write,
            PzCoreBusCommand::WriteNp,
        ]
    }

    /// A CSR access for each unit, but a write's units of no byte enabled.
    fn slave_items(buses: &PzCoreBusEnvConfig, master: usize, item: &PzCoreBusItem) -> usize {
        Self::accesses(buses, master, item).len()
    }
}

impl Subscriber<PzCoreBusItemHandle> for CsrBusAdapterScoreboard {
    type Id = BusPort;

    /// A master's request's accesses match the accesses seen on the slave
    /// of its index, in any order.
    fn write(&mut self, port: BusPort, item: &PzCoreBusItemHandle, _run_context: &mut RunContext) {
        let item = item.borrow().clone();
        let index = port.index;
        match port.side {
            Side::Master => {
                let accesses = Self::accesses(&self.buses, index, &item);
                if accesses.is_empty() {
                    self.without_access += 1;
                }
                for access in accesses {
                    let observed = self.observed.entry(index).or_default();
                    match observed.iter().position(|(seen, _)| access.matches(seen)) {
                        Some(found) => {
                            observed.remove(found);
                            self.matched += 1;
                        }
                        None => self.expected.entry(index).or_default().push(access),
                    }
                }
            }
            Side::Slave => {
                let seen = Self::access(&self.buses.slaves[index], &item);
                let expected = self.expected.entry(index).or_default();
                match expected.iter().position(|access| access.matches(&seen)) {
                    Some(found) => {
                        expected.remove(found);
                        self.matched += 1;
                    }
                    None => self.observed.entry(index).or_default().push((seen, item)),
                }
            }
        }
    }
}

impl CsrBusAdapterScoreboard {
    /// The CSR accesses of `item`, a request of the `master`th VIP master.
    fn accesses(buses: &PzCoreBusEnvConfig, master: usize, item: &PzCoreBusItem) -> Vec<CsrAccess> {
        let (config, csr) = (&buses.masters[master], &buses.slaves[master]);
        let unit_bytes = 1usize << config.address_shift();
        let mask = (1u64 << csr.params.address_width) - 1;
        let first = item.address >> config.address_shift() << config.address_shift();
        let info = item.request_info & ((1u32 << csr.params.request_info_width) - 1);
        let address = |unit: usize| (first + (unit * unit_bytes) as u64) & mask;
        if item.command == PzCoreBusCommand::Read {
            read_bytes(config, item)
                .chunks(unit_bytes)
                .enumerate()
                .map(|(unit, bytes)| CsrAccess {
                    address: address(unit),
                    info,
                    kind: CsrAccessKind::Read(bytes.to_vec()),
                })
                .collect()
        } else {
            let non_posted = (item.command == PzCoreBusCommand::WriteNp).then_some(true);
            write_bytes(config, item)
                .chunks(unit_bytes)
                .enumerate()
                .filter(|(_, bytes)| bytes.iter().any(Option::is_some))
                .map(|(unit, bytes)| CsrAccess {
                    address: address(unit),
                    info,
                    kind: CsrAccessKind::Write(bytes.to_vec(), non_posted),
                })
                .collect()
        }
    }

    /// `item`, seen on a CSR bus of `config`, as an access.
    fn access(config: &PzCoreBusConfig, item: &PzCoreBusItem) -> CsrAccess {
        CsrAccess {
            address: item.address,
            info: item.request_info,
            kind: if item.command == PzCoreBusCommand::Read {
                CsrAccessKind::Read(read_bytes(config, item))
            } else {
                CsrAccessKind::Write(
                    write_bytes(config, item),
                    Some(item.command == PzCoreBusCommand::WriteNp),
                )
            },
        }
    }
}

/// The scoreboard of dummy slaves (`pzcorebus_dummy_slave`): the DUTs are
/// the ends of the VIP masters' buses, no VIP slave behind them (the one
/// the common testbench has is idle). A non-posted request's response has
/// every beat's `serror` the DUT's `SERROR`, no response information, and,
/// with data, each beat's data the DUT's word over the bus's data width:
/// by default `SERROR` 1 and the default data (`32'hdead_dead` on a CSR
/// bus, `32'hdead_beaf` on a memory bus), else as [`expect`] gives them.
/// The responses' types and beats are the assertions'.
///
/// [`expect`]: DummySlaveScoreboard::expect
#[component(scoreboard)]
pub struct DummySlaveScoreboard {
    buses: PzCoreBusEnvConfig,
    /// Each master's DUT's `serror` and data.
    responses: Vec<(bool, U512)>,
    checked: usize,
}

impl DummySlaveScoreboard {
    /// The DUTs' responses: `serror` `serror`, and the data `word` over the
    /// data width (the default without).
    pub fn expect(&mut self, serror: bool, word: Option<u32>) {
        self.responses = self
            .buses
            .masters
            .iter()
            .map(|config| {
                let word = word.unwrap_or(if config.is_csr() {
                    0xdead_dead
                } else {
                    0xdead_beaf
                });
                let data = (0..config.params.data_width / 32)
                    .fold(U512::MIN, |data, _| data << 32 | word.as_::<U512>());
                (serror, data)
            })
            .collect();
    }
}

#[component(scoreboard, passive)]
impl Component for DummySlaveScoreboard {
    type Context = PzCoreBusEnvConfig;

    fn build(_scope: &Scope, buses: PzCoreBusEnvConfig) -> Result<Self, TestError> {
        let mut scoreboard = DummySlaveScoreboard {
            buses,
            responses: Vec::new(),
            checked: 0,
        };
        scoreboard.expect(true, None);
        Ok(scoreboard)
    }

    fn check(&mut self, check_context: &mut CheckContext) {
        if self.checked == 0 {
            check_context.error("no item was checked");
        }
    }

    fn report(&self, report_context: &ReportContext) {
        report_context.info(format!("{} requests checked", self.checked));
    }
}

impl PzCoreBusScoreboard for DummySlaveScoreboard {
    fn context(buses: &PzCoreBusEnvConfig) -> PzCoreBusEnvConfig {
        buses.clone()
    }

    /// The DUT is the end: the VIP slave (the common testbench has one at
    /// least) sees nothing.
    fn destinations(_buses: &PzCoreBusEnvConfig, _master: usize) -> Vec<usize> {
        Vec::new()
    }

    fn slave_items(_buses: &PzCoreBusEnvConfig, _master: usize, _item: &PzCoreBusItem) -> usize {
        0
    }
}

impl Subscriber<PzCoreBusItemHandle> for DummySlaveScoreboard {
    type Id = BusPort;

    /// A master's request: its response against its DUT's.
    fn write(&mut self, port: BusPort, item: &PzCoreBusItemHandle, run_context: &mut RunContext) {
        if port.side != Side::Master {
            return;
        }
        let item = item.borrow();
        let index = port.index;
        let (serror, data) = self.responses[index];
        let with_data = item.response_type == PzCoreBusResponseType::ResponseWithData;
        let wrong = |what: &str| {
            format!(
                "master[{index}]: {what}, the DUT's serror {serror}, data {data:#x}: {:x?}",
                item.debug_response()
            )
        };
        if item.is_non_posted_request() {
            if item.error.iter().any(|&error| error != serror) {
                run_context.error(wrong("serror"));
            }
            if item.response_info.iter().any(|&info| info != 0) {
                run_context.error(wrong("sinfo"));
            }
            if with_data && item.response_data.iter().any(|&beat| beat != data) {
                run_context.error(wrong("sdata"));
            }
        }
        self.checked += 1;
    }
}

/// Removes the item equal to `item` from `others`' items of `key` and
/// returns true; with none, keeps `item` in `mine`'s.
fn match_or_keep(
    key: usize,
    item: PzCoreBusItem,
    mine: &mut HashMap<usize, Vec<PzCoreBusItem>>,
    others: &mut HashMap<usize, Vec<PzCoreBusItem>>,
) -> bool {
    let found = others
        .get(&key)
        .and_then(|others| others.iter().position(|other| *other == item));
    match found {
        Some(index) => {
            others.get_mut(&key).unwrap().remove(index);
            true
        }
        None => {
            mine.entry(key).or_default().push(item);
            false
        }
    }
}

/// The keys of `map`, in order.
fn sorted_keys<T>(map: &HashMap<usize, T>) -> Vec<usize> {
    let mut keys: Vec<usize> = map.keys().copied().collect();
    keys.sort();
    keys
}

/// The bus of the other side and of `port`'s index.
fn opposite(port: BusPort) -> BusPort {
    match port.side {
        Side::Master => BusPort::slave(port.index),
        Side::Slave => BusPort::master(port.index),
    }
}

/// The first of the unmatched of the bus opposite `port` that `matches`.
fn find_match<T>(
    unmatched: &HashMap<BusPort, Vec<T>>,
    port: BusPort,
    matches: impl Fn(&T) -> bool,
) -> Option<usize> {
    unmatched.get(&opposite(port))?.iter().position(matches)
}

/// Takes out the match `found` of `item` (from the bus opposite `port`),
/// or keeps `item` unmatched where there is none; whether it matched.
fn settle<T>(
    unmatched: &mut HashMap<BusPort, Vec<T>>,
    port: BusPort,
    item: T,
    found: Option<usize>,
) -> bool {
    match found {
        Some(index) => {
            unmatched.get_mut(&opposite(port)).unwrap().remove(index);
            true
        }
        None => {
            unmatched.entry(port).or_default().push(item);
            false
        }
    }
}

/// Reports what is left unmatched on each bus, as errors.
fn report_unmatched<T: fmt::Debug>(
    unmatched: &HashMap<BusPort, Vec<T>>,
    check_context: &mut CheckContext,
) {
    let mut ports: Vec<_> = unmatched.keys().copied().collect();
    ports.sort_by_key(|p| (p.side == Side::Slave, p.index));
    for port in ports {
        for item in &unmatched[&port] {
            check_context.error(format!(
                "{}: not seen on {}: {item:?}",
                port.name(),
                opposite(port).name()
            ));
        }
    }
}

/// Each byte of the request's units in `item`'s request data on the bus
/// of `config`: its value if enabled. The bytes beyond them, which the
/// bus may carry beside them, are left out.
fn write_bytes(config: &PzCoreBusConfig, item: &PzCoreBusItem) -> Vec<Option<u8>> {
    if !item.is_request_with_data() || item.is_message_request() {
        return Vec::new();
    }
    let unit_bytes = 1usize << config.address_shift();
    let data_bytes = (config.params.data_width / 8) as usize;
    let first = initial_offset(config, item.command, item.address, true) as usize * unit_bytes;
    (0..item.length as usize * unit_bytes)
        .map(|byte| {
            let position = first + byte;
            let (beat, lane) = (position / data_bytes, position % data_bytes);
            let data = item.request_data.get(beat)?;
            let enabled = item.byte_enable_at(beat, config) >> lane & 1 != 0;
            enabled.then(|| byte_of(data, lane))
        })
        .collect()
}

/// Each byte of the request's units in `item`'s response data on the
/// bus of `config`.
fn read_bytes(config: &PzCoreBusConfig, item: &PzCoreBusItem) -> Vec<u8> {
    if item.response_type != PzCoreBusResponseType::ResponseWithData {
        return Vec::new();
    }
    let unit_bytes = 1usize << config.address_shift();
    WidthConverterScoreboard::response_beats(item, config)
        .iter()
        .zip(&item.response_data)
        .flat_map(|(&(_, units, lane), data)| {
            (0..units * unit_bytes).map(move |byte| byte_of(data, lane * unit_bytes + byte))
        })
        .collect()
}

/// The byte at `lane` of a beat's data.
fn byte_of(data: &U512, lane: usize) -> u8 {
    (*data >> (8 * lane) as u32).as_()
}
