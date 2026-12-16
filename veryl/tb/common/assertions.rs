//========================================
//
// Copyright (c) 2026 PEZY Computing, K.K.
//
//========================================

//! The assertions a DUT's tests add to the VIP's bus assertions, bound by
//! the common testbench (`pzcorebus_tb`'s `SLAVE_ASSERTIONS`) to the buses
//! of the DUT's master ports, over the same monitor modport and
//! configuration.

use pzvip_pzcorebus::{PzCoreBusParams, is_command_with_data, is_non_posted_command, pzcorebus_if};
use verald::prelude::*;
use verald_vip_common::resize;

/// A bus carrying one non-posted command at a time
/// (`pzcorebus_m_to_1_switch` with `WAIT_FOR_SRESP`): after a non-posted
/// command is accepted, no command is accepted until its response's last
/// beat has been.
#[assertions]
#[derive(Default)]
pub struct WaitForResponseAssertions {
    #[clock]
    clk: Clock,
    #[reset]
    rst: Reset,
    #[modport]
    monitor_if: pzcorebus_if::Monitor,
    #[constant]
    params: PzCoreBusParams,
}

#[assertions]
impl WaitForResponseAssertions {
    fn command_ack(&self) -> bool {
        monitor_if.mcmd_valid && monitor_if.scmd_accept
    }

    fn non_posted_command_ack(&self) -> bool {
        self.command_ack() && is_non_posted_command(monitor_if.mcmd)
    }

    /// A response's last beat accepted: every beat on a CSR bus,
    /// `sresp_last[0]` on a memory bus.
    fn last_response_ack(&self) -> bool {
        let last: u8 = resize(&monitor_if.sresp_last, 2);
        monitor_if.sresp_valid
            && monitor_if.mresp_accept
            && (!params.normalized().is_memory() || last & 1 == 1)
    }

    /// `non_posted_command_ack |=> !command_ack throughout last_response_ack[->1]`
    #[assert]
    fn no_command_while_a_response_is_waited_for(&self) {
        if self.non_posted_command_ack() {
            seq!(delay(1) -> throughout(!self.command_ack(), wait(self.last_response_ack())));
        }
    }
}

/// `AlignerAssertions`' `options`: the aligner's `WAIT_FOR_DATA`.
pub const ALIGNER_WAIT_FOR_DATA: u32 = 1 << 0;
/// `AlignerAssertions`' `options`: the aligner's `THROUGH_NO_DATA_COMMAND`.
pub const ALIGNER_THROUGH_NO_DATA_COMMAND: u32 = 1 << 1;
/// `AlignerAssertions`' `options`: a burst's next beat is valid in
/// `next_beat_limit` edges (`pzcorebus_mreq_packer`: its SRAM's read
/// latency and 2).
pub const ALIGNER_NEXT_BEAT_LIMIT: u32 = 1 << 2;

/// A memory bus whose write data follow their commands
/// (`pzcorebus_mreq_aligner`, `pzcorebus_mreq_packer`), its parameters the
/// bits of `options` (`ALIGNER_WAIT_FOR_DATA`,
/// `ALIGNER_THROUGH_NO_DATA_COMMAND`, `ALIGNER_NEXT_BEAT_LIMIT`; the common
/// testbench's `SLAVE_ASSERTION_OPTIONS`) and `next_beat_limit` (its
/// `SLAVE_ASSERTION_NEXT_BEAT_LIMIT`):
///
/// - A beat of write data is valid only when its command, a command with
///   data, is valid or has been accepted: once a burst has ended before its
///   command was accepted, the next one waits for that command.
/// - No command is valid while a command with data has been accepted and
///   its data's last beat has not, but a command without data with
///   `THROUGH_NO_DATA_COMMAND`.
/// - With `WAIT_FOR_DATA`, a command with data is valid only when its data
///   is valid too, or some of them have been accepted.
/// - With `NEXT_BEAT_LIMIT`, once a burst's beat other than its last has
///   been accepted, the next is valid by the `next_beat_limit`th edge after
///   (1: at every edge until the last beat has been accepted).
///
/// The counts are taken at the edge: the properties see those of the edges
/// before.
#[assertions]
#[derive(Default)]
pub struct AlignerAssertions {
    #[clock]
    clk: Clock,
    #[reset]
    rst: Reset,
    #[modport]
    monitor_if: pzcorebus_if::Monitor,
    #[constant(default = 0)]
    options: u32,
    #[constant(range = 1..=16, default = 1)]
    next_beat_limit: u32,
    /// The commands with data accepted, less the bursts ended: 1 while a
    /// burst is waited for after its command, -1 while a command is after
    /// its burst.
    pending: i64,
    /// Some beats of the burst after the last ended accepted.
    in_burst: bool,
}

#[assertions]
impl AlignerAssertions {
    fn command_with_data_valid(&self) -> bool {
        monitor_if.mcmd_valid && is_command_with_data(monitor_if.mcmd)
    }

    /// A beat accepted, not a burst's last.
    fn middle_beat_ack(&self) -> bool {
        monitor_if.mdata_valid && monitor_if.sdata_accept && !monitor_if.mdata_last
    }

    /// `middle_beat_ack |-> ##[1:next_beat_limit] mdata_valid`, with
    /// `NEXT_BEAT_LIMIT`
    #[assert]
    fn next_beat_in_limit(&self) {
        if options & ALIGNER_NEXT_BEAT_LIMIT != 0 && self.middle_beat_ack() {
            seq!(delay(1..=next_beat_limit) -> monitor_if.mdata_valid);
        }
    }

    /// `mdata_valid |-> pending > 0 || pending == 0 && command_with_data_valid`
    #[assert]
    fn write_data_not_before_its_command(&self) {
        if monitor_if.mdata_valid {
            self.pending > 0 || (self.pending == 0 && self.command_with_data_valid());
        }
    }

    /// `mcmd_valid && (with data || !THROUGH_NO_DATA_COMMAND) |-> pending <= 0`
    #[assert]
    fn no_command_while_write_data_are_waited_for(&self) {
        if monitor_if.mcmd_valid
            && (is_command_with_data(monitor_if.mcmd)
                || options & ALIGNER_THROUGH_NO_DATA_COMMAND == 0)
        {
            self.pending <= 0;
        }
    }

    /// `command_with_data_valid |-> mdata_valid || pending < 0 || in_burst`,
    /// with `WAIT_FOR_DATA`
    #[assert]
    fn command_with_data_waits_for_its_data(&self) {
        if options & ALIGNER_WAIT_FOR_DATA != 0 && self.command_with_data_valid() {
            monitor_if.mdata_valid || self.pending < 0 || self.in_burst;
        }
    }

    #[on_clock]
    fn update(&mut self) {
        if self.command_with_data_valid() && monitor_if.scmd_accept {
            self.pending += 1;
        }
        if monitor_if.mdata_valid && monitor_if.sdata_accept {
            self.in_burst = !monitor_if.mdata_last;
            if monitor_if.mdata_last {
                self.pending -= 1;
            }
        }
    }
}
