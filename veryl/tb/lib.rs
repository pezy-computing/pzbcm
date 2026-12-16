//========================================
//
// Copyright (c) 2026 PEZY Computing, K.K.
//
//========================================

//! The testbench of pzbcm's pzcorebus modules, on Verald and pztb-core's
//! pzcorebus VIP. Every module's test module instantiates the common
//! testbench (`pzcorebus_tb`), which registers its buses with this
//! component; the tests and the scoreboards are chosen at run time.

#![allow(async_fn_in_trait)]

pub mod common;

use verald::prelude::*;

// The testbench and the assertions (the VIP's on every bus, the DUTs' own
// on some) in one component.
verald::export!(
    "pzbcm_tb",
    testbench = Methodology,
    assertions = [
        pzvip_pzcorebus::PzCoreBusAssertions,
        common::assertions::WaitForResponseAssertions,
        common::assertions::AlignerAssertions
    ]
);
