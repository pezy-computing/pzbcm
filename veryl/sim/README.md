# Simulation of the Veryl pzcorebus modules

Each directory here (`pzcorebus_slicer`, `pzcorebus_fifo`,
`pzcorebus_downsizer`, `pzcorebus_upsizer`, `pzcorebus_1_to_m_switch`,
`pzcorebus_m_to_1_switch`, `pzcorebus_csrbus_adapter`,
`pzcorebus_dummy_slave`, `pzcorebus_mreq_aligner`,
`pzcorebus_mreq_packer`, `pzcorebus_csrbus_upsizer`) is the
simulation of one module: a Veryl project
whose sources are the RTL (`../../rtl`), the common testbench
(`../../tb/common`) and the module's own testbench (`../../tb/<module>`).
The RTL is taken in as sources, not as a dependency on the `pzbcm`
project: Veryl takes every `.veryl` file of a dependency, whatever its
`sources` says, so `veryl/tb` would be taken in with it.

The testbench runs on [Verald](https://github.com/taichi-ishitani/verald)
with the pzcorebus VIP of pztb-core (the submodule
`../submodules/pztb-core`), taken in
as the dependency `pzvip` (`pzvip::pzcorebus_if`, `pzvip::pzcorebus_pkg`)
at its own widths, the largest it supports. Its Rust
crate is `Cargo.toml` here, its sources under `../tb` (`../tb/lib.rs`);
every simulation shares it (`[[components]] path = ".."`).

## Requirements

- The submodule pztb-core checked out (`git submodule update --init`).
- Verald checked out at `~/workspace/veryl/verald` (`../../../../veryl/verald`
  from here), with assertions reading constants (`#[constant]`): until this
  work settles, the testbench and the VIP take that checkout (`Cargo.toml`'s
  path dependency and `[patch]`) rather than git.
- verald-vip checked out at `~/workspace/veryl/verald-vip`
  (`../../../../veryl/verald-vip` from here), for `common`'s `IdPool`: the
  testbench and the VIP take that checkout (`Cargo.toml`'s path dependency
  and `[patch]`) until this work settles.
- Veryl with veryl-lang/veryl#3864 (a modport of an element of an
  interface array passed to a component) and veryl-lang/veryl#3868
  (`$sformatf`), not merged yet, the fix of veryl-lang/veryl#3879
  (`<>` connecting nothing when both modports take a member as `input`)
  and the fix of veryl-lang/veryl#3885 (a generic function of a
  dependency forwarding a type of the caller's package, as the switches'
  `$std::select` does): a local build (`veryl +local`).
- Cargo may fetch the git dependencies only through the git CLI:
  `CARGO_NET_GIT_FETCH_WITH_CLI=true`.

## Running

```
cd pzcorebus_slicer                  # or another module's
veryl +local test                    # every test
veryl +local test -t random_delay    # those whose names contain it
```

Here, `make test` runs every simulation's tests, and `make test-<module>`
one simulation's (`make -k test` goes on past a failing one). `VERYL`
names the Veryl command and `VERYL_TEST_FLAGS` is given to `veryl test`:

```
make -k test VERYL="veryl +local"
make test-pzcorebus_slicer VERYL="veryl +local" VERYL_TEST_FLAGS="-t random_delay"
```

`make clean` here removes the Cargo builds of the testbench crate (each
simulation's `target`).

Do not run `veryl fmt` here: these projects take the RTL as sources, so it
formats the RTL too. Format a testbench file in a project of its own.

## Layout

```
veryl/
  rtl/                      the RTL
  tb/
    lib.rs                  the testbench crate
    common/                 the common testbench (Veryl) and its env,
                            scoreboards, sequences, tests and
                            assertions (Rust)
    <module>/               a module's testbench and test modules
  sim/
    Cargo.toml              the testbench crate
    <module>/Veryl.toml     a module's simulation
  submodules/pztb-core      the pzcorebus VIP
```

- `pzcorebus_tb` (`tb/common`) holds the clock, the reset, `MASTERS` VIP
  masters for the DUT's slave ports and `SLAVES` VIP slaves for its master
  ports, each on a bus of its own (`MASTER_CONFIGS[i]`, `SLAVE_CONFIGS[i]`),
  and the bus's assertions on every bus. Its ports are the VIP's
  interfaces, at the VIP's widths. A DUT's own assertions block
  (`tb/common/assertions.rs`), named by `SLAVE_ASSERTIONS`, is bound to
  every bus of the DUT's master ports too.
- A module's testbench puts several DUTs beside `pzcorebus_tb`, tested at
  once: one of each profile of `pzcorebus_tb_bus_pkg` (CSR, MEMORY_L,
  MEMORY_H), or for a width converter one of each ratio (the downsizer:
  256 to 128 bits, 256 to 64, 128 to 32; the upsizer the other way). A
  switch of each profile has 4 ports, each on a VIP agent of its own. A
  wrapper connects each DUT
  through the bridges that adapt the VIP's widths to the DUT's
  (`pzcorebus_vip_bridge.veryl`).
- The tests (`tb/common/test.rs`) are generic over the scoreboard, which
  goes with the DUT, and are registered for each scoreboard under its
  name: `PassThroughScoreboard` (a slicer, a FIFO: what a VIP master sent
  is expected on the VIP slave of its index) as `PassThroughRandom`,
  `PassThroughRandomDelay`, `PassThroughRandomDataFirst` and
  `PassThroughRandomResponseInterleaving`; `WidthConverterScoreboard` (a
  downsizer, an upsizer: the accesses compared byte by byte, whatever the
  widths) as `WidthConverterRandom`, ..; `OneToManySwitchScoreboard` (a
  1-to-m switch: a request expected on the master port its address's top
  bits select) as `OneToManySwitchRandom`, ..; `ManyToOneSwitchScoreboard`
  (an m-to-1 switch: a request expected on the switch's master port, its
  response back on the slave port its ID's top bits select) as
  `ManyToOneSwitchRandom`, .. . Each test module chooses its scoreboard's
  test and the DUT's parameters.
- A master's random requests take IDs none of its requests going on has
  (`IdPool`, an ID given back at its request's end): the same ID's
  responses keep the requests' order, which a 1-to-m switch, returning
  the responses of different ports, does not keep. The IDs are those the
  scoreboard gives the master (`PzCoreBusScoreboard::ids`): every ID of
  its bus, or, behind an m-to-1 switch, those whose top bits are its port.
- The switches' tests decode the destination in the switch and, with
  `EXTERNAL_DECODE`, in the wrapper from the switch's `o_mcmd` /
  `o_sresp` (a port number, or one-hot with `SELECTOR_KIND` ONEHOT).
  Decoded in the switch, the select input takes a count changing every
  cycle, which the switch must ignore. The m-to-1 switch's
  `WAIT_FOR_SRESP` is checked by `WaitForResponseAssertions` on its
  master port: no command passes while a non-posted command's response is
  waited for.
- The aligner's tests (MEMORY_L and MEMORY_H only) compare the requests
  and responses as a slicer's do (`PassThroughScoreboard`), and
  `AlignerAssertions` checks the alignment on its master port: write data
  only with or after their command, no command while a command's write
  data are waited for (but one without data with
  `THROUGH_NO_DATA_COMMAND`), and with `WAIT_FOR_DATA` a command with data
  only with its data. The aligner's parameters reach it as
  `pzcorebus_tb`'s `SLAVE_ASSERTION_OPTIONS` (`slave[i].options`).
- The CSR upsizer's tests (`CsrBusUpsizerScoreboard`) compare the
  narrower bus's access with the wider's: the same command and response,
  the write data in every lane of the wider, enabled in the lane the
  address selects alone (by the narrower's byte enables, or all of its
  bytes on a bus without them), and the read data of that lane. The
  wider buses are of CSR_64 and CSR_128, the narrower of CSR, CSR_64 and
  CSR_NO_BYTE_ENABLE. `WaitForResponseAssertions` checks that a
  non-posted command's response comes before the next command.
- The packer's tests (MEMORY_L and MEMORY_H only) compare as the
  aligner's do, and `AlignerAssertions` checks its master port the same
  way, with `ALIGNER_NEXT_BEAT_LIMIT` instead of `WAIT_FOR_DATA`: with a
  dual-port SRAM, a burst's next beat comes in `READ_LATENCY + 2` cycles
  (`pzcorebus_tb`'s `SLAVE_ASSERTION_NEXT_BEAT_LIMIT`). Not with a master
  slicer, whose command and data registers are apart. The SRAMs are
  `pzcorebus_mreq_packer_tb_pkg`'s, one of a read latency of 2 through a
  wrapper of the testbench's: the default wrapper reads after a cycle.
- A master's random atomics fit one beat of the bus the DUT carries them
  onto too (the VIP slave's of its index), whatever its width. The other
  requests need nothing more: their length is counted from the offset in
  `max_data_width` (docs/pzcorebus/protocol.md, 5.3), so it holds on every
  bus of the path.
