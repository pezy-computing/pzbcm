# `make test` runs every simulation's tests (`test-<module>` one
# simulation's); `make -k test` goes on past a failing simulation. The
# Veryl command is `VERYL` (`make test VERYL="veryl +local"`), and
# `VERYL_TEST_FLAGS` is given to `veryl test` (`--backend interpret`).
#
# `make clean` removes the Cargo builds of the testbench crate: each
# simulation's, which `veryl test` builds in `<module>/target`, and that
# of a `cargo build` here (`target`).

SIMS := $(patsubst %/Veryl.toml,%,$(wildcard */Veryl.toml))
TESTS := $(addprefix test-,$(SIMS))

VERYL ?= veryl
VERYL_TEST_FLAGS ?=

.PHONY: test $(TESTS)
test: $(TESTS)

$(TESTS): test-%:
	cd $* && $(VERYL) test $(VERYL_TEST_FLAGS)

.PHONY: clean
clean:
	rm -rf target $(addsuffix /target,$(SIMS))
