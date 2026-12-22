# CPPL developer entry point.
#
# This Makefile intentionally contains no compiler flags, source lists,
# dependency configuration, or platform-specific build logic.
# CMake and CMakePresets.json remain the source of truth.

.DEFAULT_GOAL := help

.PHONY: agent-build agent-test agent-lint agent-check agent-preflight agent-iterate iterate
agent-build agent-test agent-lint agent-iterate:
	+@sh scripts/agent-log.sh $@ $(MAKE) $(patsubst agent-%,%,$@)

agent-check:
	+@sh scripts/agent-log.sh $@ $(MAKE) agent-preflight

.PHONY: agent-rocq agent-rocq-fast agent-rocq-affected agent-rocq-check
agent-rocq:
	+@sh scripts/agent-log.sh $@ $(MAKE) rocq-module

agent-rocq-fast agent-rocq-affected:
	+@sh scripts/agent-log.sh $@ $(MAKE) $(subst agent-rocq-,ci-,$@) SCOPE=formal

agent-rocq-check:
	+@sh scripts/agent-log.sh $@ $(MAKE) coq

agent-preflight:
	$(CMAKE) -P cmake/ci/CheckAgentContext.cmake
	$(CMAKE) -P cmake/ci/CheckFileLength.cmake
	$(BUILD_DIR)/bin/cppl-spec-rules check
	$(BUILD_DIR)/bin/cppl-spec-rules grammar
	awk -f tests/architecture/core_regressions.awk docs/SPEC.md tests/CMakeLists.txt
	bash scripts/test-mutations.sh --check-anchors
	CPPL_SPEC_RULES="$(BUILD_DIR)/bin/cppl-spec-rules" bash scripts/test-agent-context.sh

SHELL := /bin/sh

CMAKE ?= cmake
CTEST ?= ctest

PRESET ?= dev
BUILD_DIR ?= build/$(PRESET)

# Default to every core. ctest runs one test at a time unless told otherwise,
# and the suite is dominated by script tests that each spawn the compiler many
# times, so serial runs cost minutes that parallel runs do not. No test declares
# RUN_SERIAL or RESOURCE_LOCK and each script allocates its own `mktemp -d` work
# directory, so they do not share state. `JOBS=1` restores serial execution.
JOBS ?= $(shell getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)
VERBOSE ?= 0
FORMAL_SHARDS ?= 8
# Coq development and optional local Docker proof cache. The normal formal CI
# modes still use a fresh build volume and no persistent cache by default.
COQ_BUILD_DIR ?= build/formal
COQ_PROFILE_DIR ?= build/formal-profile
COQ_CACHE_DIR ?= build/formal-cache
COQ_DOCKER ?= 0
COQ_KEEP_GOING ?= 0
FORMAL_CACHE ?=

ifeq ($(strip $(JOBS)),)
BUILD_JOBS :=
else
BUILD_JOBS := --parallel $(JOBS)
endif

ifeq ($(VERBOSE),1)
BUILD_VERBOSE := --verbose
else
BUILD_VERBOSE :=
endif

.PHONY: \
	help \
	configure \
	build \
	rebuild \
	test \
	test-failed \
	test-unit \
	test-integration \
	check \
	check-full \
	ci-fast \
	ci-affected \
	format \
	format-check \
	tidy \
	tidy-changed \
	test-mutations \
	spec-rules-check \
	lint \
	lint-changed \
	asan \
	ubsan \
	asan-ubsan \
	tsan \
	ci \
	ci-full \
	ci-clean \
	ci-checks \
	ci-native \
	ci-linux-gcc \
	ci-linux-clang \
	ci-linux-interop \
	ci-proof-mutations \
	ci-formal \
	ci-formal-full \
	coq \
	coq-clean \
	coq-module \
	coq-profile \
	coq-selftest \
	rocq \
	rocq-clean \
	rocq-module \
	rocq-profile \
	rocq-selftest \
	ci-native-kernel \
	ci-quality \
	ci-asan \
	ci-ubsan \
	ci-asan-ubsan \
	ci-fuzz \
	release \
	install \
	package \
	clean \
	distclean

## help: Show available commands
help:
	@printf '%s\n' \
		'CPPL development commands' \
		'' \
		'Usage:' \
		'  make <target> [PRESET=name] [JOBS=n] [VERBOSE=1]' \
		'' \
		'Core:' \
		'  configure         Configure the selected CMake preset' \
		'  build             Build the selected preset' \
		'  rebuild           Clean and rebuild the selected preset' \
		'  test              Run the full test suite, or TESTS=regex / TEST_LABEL=label' \
		'  agent-iterate     Build and run kernel arithmetic or one compiled suite (TEST=name_test)' \
		'  test-failed       Rerun only the tests that failed in the last run' \
		'  check             Fast local verification (incremental)' \
		'  check-full        As check, with whole-repository static analysis' \
		'  ci-fast           Build and test what the diff affects; Rocq -vos/-vok (BASE_REF, SCOPE)' \
		'  ci-affected       ci-fast, plus full .vo of affected modules, audit and native gates' \
		'' \
		'Local CI (docs/CI.md):' \
		'  ci                Native CI profile for this host, clean build' \
		'  ci-full           Every CI environment available on this machine' \
		'  ci-linux-gcc      Linux GCC CI, through Docker' \
		'  ci-linux-clang    Linux Clang CI, through Docker' \
		'  ci-linux-interop  Linux C++ integration with required runtimes, through Docker' \
		'  ci-proof-mutations  Run every kernel mutation in an isolated Linux build' \
		'  ci-formal         Coq audit, extraction and replay tests, through Docker' \
		'  ci-formal-full    As ci-formal, plus captured full suite and replay mutations' \
		'  ci-quality        The Quality job, on Linux (through Docker elsewhere)' \
		'  ci-asan           AddressSanitizer CI profile, natively' \
		'  ci-ubsan          UndefinedBehaviorSanitizer CI profile, natively' \
		'  ci-asan-ubsan     Both in one run, as GitHub runs them, natively' \
		'  ci-fuzz           Fuzzing CI profile (libFuzzer, ASan, UBSan), natively' \
		'  ci-checks         Host-path, preset-layout, frozen-document and file-length checks (no build)' \
		'  ci-clean          Remove every CI build tree' \
		'' \
		'Rocq development (JOBS=n, COQ_DOCKER=1 for Docker):' \
		'  rocq              Full incremental Rocq compilation and assumption audit (coq alias)' \
		'  rocq-clean        Recompile every proof without using cached objects' \
		'  rocq-module       Compile MODULE=Name and its dependency closure only' \
		'  rocq-profile      Fresh compilation with per-command Rocq timings' \
		'  rocq-selftest     Test dependency scheduler and cache (real Rocq if installed)' \
		'  ci-native-kernel  Native regression, semantics, proof audits and their mutation tests' \
		'  COQ_KEEP_GOING=1  Report independent failures in the same build' \
		'  FORMAL_CACHE=1    Opt in to persistent Coq objects for Docker formal CI' \
		'' \
		'Quality:' \
		'  format            Apply source formatting' \
		'  format-check      Verify source formatting without modifying files' \
		'  tidy            	 Apply source formatting' \
		'  lint              Run static analysis / lint checks (full, CI)' \
		'  lint-changed      Run static analysis on changed files only (fast, local)' \
		'  tidy-changed      Apply lint fixes to changed files only (fast, local)' \
		'  test-mutations    Break each soundness check and confirm a test catches it' \
		'' \
		'Sanitizers:' \
		'  asan              Build and test with AddressSanitizer' \
		'  ubsan             Build and test with UndefinedBehaviorSanitizer' \
		'  asan-ubsan        Build and test with both in one run' \
		'  tsan              Build and run the threaded tests with ThreadSanitizer' \
		'  test PRESET=asan-o0   The same without optimization (also ubsan-o0, tsan-o0)' \
		'' \
		'Production:' \
		'  release           Build the release preset' \
		'  install           Install the selected build' \
		'  package           Produce distributable packages' \
		'' \
		'Cleanup:' \
		'  clean             Clean the selected build tree' \
		'  distclean         Remove all generated build trees' \
		'' \
		'Examples:' \
		'  make build' \
		'  make test JOBS=12' \
		'  make test TESTS=lsp_' \
		'  make test-failed' \
		'  make build PRESET=release' \
		'  make check' \
		'  make ci' \
		'  make asan'

# CMake's own build-system regeneration (driven by CONFIGURE_DEPENDS/
# add_custom_command DEPENDS) already reconfigures incrementally and quietly
# as part of `cmake --build`. Re-running `cmake --preset` unconditionally on
# every `make` invocation duplicated that work and reprinted the full
# configure banner for every target in a `make check` chain. A stamp file
# (rather than CMakeCache.txt itself) tracks this: CMake only rewrites the
# cache's mtime when its content changes, so it stays permanently older than
# CMakeLists.txt after any unrelated bulk-touch (e.g. a fresh checkout) and
# would force a reconfigure on every invocation forever.
CMAKE_STAMP := $(BUILD_DIR)/.cmake-configured

## configure: Configure selected preset
configure: $(CMAKE_STAMP)

$(CMAKE_STAMP): CMakeLists.txt CMakePresets.json
	$(CMAKE) --preset $(PRESET)
	@mkdir -p "$(BUILD_DIR)"
	@touch "$(CMAKE_STAMP)"

## build: Configure and build selected preset
build: configure
	$(CMAKE) --build $(BUILD_DIR) $(BUILD_JOBS) $(BUILD_VERBOSE)

## rebuild: Clean and rebuild selected preset
rebuild: clean build

# CTest itself runs under the same resource limits as every test it starts, so
# the log it keeps of their output is capped as well (tests/support/bounded.sh).
BOUNDED := bash tests/support/bounded.sh

# Fast feedback only. Build the exact compiled test before running its
# registered CTest command, preserving the timeout, environment and limits.
iterate: export TEST := $(TEST)
iterate: configure
	@case "$$TEST" in \
	  '') target=cppl_arithmetic_tests; set -- -L '^arithmetic$$' ;; \
	  *[!a-zA-Z0-9_]*) echo 'Expected a compiled test name' >&2; exit 2 ;; \
	  *_test) target="$$TEST"; set -- -R "^$${TEST}$$" ;; \
	  *) echo 'Expected a compiled test name ending in _test' >&2; exit 2 ;; \
	esac; \
	$(CMAKE) --build "$(BUILD_DIR)" $(BUILD_JOBS) --target "$$target" && \
	$(BOUNDED) $(CTEST) --test-dir "$(BUILD_DIR)" --no-tests=error --output-on-failure \
		--resource-spec-file "$(abspath $(BUILD_DIR))/test-resources.json" $(BUILD_JOBS) "$$@"

## test: Build and run all tests, or those TESTS (a ctest -R regex) or TEST_LABEL selects
test: build
	$(BOUNDED) $(CTEST) --test-dir $(BUILD_DIR) \
		--output-on-failure \
		$(if $(TEST_LABEL),-L $(TEST_LABEL),) \
		$(if $(TESTS),-R '$(TESTS)',) \
		--resource-spec-file $(CURDIR)/$(BUILD_DIR)/test-resources.json \
		$(if $(JOBS),--parallel $(JOBS),)

## test-failed: Build and rerun only the tests that failed in the last run
test-failed: build
	$(BOUNDED) $(CTEST) --test-dir $(BUILD_DIR) \
		--output-on-failure \
		--rerun-failed \
		--resource-spec-file $(CURDIR)/$(BUILD_DIR)/test-resources.json \
		$(if $(JOBS),--parallel $(JOBS),)

## test-unit: Run unit tests
test-unit: build
	$(BOUNDED) $(CTEST) --test-dir $(BUILD_DIR) \
		--output-on-failure \
		-L unit \
		--resource-spec-file $(CURDIR)/$(BUILD_DIR)/test-resources.json \
		$(if $(JOBS),--parallel $(JOBS),)

## test-integration: Run integration tests
test-integration: build
	$(BOUNDED) $(CTEST) --test-dir $(BUILD_DIR) \
		--output-on-failure \
		-L integration \
		--resource-spec-file $(CURDIR)/$(BUILD_DIR)/test-resources.json \
		$(if $(JOBS),--parallel $(JOBS),)

## test-mutations: Disable one soundness check at a time and confirm a test fails
#
# Deliberately breaks the kernel in a disposable copy of the tree. A passing
# suite proves nothing on its own; this measures whether it would notice. Kept
# out of `check` because each mutation costs a rebuild and a test run.
test-mutations:
	./scripts/test-mutations.sh $(if $(JOBS),--jobs $(JOBS),)

# The fast feedback loop. Everything here is incremental and scoped to what
# changed, so it stays usable after every edit. Whole-repository static
# analysis and clean rebuilds are deliberately not in this path -- they belong
# to `make ci`, which runs before a push rather than during development.
## check: Fast local verification: formatting, changed-file lint, build, tests
check: format-check lint-changed spec-rules-check test

## check-full: The `check` set with whole-repository static analysis
check-full: format-check lint spec-rules-check test

# Fast tiers (docs/CI.md, Fast tiers). Each selects from the diff against
# BASE_REF what to rebuild in the existing tree, which tests to run and which
# Rocq modules to compile; tools/ci/affected.sh reads the selection from Ninja,
# CTest and the Rocq dependency graph. They run checks early and replace none:
# `check`, `ci`, `coq`, `ci-native-kernel` and `ci-formal` still gate.
AFFECTED_RUN = BUILD_DIR="$(BUILD_DIR)" JOBS="$(JOBS)" \
	CPPL_COQ_JOBS="$(JOBS)" CPPL_COQ_BUILD_DIR="$(COQ_BUILD_DIR)" CPPL_COQ_CACHE_DIR="$(COQ_CACHE_DIR)" \
	CPPL_COQ_KEEP_GOING="$(COQ_KEEP_GOING)" bash tools/ci/affected.sh

## ci-fast: Build and test what the diff against BASE_REF affects; Rocq quick tier (-vos, -vok)
ci-fast:
	$(AFFECTED_RUN) fast

## ci-affected: ci-fast, plus full .vo of the affected Rocq modules, the audit and native gates when affected
ci-affected:
	$(AFFECTED_RUN) affected

## spec-rules-check: Validate normative rule IDs and citations in docs/SPEC.md
spec-rules-check: configure
	$(CMAKE) --build $(BUILD_DIR) --target cppl-spec-rules $(BUILD_JOBS)
	$(BUILD_DIR)/bin/cppl-spec-rules check
	$(BUILD_DIR)/bin/cppl-spec-rules grammar
	awk -f tests/architecture/core_regressions.awk docs/SPEC.md tests/CMakeLists.txt

## format: Apply formatting
format: configure
	$(CMAKE) --build $(BUILD_DIR) --target format

## format-check: Check formatting without modifying files
format-check: configure
	$(CMAKE) --build $(BUILD_DIR) --target format-check

## lint: Run static analysis
lint: configure
	$(CMAKE) --build $(BUILD_DIR) --target lint

## lint-changed: Run static analysis on files changed vs BASE_REF (fast, local dev)
lint-changed: configure
	$(CMAKE) --build $(BUILD_DIR) --target lint-changed

## tidy: Run clang-tidy with automatic fixes
tidy:
	$(CMAKE) --build $(BUILD_DIR) --target tidy

## tidy-changed: Apply clang-tidy fixes to files changed vs BASE_REF (fast, local dev)
tidy-changed: configure
	$(CMAKE) --build $(BUILD_DIR) --target tidy-changed

## asan: Run AddressSanitizer configuration
asan:
	$(MAKE) test PRESET=asan

## ubsan: Run UndefinedBehaviorSanitizer configuration
ubsan:
	$(MAKE) test PRESET=ubsan

## asan-ubsan: Run both in one configuration
asan-ubsan:
	$(MAKE) test PRESET=asan-ubsan

## tsan: Build and run the tests labelled threads with ThreadSanitizer
tsan:
	$(MAKE) test PRESET=tsan TEST_LABEL=threads

# -----------------------------------------------------------------------------
# Local CI parity
# -----------------------------------------------------------------------------
#
# These targets are a convenience frontend and nothing more. Each one hands off
# to the same CMake/CTest presets GitHub Actions invokes, so a compiler flag
# never lives here. See docs/DEVELOPER_GUIDE.md.
#
# The native profile is chosen by host, matching the GitHub matrix entry for
# that platform.
UNAME_S := $(shell uname -s)

ifeq ($(UNAME_S),Darwin)
CI_NATIVE_PRESET ?= ci-macos-llvm
else
CI_NATIVE_PRESET ?= ci-linux-clang
endif

## ci-checks: Repository checks that need no build (host paths, preset layout, frozen documents, file length)
ci-checks:
	$(CMAKE) -P cmake/ci/CheckHostPaths.cmake
	$(CMAKE) -P cmake/ci/CheckPresetLayout.cmake
	$(CMAKE) -P cmake/ci/CheckFrozenDocuments.cmake
	$(CMAKE) -P cmake/ci/CheckFileLength.cmake

## ci-native: Clean native CI profile for this host
ci-native:
	./tools/ci/native.sh $(CI_NATIVE_PRESET)

## ci: Full native CI profile for this host (clean build)
ci: ci-checks ci-native

## ci-linux-gcc: Linux GCC CI, reproduced through Docker
ci-linux-gcc:
	./tools/ci/linux.sh gcc

## ci-linux-clang: Linux Clang CI, reproduced through Docker
ci-linux-clang:
	./tools/ci/linux.sh clang

## ci-linux-interop: C++ integration with required Linux runtimes
ci-linux-interop:
	./tools/ci/linux.sh interop

## ci-proof-mutations: Native kernel mutations through Docker
ci-proof-mutations:
	./tools/ci/linux.sh proof-mutations "$(JOBS)"

## ci-formal: Formal model and differential replay, through Docker
ci-formal:
	CPPL_FORMAL_CACHE="$(FORMAL_CACHE)" CPPL_COQ_KEEP_GOING="$(COQ_KEEP_GOING)" ./tools/ci/linux.sh formal "$(JOBS)" "$(FORMAL_SHARDS)"

## ci-formal-full: All formal gates, full-suite capture and replay mutations
ci-formal-full:
	CPPL_FORMAL_CACHE="$(FORMAL_CACHE)" CPPL_COQ_KEEP_GOING="$(COQ_KEEP_GOING)" ./tools/ci/linux.sh formal-full "$(JOBS)" "$(FORMAL_SHARDS)"

# All policy and platform handling live in the formal developer frontend.
COQ_RUN = CPPL_COQ_JOBS="$(JOBS)" CPPL_COQ_BUILD_DIR="$(COQ_BUILD_DIR)" \
	CPPL_COQ_PROFILE_DIR="$(COQ_PROFILE_DIR)" CPPL_COQ_CACHE_DIR="$(COQ_CACHE_DIR)" \
	CPPL_COQ_DOCKER="$(COQ_DOCKER)" CPPL_COQ_KEEP_GOING="$(COQ_KEEP_GOING)" \
	CPPL_FORMAL_CACHE="$(FORMAL_CACHE)" sh tools/formal/run-rocq.sh

## coq: Full incremental proof compilation and assumption audit
coq:
	$(COQ_RUN) coq

## coq-clean: Full proof compilation with all cache reads disabled
coq-clean:
	$(COQ_RUN) coq-clean

## coq-module: Focused proof compilation, not a full audit
coq-module:
	$(COQ_RUN) coq-module "$(MODULE)"

## coq-profile: Full fresh proof compilation with timing information
coq-profile:
	$(COQ_RUN) coq-profile

## coq-selftest: Validate the scheduler and proof cache
coq-selftest:
	bash tests/formal/rocq_build_scheduler.sh

# Stable legacy commands share the exact same targets, configuration and audit.
rocq: coq
rocq-clean: coq-clean
rocq-module: coq-module
rocq-profile: coq-profile
rocq-selftest: coq-selftest

## ci-native-kernel: Every native kernel check, without claiming complete M7 refinement
ci-native-kernel:
	$(COQ_RUN) native-kernel

## ci-quality: The Quality job (repository checks, formatting, static analysis)
## on Linux, where GitHub runs it: natively on a Linux host, else through Docker
ci-quality:
ifeq ($(UNAME_S),Linux)
	./tools/ci/native.sh ci-quality
else
	./tools/ci/linux.sh quality
endif

## ci-asan: AddressSanitizer CI profile, natively
ci-asan:
	./tools/ci/native.sh ci-asan

## ci-ubsan: UndefinedBehaviorSanitizer CI profile, natively
ci-ubsan:
	./tools/ci/native.sh ci-ubsan

## ci-asan-ubsan: AddressSanitizer and UndefinedBehaviorSanitizer CI profile, natively
ci-asan-ubsan:
	./tools/ci/native.sh ci-asan-ubsan

## ci-fuzz: Fuzzing CI profile (libFuzzer, ASan, UBSan), natively
ci-fuzz:
	./tools/ci/native.sh ci-fuzz

## ci-full: Every CI environment available on this host
ci-full:
	@./tools/ci/full.sh

## ci-clean: Remove every CI build tree
ci-clean:
	$(CMAKE) -E rm -rf build/ci

## release: Build production configuration
release:
	@test -n "$(VERSION)" || (echo "ERROR: VERSION is required (example: make release VERSION=0.3.0)" && exit 1)
	@./tools/release.sh "$(VERSION)"

## install: Install selected build
install: build
	$(CMAKE) --install $(BUILD_DIR)

## package: Build distributable package
package: build
	$(CMAKE) --build $(BUILD_DIR) --target package

## clean: Clean selected build tree
clean:
	$(CMAKE) -E remove_directory "$(BUILD_DIR)"

## distclean: Remove all generated build trees
distclean:
	$(CMAKE) -E remove_directory build
