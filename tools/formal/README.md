# Formal tooling

The scripts here build and audit the Rocq model in `formal/rocq` and run the
native kernel checks. Gates, toolchain and caching are described in
`docs/CI.md`: see "Rocq toolchain", "Incremental Coq development and profiling"
and "Native kernel refinement checks". `NATIVE_VALIDATION.md` and
`REFINEMENT.md` describe what the native and refinement checks establish.

## Development loop

Each step does more than the one before it. Only the last two establish a
result.

| Step | Command | What it checks |
| --- | --- | --- |
| After each edit | `make ci-fast SCOPE=formal` | Quick tier: `-vos` of the modules the diff affects, then `-vok` of the changed modules only |
| After finishing a module | `make ci-affected SCOPE=formal` | Quick tier, then full `.vo` of the affected modules (`check.sh --module`), with the assumption audit when `Audit` is affected, and the native kernel gates when the diff touches their inputs |
| One module, by name | `make rocq-module MODULE=Name` | Full `.vo` of the module and its dependency closure |
| Before integration | `make coq`, `make ci-native-kernel` | Every module as full `.vo`, the assumption audit, and the native gates |
| Before release | `make ci-formal`, `make ci-formal-full` | The formal CI, through Docker |

The fast tiers select by the diff against `BASE_REF` (`tools/ci/affected.sh`).
They run where the pinned Rocq is installed, for example in a
`cppl-ci-linux-rocq` container with the checkout mounted at the same path. On a
host without Rocq, use `SCOPE=cxx` for the C++ side. `DRY_RUN=1` prints what
would run.

### Quick tier (`-vos` / `-vok`)

`rocq compile -vos` elaborates a module and records its statements but skips
the bodies of opaque proofs (`Qed`). A change to a lemma's statement therefore
fails quickly in every module that uses it. `-vok` then checks the proof bodies
of one module against the `.vos` of its imports. The fast tiers run it for the
changed modules only, so proofs in unchanged modules are not rechecked.

The quick tier runs the Makefile that `rocq makefile` writes. It builds in a
directory of its own (`build/formal-quick`, or `CPPL_COQ_QUICK_DIR`), from the
sources in `formal/rocq` and the generated modules of the last `check.sh` build
in `COQ_BUILD_DIR`. A `.vos` or `.vok` never enters the directories the gates
read. `check.sh`, `rocq-build.sh`, `ci-formal` and `ci-formal-full` accept
full `.vo` objects only. A passing quick tier is not evidence that a proof is
checked.
