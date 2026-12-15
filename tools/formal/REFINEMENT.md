# C++L → Rocq refinement workflow

This entry point uses the actual C++L compiler and its existing Clang, VIR,
obligation, replay and erasure stages. It does not substitute the diagnostic
cursor exporter under `clang/tools/refinement` for the production pipeline.
It is an authoring and mechanical checking workflow, not an M7 completion
marker or a new compiler trust policy.

## Run on a translation unit

Use the checkout's existing C++L binary, the pinned Rocq toolchain from
`docs/CI.md`, OCaml and Zarith. Run from the compilation command's working
folder, supplying the original translation unit and semantic flags, not
object-output flags or a second evidence-output option.

```sh
tools/formal/cppl-rocq build/refinement --observe --source ./build/bin/cppl -- -std=c++23 example.cpp
tools/formal/cppl-rocq build/refinement --emit-rocq --wire /path/to/observation.wire
tools/formal/cppl-rocq build/refinement --goals --wire /path/to/observation.wire
tools/formal/cppl-rocq build/refinement --rocq-scalar --wire /path/to/observation.wire
```

The path to `cppl` is illustrative; use the actual build's executable. The
wrapper uses the ordinary build command with `-fsyntax-only` and the existing
`--cppl-emit-evidence` option (not `cppl check`, which forbids output files).
It enables `CPPL_CAPTURE_REFINEMENT` only for that invocation. The compiler
must successfully emit its evidence and corresponding observation before
Rocq is run. Existing observations can be checked without invoking C++L again.

Every invocation creates an isolated run directory containing the wire bytes,
actual command arguments (NUL-separated), working directory, checkout identity
and dirty state when available, compiler diagnostics, pinned Rocq version,
model build logs, and result. The ordinary Rocq content-addressed cache
(`CPPL_COQ_CACHE_DIR`) can be reused. No accepted result file is emitted on
failure. The checker is extracted from the same audited `.vo` files as the
normal formal build, not from compiler-generated executable code. Before
publication, the extracted adapter must pass malformed-wire and data-only
export smoke tests; these do not substitute for the model audit.

## Separate operations and guarantees

- `--observe`: independently decode and replay the recorded proof obligations,
  compare recorded inventories and erasure/ABI observations. A relative or
  trusted result is explicitly counted. This does not verify C++ execution.
- `--goals`: emit the independently reconstructed goals of the admitted scalar
  fragment. This is a request for proof, not a successful verification result.
  Unsupported or malformed snapshots refuse. Extra proof inputs use the
  existing `CertificationInput` format and kernel evidence vocabulary.
- `--emit-rocq`: export the untrusted datum and definitions for reconstructed
  goals, the typed Clang AST, VIR and obligation inventory, and certification
  into a standalone Rocq module, and compile its
  syntax. No goal is discharged by this mode. It is the proof authoring
  path when no certificate exists yet.
- `--rocq-scalar`: extract the checker, then independently compile `Observed.v`
  with Rocq against the audited model. The fixed theorem asks whether
  `certify` returns the exact reported claim and function counts on the supplied
  structured datum. It must compile and have no global assumptions. The
  generic certification soundness theorems are included in `Audit.v`.
  This is a theorem about the admitted model fragment, not a proof that the
  native compiler implements all its source semantics. Unsupported effects,
  calls, types and missing evidence refuse. Larger observations may exhaust
  Rocq resources; use a small translation unit for first validation.

A passing mode judges only what it names. Both checks ignore locations,
display names, the compiler command and version, the statement texts, the
correctness labels, the recorded erasure report (erasure is recomputed) and the textual
inventory and evidence documents (the structured records are replayed
instead). `--observe` claims no agreement between the resolved AST, the VIR and
the obligations. `--certify-scalar` checks the body against the resolved AST,
but reads the contract from the VIR: that the contract states what its AST
predicate states is not checked.

To inspect the direct proof input in Rocq, open `Observed.v` from the run
folder with the same `-Q <run>/build/model CppL` mapping. The generated source
contains fixed constructors, numeric byte values, and a fixed proof script;
observed source text is never injected as executable Gallina. The adapter's
wire format is versioned independently from the formal core and kernel.
Record field positions are named in `CompilationSnapshotSchema.Field`.
The producer has compile-time checks for the numeric tags of the central
semantic enumerations; a reorder must trigger review of the wire decoder.
Changes to the C++ schema must update its typed codecs and admission tests.

## Regression test

`formal_coq_refinement` ([refinement.sh](../../tests/formal/refinement.sh)) runs
with the formal preset. It derives the wire schema from the C++ types the
writers record and compares it with `CompilationSnapshotSchema`: field names,
sorts, order, and every data member. It then checks the observations of ten
fixture units, certifies a small unit with supplied proofs, both in the
extracted checker and in Rocq, and requires a refusal for each drifted or
tampered copy of that observation. `test-refinement-transport.sh` shows how
the proofs of the reconstructed goals are supplied.

A capture beyond the transport limits (128 MiB, 4,194,304 nodes, depth 1024) is
refused by the compiler; units with very large arithmetic proofs reach them.

## Native M7 gate remains separate

Follow the existing native host and source gates in `docs/CI.md`. The universal
native acceptance theorem still needs a simulation relating actual native C++
execution to the configured Rocq interpreter and resource invariants derived
from that execution. A successful scalar certificate, matching source digest,
clean `Print Assumptions` output for a conditional theorem, or large test
suite does not discharge those premises.

A change of a kernel source named in `native-source.blobs` makes that inventory
and the source-fragment captures of the changed text stop matching, and the gate
refuses until they are re-established. Do not refresh hashes or move line ranges
solely to make the gate pass. Review the changed source semantics, update the
corresponding model, and re-establish each affected proof before accepting the new
source identities. Keep the existing fail-closed gate.
