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
  native compiler implements all its source semantics. What lies outside the
  fragment below, and missing evidence, refuse. Larger observations may exhaust
  Rocq resources; use a small translation unit for first validation.

## The certified fragment

A certificate covers a whole unit. Every verified function, Law and proof in it
must lie in this fragment, or no goal is built and the unit has no certificate:

- integer and `bool` parameters, locals, results and literals; `+`, `-`, `*`,
  `/`, `%`, comparisons, `&&`, `||`, `!`, `?:` and conversions between them;
- locals with initializers, assignments and compound assignments to them,
  `if` and early returns;
- calls of `verified` and `pure` functions the unit defines before the caller: the
  callee's precondition is owed at the call, and its own body stands for it;
- preconditions and postconditions, formal implications, conjunctions,
  disjunctions, equivalences and equalities among them, with calls;
- Laws and written proofs over such propositions.

Loops, bitwise operators and shifts, floating point, classes and arrays,
references and pointers, refinement types, exceptions, recursion, effects,
trusted Laws and `unsafe` are outside it. `--observe` still replays the recorded
proof of every claim of such a unit.

For each claim the goal is rebuilt from the observation, not read from it. A
function owes that its body is defined wherever its precondition holds, and
that the value it returns satisfies its postcondition. Conditions equal to one
already given are dropped from a goal, which the model proves changes nothing.

## Checking scalar execution after erasure

With the formal test tools built, request both observations in one compiler
invocation. Run the following in a fresh directory, with `root` pointing
to the checkout and `bin` to its formal build's executable directory.
Use a source in the certified fragment, for example the `bounded_identity`
unit in `tests/formal/refinement.sh`.

```sh
CPPL_CAPTURE_REFINEMENT=1 CPPL_REPLAY_BUILD_ERASURE=1 \
  "$bin/cppl" -std=c++23 -fsyntax-only --cppl-emit-evidence=unit example.cpp
checker="$bin/cppl-refinement-checker"
"$root/tools/formal/validate-refinement.sh" "$checker" --goals unit.refinement.wire > unit.goals
"$bin/cppl-formal-refinement-prover" unit.refinement.wire unit.goals unit.certified.wire
"$root/tools/formal/validate-refinement.sh" "$checker" --certify-erasure unit.certified.wire unit.erasure
```

The version 2 `ErasedExecution` record adds the runtime Clang AST to the
fields of the projection observation. The checker requires the same source
path, bytes, plan, target and exported ABI. It checks the complete selected
function inventory, including pure helpers. On success it prints
`SCALAR-ERASURE-CERTIFIED claims=N functions=M`. The counts are those of
the scalar certificate. A rejected or unsupported unit receives no such
result. This mode checks the recorded scalar semantics and does not
certify object code.

## Checking the projection in a build bundle

The build wrapper requires both records for every planned unit, including
ordinary C++ units. With the formal tools in `bin`, run this check in the
unit directory using the exact absolute source path from the build plan.

```sh
"$bin/cppl-refinement-checker" --erasure-program evidence.erasure "$source_path" evidence.source
```

`ErasureSource` version 3 records the preprocessed input as written, with
each mathematical declaration and the fragment that replaced it, directives
and contextual syntax at recognition. `ErasureUnit` version 2 records the path,
input, selected runtime bytes, proof spans, directive spans and source
intervals for each replacement. For each `validate<R>(e)` both record the
offset at which the `R` it resolves to is declared, because two scopes may
declare the same name. The checker reconstructs the replacements
and requires agreement with the earlier syntax in both directions. It
prints `ERASURE-CERTIFIED` on success. See the [theorem](../../docs/KERNEL.md)
and [trust boundary](../../docs/TRUST.md). The separate `--erasure` mode
reads only the unit record and path and reports `ERASURE-MATCH`. That
result alone cannot satisfy build replay. For bundle and executable
bindings use `replay-build.sh verify` with the independently retained
manifest v5 receipt. Older bundles require recapture.

## What a passing mode judges

Both observation and scalar certification check the complete projection
against the recorded plan and recompute the erasure report. Neither mode
reconstructs the plan's replacements from token intervals. `--observe` claims no agreement
between the resolved AST, the VIR and the obligations. `--certify-scalar` and
`--rocq-scalar` refuse unless each of these holds:

- each function's body, as Clang resolved it and as the VIR lowered it, is the
  same expression, and the function's qualified name and declaration location
  agree;
- each precondition, postcondition, Law and written proof is the same
  proposition in the declaration Clang resolved for it and in the VIR;
- the recorded erasure report is the one recomputed from the source bytes and
  the erasure plan;
- the recorded names, obligation subjects, exported entries and correctness
  labels are those the structured records determine.

Which probe declaration belongs to which source clause is recorded from the
projection and the physical source offset. It is an observation, not a proof of
the projector or of Clang. The compiler command and version, the rendered text
of a contract and the digest of a statement have no second source in an
observation: an exported entry must repeat the ones its contract records, and
nothing more is claimed of them. The correspondence of the source text to the
resolved declarations, and native execution, still require their own proofs.

To inspect the direct proof input in Rocq, open `Observed.v` from the run
folder with the same `-Q <run>/build/model CppL` mapping. The generated source
contains fixed constructors, numeric byte values, and a fixed proof script;
observed source text is never injected as executable Gallina. The adapter's
wire format is versioned independently from the formal core and kernel.
Record field positions are named in `CompilationSnapshotSchema.Field`.
The producer has compile-time checks for the numeric tags of the central
semantic enumerations; a reorder must trigger review of the wire decoder.
Changes to the C++ schema must update its typed codecs and admission tests.

Wire version 5 records the bound indices of each Clang and VIR refinement.
Each entry identifies the index slot, enclosing parameter position, width,
signedness and Boolean type. Constant arguments fill the other slots in order.
The comparison preserves both lists. A version 4 observation lacks these
bindings and cannot be replayed as version 5.

For `CExceptionalEdge` the site list encodes the edge kind. An empty
list indicates a choice of operand order (EXPR-002). A nonempty list
identifies possible throws (EXCEPT-001). The writer checks the resolved
kind against this encoding. The typed reader requires exactly two ordered
continuations in both Clang and VIR records. The scalar body comparison
handles only the site-free case. The physical buffer offset used for
remapping Clang diagnostics stays outside this projection.

Wire version 4 appended the ordered list of indexed parameter memberships
to `VMemoryAssumption`. The decoder rejects a missing field even when the
list would be empty. Structural admission gives no authority to use a
memory permission. The language version and the kernel format are unchanged.

Version 4 retains the version 3 textual inventory and evidence positions as empty
diagnostic fields and adds the source/probe USR associations. The production
pipeline still constructs, independently compares and rechecks the full
evidence and inventory before publishing the capture. The evidence file
remains separate; set `CPPL_REPLAY_BUILD_INVENTORY=1` to retain the textual
inventory as well. This avoids embedding two large copies of already recorded
structured proof data, without raising any transport or checker budget.

## Regression test

`formal_coq_refinement` ([refinement.sh](../../tests/formal/refinement.sh)) runs
with the formal preset. It derives the wire schema from the C++ types the
writers record and compares it with `CompilationSnapshotSchema`: field names,
sorts and order. The schema test counts aggregate members and checks the
names and types of members outside the wire projection. These include
diagnostic and elaboration data and the discriminator for a Law use.
The compiler checks required collection-index definitions against its
unguarded table before publication. The snapshot records the expanded
terms and the definitions. Native interfaces retain the owner and physical
offset of runtime checks. The version 5 scalar projection does not use
those site keys. It requires the runtime dependency lists to be empty.
Version 5 has no fields for typed Law reductions or trusted memory
applications. Capture refuses these units before publication. Use the
ordinary evidence and independent replay for typed Laws. Unused memory
declarations remain visible in the snapshot. The schema check accounts
for the additional C++ members, including the guarded index callee
whose separate record the scalar decoder refuses.
The writer adds recorded Laws only when the list is nonempty. The typed
reader preserves that distinction and rejects an empty extended record.
The test then

- certifies a one-function unit with hand-written proofs, in the extracted
  checker and in Rocq, and refuses each drifted or tampered copy of it
  (`test-refinement-transport.sh`, which shows how proofs are supplied);
- certifies units with a precondition; with locals and calls; with branches,
  updates, a division and a conversion; and with formal propositions, a Law and
  its proof. A test prover proposes their evidence, which the checker does not
  trust. Each unit is refused again after changes to what Clang resolved, to
  what the VIR states, and to both alike;
- requires that a unit with a loop and one with a bitwise operator have no
  goals;
- replays imported proofs with and without trusted premises. It checks the
  receiving unit's counts of proven, relative and trusted claims and refuses
  changes to the Law identity, source, proof, premise or reference shape;
- replays every recorded claim of thirteen fixture units, the largest an
  observation of nine million nodes.

A capture beyond the transport limits (128 MiB, 16,777,216 nodes, depth 1024) is
refused by the compiler; units with very large arithmetic proofs reach them.

## Native M7 gate remains separate

The chain and its status are in
[KERNEL.md](../../docs/KERNEL.md#source-bound-native-kernel-verification); this
section is the maintainers' reference for the mechanics.

- **Extraction.** `capture_native_sources.sh program` emits each file of
  `native-source.blobs`, in manifest order, as a list of lines in
  `NativeKernelText.v`, after `native_inventory` has checked every Git blob ID
  (and SHA-256 digest where present). `native_octets.sh` separately reads
  paths and whole files with `od`. It prefixes each hexadecimal word with a
  sentinel digit and emits `NativeSourceOctets.v`. `source_bytes_exact` checks
  the two inputs against one another inside Rocq. The native source gate
  repeats the byte capture after the proofs to detect drift.
  The fragment modes (`source`, `storage`,
  `layout`, `induction`, `builder`, `certificate`, `substitution`, `frames`,
  `typing`) emit line slices into the `Native*Input.v` audits run by
  `verify_native_source.sh`.
- **Interpretation.** `NativeKernelParsing.kernel_source_elaborates` proves
  that `NativeCxxParser.parse_files` consumes all of `kernel_sources` and
  `NativeCxxElaboration.elaborate` resolves the calls to give exactly
  `NativeKernelProgram.kernel_program`. An assignment to an object whose class
  writes the assignment operator that overload resolution chooses is resolved
  to a call of that operator (`NativeCxxElaboration.assigned`), so the copy
  assignment of `Context` runs the move assignment `Context` writes. An
  operator the class defaults, like one it does not declare, stays the
  memberwise assignment of the model; that agreement is part of the
  `special-members` row of `audit/residual_trust.tsv`. `NativeCxxSemantics.v`
  runs the program from `check` with the four arguments of a `call`.
- **Termination.** The interpreter is a function of its depth; a run that has
  not finished returns `None`, which `ends_well` accepts. Termination is the
  separate obligation `native_kernel_terminates`: some depth reaches an
  outcome and every larger depth keeps it.
- **Revisions.** The revision of a `Context` is a shared token the machine
  makes from its counter. `tokens_stay_below` is the obligation that every
  function of the kernel sources leaves the tokens of the store below the
  counter, and `tokens_start_below` that the first store holds none.
  `revision_is_new` is the obligation that, on such a store, no object carries
  the revision `define` issues. That a caller which is a program of this
  semantics calls `define` on no other store is proved beside the registry
  (below). A caller the semantics does not run is the `revision-tokens` row of
  `audit/residual_trust.tsv`.
- **Objects.** `calls_leave_objects` is the obligation that every function of
  the kernel sources ends with exactly the objects it was called with, when it
  returns and when it raises, on every platform. Its premises are those of
  `tokens_stay_below`. It does not say what the objects hold afterwards.
- **Composition.** `refinement_suffices` derives `native_kernel_soundness`
  from `native_kernel_refinement` through `kernel_check_at_normal_sound`.
  `native_kernel_sound_when_built` composes `check` with the runs of `define`
  that built its Context: `define_builds` holds of the definitions a Context
  has after runs of `define` from the default one, and the obligation asks
  nothing else about those definitions of the caller.
  `NativeKernelReachedTokens` is evidence beside the registry, not a
  registered statement: on the stores reached from the first one by declaring
  an object, assigning to one, the end of the newest one, calling a function
  of the kernel and running to its end a function of a program whose tables
  carry no token, the store premises of `extendable` and of `revision_is_new`
  are theorems (`reached_cells_below`, `reached_below`), so
  `reached_extendable` leaves a caller of `define` the Context, the
  Definition and the host to answer for. The store on which such a function
  calls another one in the middle of its run is among them:
  `NativeKernelCallPoints.caller_calls_reached` says so of every call in the
  run of a caller, at any depth and whatever the run does afterwards, and
  `middle_extendable` and `middle_revision_is_new` say of a call of `define`
  there what holds of one between two runs.
  Statements are fixed in `audit/statements.lock`; obligations and trust are
  in `audit/obligations.tsv` and `audit/residual_trust.tsv`.
  `verify_native_obligations.sh` lists open rows; `--complete` fails while one
  is open.

The four public proofs in `NativeKernelCheckRefinement.v` instantiate the
simulation with `check_holds`. The storage theorem additionally covers the
caller's objects on return and unwinding. To review those statements, run
the source, semantics and obligation gates in `docs/CI.md`. Check the
remaining dependencies in `audit/residual_trust.tsv`, particularly the
coverage of C++ operand orders and the connection between abstract container
operations and their heap implementations.

A change of a kernel source named in `native-source.blobs` makes that inventory
and the source-fragment captures of the changed text stop matching, and the gate
refuses until they are re-established. Do not refresh hashes or move line ranges
solely to make the gate pass. Review the changed source semantics, update the
corresponding model, and re-establish each affected proof before accepting the new
source identities. Keep the existing fail-closed gate.
