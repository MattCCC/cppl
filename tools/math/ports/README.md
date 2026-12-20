# Whole-corpus import

The [general Lean queue](../backlog/general/README.md) contains complete
candidate statements where grammar translation succeeded. The queue
separates native syntax from unresolved references. It is independent of
the original template-based discovery pass below.

Build the pinned [environment exports](../IMPORT.md) first. Use C++20, CMake, Ninja, zlib, flock
and Bash from the repository root. Run `bash tools/math/ports.sh locate`
to reuse an existing local run matching the tracked queue. The bulk pass
calls no theorem prover.
It never changes public headers, the library manifest or proof status.

```sh
run=$(CPPL_MATH_JOBS=6 bash tools/math/ports.sh build tmp/math-input tmp/math-ports)
bash tools/math/ports.sh compare "$run"
bash tools/math/ports.sh counts
bash tools/math/ports.sh symbols 12
bash tools/math/ports.sh find Nat.add_le_add
bash tools/math/ports.sh take "$run" "$run/example" source=lean name=Nat.add_le_add
bash tools/math/native.sh check "$run/example"
```

Use a fresh destination for each slice. The filters are conjunctive.
Names, source, module, kind, route, reason, old, op and symbol use exact
matches. Use `prefix=` for a name prefix. Limit defaults to 128, at most
4096. Offset counts matching records after skipping unchanged statements
from a three-column TSV supplied as `against=`.

```sh
bash tools/math/ports.sh take "$run" "$run/classes" kind=binder symbol=Semiring limit=32
bash tools/math/ports.sh take "$run" "$run/next" kind=unverified offset=128 limit=128
bash tools/math/ports.sh take "$run" "$run/failures" old=proof/kernel-rejection limit=64
```

Each slice contains the exact D1 records in `original`, a machine-readable
array of nodes per declaration in `records` (JSON Lines), the queue rows,
the elaborated Law view in `surface`, partial C++L in `templates` and only
distinct unresolved target statements in `candidates`. Only the last file
has the input format of the batch replayer. An empty selection fails.
Use `original` for retries. A historical failure may concern a different
spelling. To reproduce it, use the historical replay's exact input.

## What was preserved

The sharded `dag/*.law.in.gz` files represent every proposition, including
unsupported expressions. These are **open templates**. The expressions
inside the Law retain upstream calls, universes and arguments. Named
premises preserve proof references. This intermediate notation is outside
the C++L grammar. `dag/*.templates.gz` shows how far direct translation
reached. A slot such as `{{Eq#13}}` links to the original typed subterm.
It cannot be supplied as a fresh parameter or assumed true.

The `port-1` records in the other compressed members use per-declaration
postorder node IDs. Each node stores its kind, exact D1 token, operation
tag and ordered child IDs. References count outward from the innermost
binder. The Law stores the root, ordered binder roles and domains,
result, upstream sort and missing features. Source names, module or
body kind and both dependency lists remain attached. Every type is
expanded back to the original D1 tokens in the importer. Opaque D1
nodes still require more upstream information. No proof terms are inferred
from dependency lists.

`first/drafts` preserves the first rendering from the established family
adapters, including their documented carrier restrictions. This pass skips
derived D1 views, alternative proof presentations, truncation manifests and
replay. A specialized adapter can express only a fragment of a generic
theorem. `targets.tsv` prefers direct C++L over a family adapter.
`ready.tsv` applies the normal binder-aware duplicate and name checks.
None of these files establishes a theorem.

## Language coverage

`bash tools/math/native.sh profile "$run" "$run/proof-references.tsv"`
counts source features and lists declarations that refer to an outer
proof binder. The pinned sample contains 322,460 hypotheses. Of 290,827
propositions, 231,050 have a type parameter, 76,948 have a function
parameter and 55,256 contain a reference to a hypothesis. Counts overlap.
The reference scan leaves 517 opaque scopes unclassified. A source
feature alone does not establish that its C++L encoding needs new syntax.

The direct emitter uses [existing quantifiers and equivalence](../../../docs/GRAMMAR.md#28-quantifiers).
It checks binders and typeclass instances before selecting an operator.
For partial arithmetic it requires an appropriate existing premise or
literal. Euclidean signed division stays unresolved in this path.
`DEP-002` through `DEP-005` allow stable indices. A general dependent
product over a proof term has no equivalent Law parameter in the current
grammar. Such dependencies stay in the open form.

## Failure queue

The [tracked queue](../backlog/ports) records one row per original key.
Its columns are source, name, kind, route, first adapter outcome, historical
outcome, structural features, result operation, result head, unresolved
target features and the original D1 byte offset and length. Byte ranges
refer to math-public, math-rocq and math-boot for lean, stdlib and mathcomp
respectively. The full run keeps separate `blocked.tsv.gz` and
`historical-failures.tsv.gz` files. Symbol counts measure distinct blocked
declarations touching each slot. Counts overlap.

After changing a decoder, run `build` again. Use `compare` for exact
reproduction or `snapshot` to replace the tracked queue after reviewing
the difference. Compare the candidate text byte for byte with the last
run to skip unchanged inputs. A snapshot carries no proof authority.

## Restore opaque source details

An optional side table records the UTF-8 bytes of 12,216 Lean string
occurrences, 9,305 Rocq sorts, 460 universe instances and 661 additional
Rocq nodes including their child scope increments. It is keyed by original
declaration and **token occurrence**. Equal D1 placeholders can stand
for different literals. Each of the 5,665 affected records is checked
for full slot coverage and in-scope references. These descriptors preserve
source information for the importer. They cannot establish a semantic
mapping to C++L or authorize a proof.

```sh
mkdir -p tmp/math-input/details
(
  cd tmp/mathlib
  bash ../../tools/math/ports/roles.sh ../math-input --literals
) > tmp/math-input/details/literals.tsv
podman run --rm --network none -v "$PWD/tools/math:/math:ro" \
  docker.io/mathcomp/mathcomp@sha256:e69323c9dbd2f5354f6e7b631381bc8fba2b5c50c985c11df4793efadeba9a09 \
  bash -lc 'eval "$(opam env)" && CPPL_DETAILS=1 bash /math/ports/rocq-roles.sh /tmp' \
  > tmp/math-input/details/rocq-details.tsv
bash tools/math/ports.sh enrich "$run" tmp/math-input/details tmp/math-input
```

Enrich a run once. `take` then includes an `extra` array of zero-based
token positions and descriptors in the JSON record. The original D1,
templates, queue and candidate text stay byte-identical. An extraction
gap remains queued until the decoder can translate the annotated term.

## Reproduce binder metadata

The Lean helper uses the original telescope and checks each domain in its
local context with `isProp`. The Rocq helper obtains the sort in the
declaration's universe context, extending it at each product. The role
codes are h for hypothesis, p for a proposition variable, t for a type,
i for an instance, f for a function and v for other parameters. A dash
means no parameters. Rocq also records the sort of the declaration.
Compressed columns omit names. The build reattaches the pinned names
and requires the full keyed exports to match `roles.sha256`.

Use the versions and license notices in [IMPORT](../IMPORT.md) and
[third-party documentation](../../../stdlib/include/cppl/math/NOTICE.md).
The repository stores classification metadata and the separate compressed
general translation queue. Full upstream environments remain local.

```sh
(
  cd tmp/mathlib
  bash ../../tools/math/ports/roles.sh ../math-input
) > tmp/lean.roles
podman run --rm --network none -v "$PWD/tools/math:/math:ro" \
  docker.io/mathcomp/mathcomp@sha256:e69323c9dbd2f5354f6e7b631381bc8fba2b5c50c985c11df4793efadeba9a09 \
  bash -lc 'eval "$(opam env)" && bash /math/ports/rocq-roles.sh /tmp' > tmp/rocq.roles
(cd tmp && sha256sum -c ../tools/math/ports/roles.sha256)
cut -f2- tmp/lean.roles | gzip -n -9 > tools/math/ports/lean.roles.gz
cut -f2- tmp/rocq.roles | gzip -n -9 > tools/math/ports/rocq.roles.gz
```

## Native proof terms

T1 is separate from the D1 statements. Start with the pinned environments,
revisions, license notices and source audits in [IMPORT.md](../IMPORT.md).
Use a new archive directory. These commands assume the compiled Mathlib
checkout is in `tmp/mathlib` and the pinned Lean and Lake are on PATH.

```sh
set -euo pipefail
mkdir tmp/terms
(
  cd tmp/mathlib
  bash ../../tools/math/lean.sh ../terms --terms
) | gzip -n -1 > tmp/terms/lean.t1.gz
podman run --rm --network none -v "$PWD/tools/math:/math:ro" \
  docker.io/mathcomp/mathcomp@sha256:e69323c9dbd2f5354f6e7b631381bc8fba2b5c50c985c11df4793efadeba9a09 \
  bash -lc 'eval "$(opam env)" && CPPL_DETAILS=terms bash /math/ports/rocq-roles.sh /tmp' \
  | gzip -n -1 > tmp/terms/rocq.t1.gz
bash tools/math/ports/terms.sh tmp/math-input tmp/terms
```

The check pins uncompressed bytes. Lean's 279,034 public theorem roots
reach 500,184 declarations. Each tab-separated row contains T1, lean,
kernel name, module, declaration kind, universe parameters, type and
body node IDs and a postorder DAG. A dash denotes a missing body.
Nodes are separated by spaces. Commas separate fields. Application
nodes are binary. Products and lambdas carry binder visibility and name.
Variables are de Bruijn indices. Strings use the D1 field escapes.
Elaboration metadata is omitted. The checker matches every theorem
type against D1 and compares its type and proof dependency sets.

For Rocq the first seven fields reproduce the D1 row with version T1.
The last two fields are the proof or definition body and its ordered
opaque-node descriptors. 17,535 of 17,585 entries have bodies.
The checker verifies both D1 views and the scope of each available body.
A missing body is never a proof.

The resulting `terms.tsv` contains source, name, availability and a
dependency mask. Lean bits 1, 2, 4, 8, 16 and 32 indicate references to
`propext`, `Classical.choice`, `Quot.sound`, `funext`, `Set.ext`, and
`Classical.em` or `Classical.byContradiction`, respectively. The scan
follows constants in types and bodies. A zero mask does not establish
constructivity. Rocq provenance is marked unknown. Neither a body nor
this diagnostic table establishes a C++L proof. No source proof is
loaded by the compiler or by the replay checker.

## Schema discovery and delta replay

Start with `ports.sh compare` on a pinned run. Use a fresh directory
per pass. P0 handles ordered binders, fully applied operations, named
hypotheses and quantifiers. P1 adds indexed families, lets, identity and
the finite Ordering model. Check [the correspondence](SchemaBridges.lean)
with `lake env lean ../../tools/math/ports/SchemaBridges.lean` inside the
pinned checkout. Open schemas have no proof status. Specializations with
a type parameter fix the carrier to Int and retain the level assignment.
A concrete statement can still fail verification.

The archive can contain `@instantiate` requests. The offline expander
uses them to recover concrete candidates, including earlier refusals.
An expansion supplies no proof of the open statement. In ordinary C++L,
[parameterized Laws](../../../docs/rfcs/0049-parametric-laws.md) are
verified at declaration time.

Two independent source-side checks cover the finite observations used
for first-order function parameters. Run the following in the pinned
Mathlib checkout.

```sh
lake env lean ../../tools/math/ports/ObservationBridges.lean
```

All three printed declarations must report no axioms. The `Observations`
module of [the Rocq audit](rocq-bridges.sh) additionally checks transfer
of equality through a unary function. Run that audit in the pinned
MathComp environment. The script checks closure of all 31 results under
the global context. The decidable equality argument is explicit. No
result supplies a C++L assumption, verifies the C++ elaborator itself,
or replaces independent replay of the actual generated obligation.

```sh
bash tools/math/native.sh scan "$run" tmp/P0 0
bash tools/math/ports/lower.sh tmp/P0 "$run"
CPPL_MATH_TRACE=1 bash tools/math/reconstruct.sh tmp/P0
bash tools/math/native.sh scan "$run" tmp/P1 1
bash tools/math/ports/lower.sh tmp/P1 "$run" tmp/P0
CPPL_MATH_TRACE=1 bash tools/math/reconstruct.sh tmp/P1
```

`diagnostics.tsv` has the source, original name, byte range (start and
length), prior kind and route, current stage, reason, node, features and
levels. A failing node indexes the exact original record in `ports.sh take`.
`schemas.tsv` includes the open forms. `units.tsv` includes only units
with a concrete application. Rejections from elaboration and duplicate
checks stay in `elaboration.tsv` and `aliases.tsv`. An earlier port target
is never regenerated here. The optional third argument to `lower.sh`
checks previous candidates byte for byte and excludes unchanged inputs
from the next replay. To recheck a compiler fix, select the original
candidate separately. Proof traces contain the complete input, source IDs,
compiler version, hashes, command, status, diagnostics and successful
evidence for each attempt. A recheck failure remains fatal.

P2 recognizes scalar subtype and finite index projections, some
dependent pairs, homogeneous HEq, level-checked lift round trips and
explicit natural casts. P3 adds a join with the pinned native
`math-special.ir`, `math-nested.ir` and `math-logic.ir` applications. The
first recorded carrier is chosen before translation. The pass never
searches alternative instances after a failed proof. Existing published,
reviewed, rejected or duplicate applications are excluded from scheduling.
`views.tsv` links the source key, concrete view, status, reason and node.
A successful view remains a specialization even if it has no static
parameters left. A declaration using a recursor without a lowering rule
remains in the model queue.

```sh
bash tools/math/native.sh scan "$run" tmp/P2 2
bash tools/math/ports/lower.sh tmp/P2 "$run" tmp/P1
bash tools/math/native.sh scan "$run" tmp/P3 3 tmp/math-input
bash tools/math/ports/lower.sh tmp/P3 "$run" tmp/P2
```

P4 resolves exact scalar operations from the declaration DAG. The natural,
truncating and Euclidean models keep the zero case and both signs of the
divisor. The finite-set model checks both the carrier and its membership
instance. Unrestricted predicates cannot enter this model. Run the tests on
the selected native declarations and check the correspondences in
`SchemaBridges.lean` before using the scan. Use a fresh destination each time.

```sh
bash tools/math/ports/check-models.sh "$run" tmp
bash tools/math/native.sh scan "$run" tmp/P4 4 tmp/math-input
bash tools/math/ports/lower.sh tmp/P4 "$run" tmp/P3
CPPL_MATH_TRACE=1 CPPL_MATH_BATCH_SIZE=16 CPPL_MATH_SECONDS=15 \
    bash tools/math/parallel.sh tmp/P4 4 > tmp/P4/replay-path
```

The previous directory can also be the last P4 scan. Use its cumulative
`all-candidates` to skip earlier replays. A changed or disappearing earlier
candidate fails the batch. Keep the old scan and use the exact statement
and evidence there for subsequent work.

### Binary naturals and MathComp

The P4 scan maps Rocq `N` through the bijection with `nat` and
`positive` through the strictly positive naturals. It preserves the
lower bound on every positive parameter. Subtraction on positives
stops at one. Signed constructors use the exact integer embedding.
`Z.quot` and `Z.rem` use the truncating model. `Z.div` and `Z.modulo`
have different rounding rules and remain separate. The MathComp
`leq` and `dvdn` results are Booleans. A proposition about either
uses `is_true`. Division and remainder retain the zero case.

Run the correspondence proofs and check that all 31 close without
assumptions in the same environment as the original declarations.

```sh
podman run --rm --network none -v "$PWD/tools/math:/math:ro" \
  docker.io/mathcomp/mathcomp@sha256:e69323c9dbd2f5354f6e7b631381bc8fba2b5c50c985c11df4793efadeba9a09 \
  bash -lc 'eval "$(opam env)" && bash /math/ports/rocq-bridges.sh /tmp'
```

### P5 scalar declarations

The next pass recognizes Rocq comparison constructors, reversed comparisons,
Boolean order tests, extrema, casts, parity, halves and positive divisibility.
For a negative divisor `b`, the floor quotient is the Euclidean quotient
of `-a` by `-b`. The remainder is the negation of the corresponding Euclidean
remainder. At zero the quotient is zero and the remainder is the dividend.
`Z.quot` and `Z.rem` keep their truncating semantics. Positive arguments
retain the strict bound on their carriers when a decision uses `value`.
Only the operations checked by the alias lemma can use the two positive
ordered-type modules. Lean universe names can carry subscript digits in
metadata. Names emitted in C++L are ASCII.

```sh
bash tools/math/ports/check-models.sh "$run" tmp
bash tools/math/native.sh scan "$run" tmp/P5 5 tmp/math-input
bash tools/math/ports/lower.sh tmp/P5 "$run" tmp/P4 --ascii
CPPL_MATH_TRACE=1 CPPL_MATH_BATCH_SIZE=20 CPPL_MATH_SECONDS=25 \
    bash tools/math/parallel.sh tmp/P5 6 > tmp/P5/replay-path
```

Use the P4 cumulative candidates for this transition. The discovery
comparison maps historical implication and equivalence tokens to `==>`
and `<==>` in a temporary copy. It requires the complete remaining text
to match. It never transfers proof status. Reproduce earlier failures
against the original bytes before testing the current spelling. Later
passes can compare against the cumulative P5 directory directly.

### Publishing a reviewed selection

The pinned P5 scan classified 296,619 declarations. It produced 1,434
concrete units and 94 specializations. Of those 1,528 units, 18 exceeded
the text limit, 495 had previous inputs and 563 were aliases. This left
452 new candidates. Independent replay accepted 432. A separate retry of
224 historical failures accepted 221 unchanged inputs. See the
[schema queue](../backlog/schemas/README.md) for all remaining routes
and failed inputs.

The release review combined successful Rocq and MathComp candidates
across the passes. It considered 810 source declarations. Structural review
retained 472, then the premise check set aside two contradictory domains.
The stricter public-name review removed 92 conclusions already covered
with fewer assumptions. The final 378 comprise 196 from the new pass,
134 from retried proofs and 48 from earlier discovery. None of the
intermediate totals are added to the published count.

[The manifest](release.tsv) records the source name, ordered roles
(`v` for a value and `h` for a premise) and closed C++L declaration.
The original D1 record remains in [library.ir](../library.ir), including
its proof dependency list. Only concrete propositions without unsolved
levels or model gaps can use this route. Names are shortened at module
boundaries before elaboration. The formula is never patched for replay.

```sh
# Rebuild from the committed D1 selection and role manifest.
bash tools/math/ports/check-release.sh tmp
# Also compare every selected row against the pinned full inputs.
bash tools/math/ports/check-release.sh tmp "$run" tmp/math-input
# Stage a different set of reviewed names, one per line in C byte order.
bash tools/math/ports/check-release.sh tmp "$run" tmp/math-input tmp/reviewed.ids
```

The last command prints a fresh directory. It only stages files.
Inspect its `schema.ir`, `release.tsv` and `release.sha256`. Merge the
selected records into the sorted library, preserving all other inputs.
The digest binds the exact D1 subset and rendered declarations in order.
The offline renderer rejects missing declarations, changed roles and text
drift. The native checker also reconstructs every selected statement,
rejects mutated roles and screens the results against both presentations
of the other laws. These checks do not authorize any proof.

Use [incremental checking](../IMPORT.md#checking-only-changed-laws)
while iterating. Before publication run [the full check](../README.md)
including the combined client and both independent per-header passes.
