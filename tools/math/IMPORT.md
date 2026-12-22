# Independent declaration import

The offline tools use C++20, CMake, Ninja, zlib development headers and
`flock`. The first invocation of `bash tools/math/native.sh` builds the
requested executable. Set `CPPL_MATH_BUILD` to an absolute writable path
to share the incremental build across working directories.

## Reproduce the environments

Run from the root of this checkout. Only the optional extraction stage
needs proof assistants. Use a fresh scratch directory for the raw files.
The Lean output alone is about 3.1 GiB. Keep the large environment dumps
out of version control. The selected records in `library.ir` are sufficient
for the normal offline build.

Use Lean 4.24.0 at `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` on PATH
with the matching Lake and leanc. The committed lake-manifest.json of
the following revision fixes its package dependencies.

```sh
mkdir -p tmp/math-input
git clone --branch v4.24.0 --depth 1 https://github.com/leanprover-community/mathlib4.git tmp/mathlib
(
  cd tmp/mathlib
  test "$(git rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7 || exit 1
  lake exe cache get >&2 && bash ../../tools/math/lean.sh ../math-input
) > tmp/math-input/math-public.ir
(
  cd tmp/mathlib
  bash ../../tools/math/specialize.sh ../math-input
) > tmp/math-input/math-special.ir
(
  cd tmp/mathlib
  bash ../../tools/math/specialize.sh ../math-input nested
) > tmp/math-input/math-nested.ir
(
  cd tmp/mathlib
  bash ../../tools/math/specialize.sh ../math-input nested-boolean
) > tmp/math-input/math-nested-bool.ir
(
  cd tmp/mathlib
  bash ../../tools/math/specialize.sh ../math-input nested-lattice
) > tmp/math-input/math-nested-set.ir
(
  cd tmp/mathlib
  bash ../../tools/math/specialize.sh ../math-input logic
) > tmp/math-input/math-logic.ir
(
  cd tmp/mathlib
  bash ../../tools/math/specialize.sh ../math-input exposed
) > tmp/math-input/math-exposed.ir
(
  cd tmp/mathlib
  bash ../../tools/math/specialize.sh ../math-input rewritten
) > tmp/math-input/math-rewritten.ir
(
  cd tmp/mathlib
  bash ../../tools/math/specialize.sh ../math-input intervals
) > tmp/math-input/math-interval.ir
(
  cd tmp/mathlib
  bash ../../tools/math/specialize.sh ../math-input boolean
) > tmp/math-input/math-boolean.ir
(
  cd tmp/mathlib
  bash ../../tools/math/specialize.sh ../math-input lattice
) > tmp/math-input/math-lattice.ir
```

The cache is a build convenience. A local
`lake build Mathlib` can populate the same imported library.

Rocq 9.3.1, Stdlib 9.2.0 at `8dd155bc10529814202f8f4c643e5ae6c2c88fa6`,
Hierarchy Builder 1.10.4 and MathComp boot 2.6.0 at
`7cde45afa55ead3410e17081d9ab4bdd53def3e7` are installed in the pinned
image. The read-only plugin source is built inside each disposable run.
The two inputs separate the Stdlib namespace from the combined environment.
Stdlib alone also produced identical records on Rocq 9.3.0.

```sh
podman pull docker.io/mathcomp/mathcomp@sha256:e69323c9dbd2f5354f6e7b631381bc8fba2b5c50c985c11df4793efadeba9a09
podman run --rm --network none -v "$PWD/tools/math:/math:ro" \
  docker.io/mathcomp/mathcomp@sha256:e69323c9dbd2f5354f6e7b631381bc8fba2b5c50c985c11df4793efadeba9a09 \
  bash -lc 'eval "$(opam env)" && bash /math/rocq.sh /tmp mathcomp' > tmp/math-input/math-boot.ir
LC_ALL=C awk -F '\t' 'index($3,"Stdlib.")==1' tmp/math-input/math-boot.ir > tmp/math-input/math-rocq.ir
(cd tmp/math-input && sha256sum -c ../../tools/math/environments.sha256)
```

The Rocq session imports ZArith, PeanoNat, List, Sorting.Permutation and
all_boot. It checks Print Assumptions for the selected native names.
The OCaml loader uses the pinned release's deprecated indirect accessor
to read opaque bodies for dependency enumeration. Revisit that API before
changing Rocq versions. No assistant plugin is loaded in C++L.

## D1 record

Each line has seven tab-delimited fields. The syntax field is an arity-coded
prefix tree, independent of pretty printers and notation tables.

1. `D1` identifies this schema.
2. The environment is `lean` or `rocq`.
3. The declaration key is the fully qualified name within that environment.
4. Lean records the originating module. Rocq uses the qualified module in
   the key and records the body kind here. Definitions may also prove
   propositions, so the inventory includes them.
5. The elaborated type uses zero-based de Bruijn references `v:i`,
   applications `a:n` followed by a head and n arguments, and products
   `p:name` followed by the domain and codomain. Lean implicit, strict and
   instance products use `h`, `s` and `j`. A premise is a product over a
   proposition. Constants use `c`, inductives `i`, constructors `k` and
   numeric literals `n`. Lean includes universe arguments after @.
   Unsupported forms, including polymorphic Rocq references marked `x`,
   are for classification only. D1 cannot round-trip arbitrary proof terms.
6. Sorted direct dependencies of the type, comma-delimited.
7. Sorted direct references in the upstream proof or definition body.
   A dash represents an empty list. These edges support provenance and
   selection. Only independently reconstructed C++L evidence is admitted.

Lean's encoder escapes delimiter characters in atoms. Rocq rejects invalid
atoms. The Lean scan enumerates imported theorem constants and excludes
internal and numbered names. Raw records include generated public theorems.
No upstream source parser, theorem documentation or upstream proof object
is required for translation. The selected set has 1149 Stdlib records,
157 MathComp records, 2016 Lean Init records, 54 Lean Std records,
16 Batteries records and 2773 Mathlib module records.
The 67 existing C++L statements in local.txt remain a separate input.

The separate specialization pass considers public root theorems with
a leading type parameter. Lean checks applications to Int and Nat,
synthesizes leading instances and checks definitional equality with
standard operations. Lean also synthesizes instance arguments interleaved
with scalar parameters and checks the resulting lambda. Ordinary premises
remain binders. The decoder keeps their original binding indices when it
moves independent scalar parameters before the premises. The derived D1
key prefixes the upstream name with GenericInt or GenericNat. Column 7
points to the original declaration, whose body references are in the
public dump. Discovery verifies the name, module and both dump hashes.
The nested pass repeats this procedure for named theorems below a
namespace in the scalar modules listed in `scalarModule`. It keeps
ordinary premises and accepts only closed applications to Int or Nat
whose inferred type is definitionally equal to the canonical result.
For example, the D1 prefix `NestedInt.` precedes the full upstream name,
including its namespace. The scalar dispatcher checks that name against
column 7 and checks the concrete first binder before assigning a reversible
`GenericInt.ext_` identifier. Nested candidates come after existing
partitions in duplicate selection. The `NestedBool` and `NestedSet`
streams follow the same checks for Bool and Set Int. In the latter case
the set decoder takes the encoded suffix as its local identifier. The
adapter checks the original name and the exact Set Int binder before
giving it that in-memory view. The D1 record retains the qualified name.

`Logic.lean` checks applications of propositional theorems to Boolean
predicates. For two to eight leading proposition binders it introduces
fresh Booleans and applies the theorem to equalities with true. It
synthesizes intervening Decidable instances. All remaining arguments
and hypotheses are in the inferred type. Lean checks the application
before its type is serialized. The D1 key starts with `LogicBool.` and
the proof edge names the original theorem. These are Boolean instances,
not proofs of arbitrary C++L propositions. A separate truth table filter
rejects impossible and redundant Boolean premises before selection.

The exposed pass applies a theorem to standard Int, Nat or Bool instances
and unfolds an explicit list of predicates such as `IsIdempotentElem`
and `SemiconjBy`. Lean checks the application and verifies that the
expanded statement is definitionally equal to its inferred type. The D1
keys start with `ExposedInt.`, `ExposedNat.` or `ExposedBool.`. Each
record links to the original declaration and module. These 10,748
specializations do not increase the upstream inventory. Normal operator
checks, hypothesis checks and C++L proof reconstruction still apply.

The scalar pass checks natural and integer actions against ordinary
multiplication. A natural scalar acting on an integer is converted by
`Int.ofNat`. Order successors and predecessors on naturals, identity
casts and supported order bounds are reduced only when the inferred
theorem type passes Lean's definitional equality check. Applications
already handled by the predicate pass keep its reduction rules.

The separate `rewritten` pass uses the explicit list of Mathlib
equivalences in `Specialize.lean`. It builds a simplifier context with
only those rules and transports the original theorem along the resulting
equality proof. Lean checks the transported proof and its type. The pass
rejects changes in the number, order of binder kinds or proposition
status of the arguments. It also checks reductions of floor and ceiling
on integral arguments by definitional equality. `RewrittenInt.`,
`RewrittenNat.` and `RewrittenBool.` record the original theorem in
column 7. These 3,749 derived applications stay outside the declaration
totals. A type referencing a temporary local simplifier theorem cannot
enter the selected library. The C++L checker receives only the translated
statement and reconstructs its proof independently.

Run `lake env lean ../../tools/math/IndexBridges.lean` inside the pinned
Mathlib checkout to check the index interpretation. A quantifier over
`Fin n` ranges over naturals strictly below `n`. The bound guards the
body by conjunction for existence and implication for universality.
The decoder retains proof binder positions, requires the lambda domain
to match and checks the nonzero instance before translating natural casts
to a remainder. A cast between equal sizes requires the equality premise.

The interval pass specializes Set theorems mentioning interval constructors
to Int. IntervalInt keys point to Set declarations in column 7. The
decoder checks the order instance and evaluates membership at an arbitrary
integer point. It preserves each strict and inclusive endpoint and keeps
universal quantifiers inside nested relations. For unordered closed
intervals it tests both endpoint orders. Nonemptiness requires an integer
witness. Order connectivity requires membership of every integer between
two members. `SetBridges.lean` checks these interpretations.

The nested pass also supplies Nat Set and Nat or Int Finset intervals.
It retains each original carrier and the selected decidable equality,
order and local finiteness instances. Natural subtraction and predecessor
clamp at zero. Lower rays of natural numbers are finite. The same
construction at Int would have infinitely many members and is excluded
from the Finset route. Unordered half-open intervals exclude the smaller
endpoint. `lake env lean ../../tools/math/OrderBridges.lean` checks the
membership equations in the pinned checkout.

To avoid publishing a copy of the same endpoint rule for every carrier,
the shortlist compares interval expressions after ignoring the distinction
between Nat and Int in a temporary comparison key. Guards remain part of
the key. The proof driver always receives the original typed expressions.
GenericBool uses the Boolean
ring and order instances checked in Specialize.lean. The optional shortlist
enumerates Boolean inputs to exclude impossible or redundant premises.
Discovery counts each upstream declaration once, regardless of the
7,348 root arithmetic, 16,332 nested arithmetic, 776 interval, 2,860 root
Boolean, 6,031 nested Boolean, 377 propositional, 953 root set and 3,383
nested set applications.
GenericSet specializes root declarations to Set Int. The decoder checks
the projections defining lattice operations and translates inclusion
pointwise. Nested set relations keep their universal quantifier.
Unavailable instances and incompatible types leave
the original record in the inventory without a derived application.

## Batch workflow

For a complete pass after a decoder commit, run the following from the
repository root. Preserve the previous replay directory and all its linked
groups. Omit the last argument to reprove every candidate, including prior
failures, when changing the driver or checker.

```sh
work=$(bash tools/math/intake.sh tmp/math-input PREVIOUS_REPLAY)
head -12 "$work/groups"
head -12 "$work/shortlist.tsv"
cat "$work/replay"
```

Intake fingerprints its inputs and both executables before and after the
pass. It writes the newly accepted and removed rows separately. The
shortlist contains source and ID pairs for review. It includes local C++L
declarations in duplicate detection. The renderer retains the original
translations before any proof presentation changes. Intake checks both
these and the final declarations, and fails on a structural duplicate in
either published set. See `original.audit` and `audit`. The audit flags matching structures
under typed argument permutations, commutativity and reversed inequalities.
For seven to twelve parameters the audit labels one variable at a time
and explores all ties between indistinguishable positions. It compares
only complete labellings. A search exceeding 50,000 probes is reported
as an arity failure. A variable used only in hypotheses may connect two
bounds or witness membership. Intake retains such cases for review.
The broader similarity check also folds some constants and Boolean
expressions. For natural parameters it compares successor inequalities,
Boolean equality versus converse implications, and truncated subtraction
where an explicit bound rules out underflow. For a uniform integer or
natural domain it also compares negated order relations, converse
implications, and zero branches excluded by a literal or explicit guard.
All these transformations operate only on temporary comparison keys. Run
`bash tools/math/check-shortlist.sh DISCOVERY_DIRECTORY` to exercise these
comparisons on real translations, including different hypotheses.
The intake also tries to prove false from each distinct new candidate's
premises. `contradicted.tsv` lists the excluded IDs. Selection repeats
the probe for manually requested IDs. A failed probe leaves satisfiability
unknown. Probe evidence is diagnostic only and stays separate from the
actual law. To run the same check over any review table or over the
published library, use a fresh scratch directory and run

```sh
CPPL_MATH_JOBS=6 bash tools/math/premises.sh tmp/math-input REPLAY/review
CPPL_MATH_JOBS=6 bash tools/math/premises.sh tmp/math-input --published
```

The output directory contains the ID lists `contradicted` and `unknown`,
plus the probe evidence and diagnostics. Published mode exits with an
error on a contradiction. Each alpha-equivalent group of premises is
checked once and the result is propagated to all of its source IDs.

Similarity matches require manual inspection. Neither check grants
proof status. `render.sh` only regenerates candidate text in a fresh
directory. `check.sh` independently reconstructs and checks every selected
law before publication.

When a header reaches the line limit, reserve its existing names in
`sealed-headers.tsv` as sorted pairs of file stem and law name. Additional
declarations in that family go to the next numbered header. Keep the
reservations for all existing names even when retiring another law frees
space. The renderer rejects duplicate, stale and cross-family reservations.

```sh
discovery=$(bash tests/support/bounded.sh bash tools/math/discover.sh tmp/math-input)
bash tests/support/bounded.sh bash tools/math/reconstruct.sh "$discovery"
```

Discovery checks the full dump hashes and exact membership of every
selected record including its dependencies. The dependency pass checks
the type references, orders proof edges among selected declarations and
rejects cycles. External proof dependencies stay in the original environment.
Each C++L law is reproved independently. The semantic decoder handles
Boolean algebra, natural and integer arithmetic and mixed-domain casts,
including the exact Lean operator instances and MathComp boolean leq
when coerced by is_true. Unsupported nodes reject the entire record.
The internal prefix form in *.trees is emitted by decode.awk only.

The scalar dispatcher also accepts concrete Lean Nat, Int and Bool
binders in nested namespaces, including arithmetic lemmas from Omega
and Boolean simplifications from Lean Std. It also routes Rocq Stdlib
declarations outside the primary modules by the concrete inductive type
of the first binder (nat, Z, bool, N or positive). The N and positive
routes use the binary decoder, including its positive input bounds and
subtraction with lower bound one. Existing partitions take priority
when two candidates have the same normalized statement. It keeps the original module,
qualified name, type and dependency edges. For these laws the name after
`ext_` encodes underscore, dot, apostrophe and at sign as `_u`, `_d`,
`_p` and `_a`. The selection step reverses the encoding before joining
against the original D1 record. The survey's temporary names never
enter that join.

The List, Fin, Finset, Set and BitVec partitions also accept nested
names and symbols outside the simple identifier alphabet. The
`qualified_` suffix preserves ASCII letters and digits and encodes
every other UTF-8 byte in the D1 key as an underscore and two lowercase
hex digits. The pinned inputs must have no conflicting simple names.
Selection recomputes this identifier on the original records and copies
the exact matching D1 bytes. Only the decoder sees the abbreviated name.
Set `CPPL_MATH_JOBS` to an integer from 2 through 8 to replay independent
groups of changed candidates concurrently. Small groups use one worker.

The List decoder also accepts checked NestedNat.List applications.
The `List.natural_` suffix uses the scalar identifier escaping rules.
The review filter compares each original List name with earlier public
declarations, including escaped qualified names. Instantiating a public
law at a second element type cannot increase this count.

`ScalarBridges.lean` checks the Nat semiring instance for odd numbers
and equivalences for associates, irreducibility, relative primality and
divisibility. The gcd and lcm adapters encode both divisibility conditions
and quantify over every common divisor or multiple. Equality between two
gcds compares the sets of common divisors. Equality between two lcms
compares the common multiples. Lean Int uses natural absolute values
and a natural result. The Rocq Z result must be nonnegative and its
divisor quantifier ranges over integers. The corresponding Rocq
specifications include `Z.gcd_unique`, `Z.lcm_unique`,
`Z.gcd_divide_iff` and `Z.lcm_divide_iff`. Divisibility by zero means
equality with zero. These expansions have no privileged proof status.

Nested products and existential predicates over full natural, integer
or Boolean carriers keep their original scope. Strict implicit binders
are universal just like ordinary parameters. Boolean review enumerates
both truth values for each local binder, respecting nesting.
The scalar decoder checks additive monoid and group projections before
translating repeated addition as multiplication. A natural acting on an
integer is explicitly converted to an integer. It recognizes the two
identity casts only with their standard instances. Integer modular equality
requires divisibility of the difference, including at modulus zero.
On integers and naturals the square predicate uses an existential
witness of the same type. Idempotence means `x * x == x`. Left, right
and two-sided regularity all require `x != 0` for standard multiplication
on these carriers. Other instances are rejected.
`ScalarBridges.lean` checks the corresponding equations.
The decoder counts proof binders in
de Bruijn references and rejects uses of proof slots as data. Each local
witness gets a fresh name. The adapter limits the combined number of
quantifiers to twelve and accepts literal magnitudes up to 999999 for
Lean numerals and Rocq binary integer constructors. Rocq gt and ge
reverse the operands of lt and le. Existing names take priority when
that reversal results in a duplicate.

Rocq comparison tags Eq, Lt and Gt map to mathematical integers zero,
minus one and one. Lean Ordering uses the same mapping by constructor
name. Compare tests both strict directions. Reversing a comparison
negates its code. The translator checks the exact Lean Nat or Int
ordering instance. Equality of propositions lowers to equivalence.
Both native NatPow and monoid powers must match the concrete carrier
and the supported exponent.

Run `lake env lean ../../tools/math/ScalarBridges.lean` inside the pinned
Mathlib checkout to check the arithmetic identities behind the encodings
of primality, coprimality, natural congruence and negative successors.
The divisor `k + 2` ranges over all nontrivial positive divisors. No
division by zero occurs in these tests. The Lean checks supplement
the independent C++L proofs and are outside the kernel evidence path.

For the IDs in `proof-forms.txt`, a second presentation of the same
proposition enables additional kernel proofs. The input grammar accepts
membership tests on integer sets, Boolean variables, arithmetic comparisons
and logical connectives. Comparisons are indivisible atoms. Their operands
may use addition, multiplication, signed subtraction or division and
remainder by two. Variable divisors, natural subtraction, quantified goals
and partial lookups are outside this presentation. The parameters
and premises are copied unchanged. Two converse implications can use
Boolean equality. A conjunction evaluates its second operand when the
first is true and otherwise returns false. A disjunction returns true
when the first operand is true and otherwise evaluates the second.

`proof-form.awk` parses the emitted text again and compares the two truth
tables for every assignment to up to eight distinct atomic propositions.
Treating the atoms independently covers all actual memberships and
arithmetic comparisons, including assignments where the atoms coincide.
The scalar grammar also accepts absolute value on signed mathematical
integers and bitwise union or intersection of unsigned operands. It keeps
these operations inside the comparison atom. Partial operations and
unknown shapes fail closed. Negative tests change
one branch and substitute a partial lookup. The standalone checker still
replays the resulting obligations. To probe a two-column translation TSV
without changing the manifest, run
`LC_ALL=C awk -v trial=1 -f tools/math/proof-form.awk translated`.
Review duplicates in both presentations before adding IDs.

For guarded expressions, `guard-form.awk` changes only complete
parenthesized logical connectives in conclusions. For IDs in
`guard-forms.txt`, a guarded implication becomes a disjunction starting
with the negated guard. For a conjunction the right operand stays on the
true branch, and for a disjunction it stays on the false branch. This
preserves the guard on each sequence or map lookup. For IDs in
`implication-forms.txt`, the pass rewrites only implications, replacing
`A ==> B` with `A ? B : true`. The two manifests must be disjoint.
Probe a two-column TSV using `awk -v trial=1 -v conditional=1 -f tools/math/guard-form.awk`
or omit `-v conditional=1` for the first form. Compare both the original and
rewritten candidates against the library before selection. The pass never turns
two implications into eager equality. Binder scope, arithmetic atoms and
premises remain unchanged. The offline test compares the exact result for
a guarded sequence lookup and rejects a stale entry without a connective.

The additional modes in `alternative-forms.tsv` are disjoint from both
manifests. The disjunction mode changes only implication to `!A || B`.
The dual mode uses `!(A && !B)` and the two De Morgan identities with
the same operand order. Short circuiting therefore still evaluates the
second operand exactly when the original expression did.
The quantified mode replaces each complete `forall` by a negated
`exists` with a negated body and conversely. Domains, binder order and
guards around lookups stay in place. These modes preserve the text of the
hypotheses. The original form also participates in duplicate checking.
The ordered mode uses antisymmetry for equality, strict comparison
in either direction for inequality and the negated reverse comparison
for bounds. It accepts only the selected mathematical scalar families
with integer or natural parameters. The operands remain whole, including
any conditionals that guard arithmetic. The checker must prove definedness
and the resulting conclusion with the original premises.

The `offset` form exposes the starting position of a contiguous segment
as an extra natural parameter. It only opens the first existential on
the left branch of a conjunction in a list precondition. This uses
`((∃ n, P n) ∧ H → Q) ↔ (∀ n, P n ∧ H → Q)`, checked in
`ScalarBridges.lean`. Each subsequent guard and the conclusion remain
unchanged. The pass rejects name collisions, shadowing and negative
occurrences. To try it on a two-column translation table run
`LC_ALL=C awk -v trial=1 -v exposeOffset=1 -f tools/math/guard-form.awk translated`.
Use an explicit manifest entry and run intake to reconstruct the proof.
The ordinary retry sweep only considers changes to conclusions.

### Retry a page of rejected proofs

```sh
CPPL_MATH_JOBS=4 CPPL_MATH_SECONDS=25 bash tools/math/retry.sh "$replay" disjunction 128 0
```

Choose `logic`, `guard`, `conditional`, `disjunction`, `dual`, `quantified`
or `ordered`. The last
two arguments are limit and zero-based offset into the sorted original
kernel rejections. Use the same replay for every page. The first output
line names a fresh directory. It contains the original and changed TSVs,
the deduplicated candidates, and a `replay` file pointing to the checker
results and diagnostics. Empty pages have no replay. Review only the
shortlist after both original and revised duplicate checks. A timeout is
a retry hint. For publication, record the reviewed IDs in the relevant
manifest and rerun intake, selection and the complete library check.
Scratch proofs and timeout outcomes never enter the library.

C++L signed division truncates toward zero. For Rocq Z.div and Z.modulo
and Lean Int.fdiv and Int.fmod,
the translator subtracts one from the quotient and adds the divisor to
the remainder when the nonzero remainder and divisor have opposite signs.
For Lean Int.ediv and Int.emod, a negative remainder is increased by
the absolute divisor and the quotient decreased by the divisor sign.
For a natural modulus m, Int.bmod compares the Euclidean remainder
against the integer quotient (m + 1) / 2 and subtracts m at or above
that threshold. The zero-modulus case returns the dividend.
All these operations guard zero divisors before evaluating / or %.
The zero branch returns quotient zero and the original dividend as
remainder. Lean natural division and signed tdiv also return zero
at a zero divisor. The corresponding remainder returns the dividend.
`truncation.awk` applies these same cases to decoded Rocq Nat.div,
Nat.modulo, Z.quot and Z.rem. The pinned Rocq extraction checks both
zero cases and audits their assumptions. The reviewed declarations in
`direct-truncation.txt` retain direct operators under existing premises.
The translator emits both cases unless the divisor is a positive literal
or the reviewed premises establish a nonzero divisor. Natural subtraction
and predecessor clamp negative results to zero. The reviewed IDs in
`exact-subtraction.txt` retain direct subtraction where definedness was
already proved. Natural casts of signed values clamp at zero for toNat
and take the magnitude for natAbs. Extrema, sign and absolute value use
explicit conditional terms. Boolean order puts false before true.
Natural distance subtracts the smaller operand from the larger. Parity
tests compare the remainder modulo two with zero, so negative odd values
also satisfy the odd predicate.
Nat and Z divisibility compare the remainder to zero after handling
the zero divisor separately. The power decoder only expands a square.
Units of the naturals are exactly 1 and integer units are 1 and −1.
The Finset decoder specializes the carrier to mathematical integers.
It expands set operations into membership predicates. Extensional equality
and subset conclusions use an arbitrary item. Relations under connectives
and in premises keep the universal quantifier in place. The BitVec
decoder specializes an arbitrary width to the target width of unsigned.
It checks every width reference, instance and literal. Signed arithmetic,
width changes, shifts and division are outside this decoder.

The same partition routes Lean Init fixed-width declarations through
`word.awk`. It checks instances, widths, binder references and bound proofs
before emitting bounded mathematical integer laws. Addition, subtraction
and multiplication wrap at the declared width. Signed division truncates
toward zero and returns the minimum on minimum divided by −1. A zero
divisor yields quotient zero and leaves the dividend as remainder.
Conversions preserve signed values when representable and use modular
reduction for narrowing. The library selects one representative per
operation and conversion direction across widths.

Run this additional differential check against BigInt arithmetic for
all signed and unsigned byte pairs and wider boundary cases.

```sh
awk -f tools/math/word.awk -f tools/math/word-tests/operations.awk /dev/null | bash tools/math/native.sh word-tests
```

The check suite also mutates references, instances and bounds in the
selected input. Only the normal kernel replay checks the resulting laws.

The Set fragment instantiates set parameters with finite sets of integers.
Complements and the universal set occur only as membership predicates.
Disjoint sets have no shared member. Strict inclusion combines inclusion
with the negation of the reverse inclusion. Nonemptiness negates universal
absence. Nested membership implications preserve the scope of each binder.
Symmetric difference uses unequal membership bits and Boolean equivalence
uses equal bits. Lean checks the corresponding set and Boolean operations
in Specialize.lean.

The Set decoder can specialize several polymorphic carriers to mathematical
integers. A predicate parameter denotes membership in a finite set.
A unary function parameter denotes a map extended with zero at absent keys.
In declarations using global injectivity, surjectivity or bijectivity
every unary map returns its input at absent keys instead. This convention
applies throughout both the premises and the conclusion. A constant
default would preclude global injectivity and surjectivity over Int.
The empty map now represents the identity in this fragment.
Lookup is guarded by membership. This covers those specific functions,
so no result about arbitrary total functions follows from a C++L replay.
An image uses an existential preimage witness and a preimage tests
membership after applying the function. MapsTo, EqOn, InjOn, SurjOn,
BijOn and the inverse conditions retain their quantified domains.
Run `lake env lean ../../tools/math/SetBridges.lean` inside the pinned
Mathlib checkout to check the predicate equations. The index of a family
may be a Sort parameter. Specializing it at Int requires universe level 1,
while a Type parameter requires level 0. Incompatible requirements on
the same level are rejected. Indexed unions and intersections quantify
over all integer indices. Finite maps of sets supply the empty set at
absent indices. A binary function uses a nested map with a zero default
at either missing key. Both lookups require membership guards.
Range and binary image membership retain the existential witnesses.

Run `lake env lean ../../tools/math/OrderBridges.lean` for the order
interpretations. Strict covers mean one successor step for natural
numbers and integers, and insertion of a fresh element for sets. Weak
covers also permit equality. The set predicates for atoms and coatoms
use singletons and their complements. These identities describe the
full powerset even though a C++L set parameter itself is finite.

The dictionary partition accounts for 5,558 original declarations from
Lean Std hash and tree maps and sets, including the extensional variants.
It decodes 501 candidates. Deduplication leaves 85 statements for replay.
All 85 passed in the pinned run. After screening out reflexive, redundant
and unused-parameter cases, 35 were selected. The remaining 5,057 records
have decoder diagnostics, including implementation internals and proofs
about other operations. Run `bash tools/math/backlog.sh gaps dictionary`
to rank missing dependencies.

The adapter specializes keys and values to integers. It uses standard
integer equality, hashing and comparison. A key returned by a successful
lookup equals the query key in this specialization. Insertion replaces
the payload at a matching key. Insertion only when absent tests the old
map at the insertion key. Erasure removes that key. The filter predicate
uses a set, or a map of sets with missing rows interpreted as empty.
Optional equality compares payloads only when both keys are present.
Direct reads require the matching membership proof. The adapter rejects
unknown instances and does not infer representation equality from key
membership. Check the Lean correspondences with
`lake env lean ../../tools/math/DictionaryBridges.lean`.

### Multisets and fixed-length vectors

The [Multiset](families/multiset/decode.awk) and
[Vector](families/vector/decode.awk) decoders use the Lean D1 records.
The counts below refer to the integrated run after global deduplication
and the selected proof forms.

| Partition | Input | Unsupported | Decoded | Distinct candidates | Kernel accepted | Published |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Multiset | 1,440 | 865 | 575 | 510 | 323 | 156 |
| Vector | 1,278 | 446 | 832 | 662 | 423 | 144 |

Multisets over integers use `@Map<@Z,@N>` with missing counts equal to
zero. Equality compares counts at each key. Inclusion compares support,
while order compares multiplicity. Intervals have count one on their
specified integer bounds and zero elsewhere. Vector laws use sequences
of integers or naturals with explicit length equations and bounds on
finite indices. Partial reads retain their guards. See the [multiset
representation](families/multiset/SEMANTICS.md) and [vector
representation](families/vector/SEMANTICS.md) for the specializations.
Recheck all five Lean bridge files from the repository root with
`bash tests/support/bounded.sh bash tools/math/families/multiset/check-bridges.sh`.

This run used the decoders from `3bd8cb13` with the portable identifier
rename in `cb4210a5`. The [compiler replay records](backlog/experiments/README.md)
track three additional vector candidates withheld after a second build
failed to reconstruct them.

Use `bash tools/math/backlog.sh gaps multiset` or replace `multiset` with
`vector` to rank rejected operations. The review filter recognizes repeated
projections and fixed lengths without rewriting the statements sent to
the proof driver. Run `bash tools/math/check-shortlist.sh DISCOVERY` for
regressions. Only selected statements enter the headers.

For offline validation, `family-pins.tsv` covers the sorted seven-field
records of each selected partition. To regenerate it after selection,
set `SELECTED` to the absolute path of the new `library.ir` and run

```sh
mkdir -p tmp/math-pins
(cd tmp/math-pins && bash ../../tools/math/families/pin.sh "$SELECTED" ../math-input > selected.tsv)
```

Check the output before copying it to `tools/math/family-pins.tsv`.
Generation verifies the full dump digest and joins every record including
its dependency lists. The offline test checks the exact selection, reversed
input order and rejection of altered proof dependencies. A digest only
authenticates inputs. The checker still reconstructs every proof.

The maps partition uses the Option and Function declarations from the
public Lean environment. Each Option Int argument is the result of a
lookup in an independent integer map at an arbitrary key. A missing
key represents none. A present key represents some of its stored value,
including zero. A partial function uses the same lookup at its argument.
Total functions use the identity at absent keys. A Boolean predicate is
membership in an integer set. These are concrete instances of the source
theorems. No quantification over arbitrary functions is inferred.

The decoder checks universe constraints, function domains and codomains
before assigning the integer representation. It checks every binder
reference before composing functions. Universal variables at the outer
conclusion can become law parameters. Quantified premises and existential
witnesses remain in scope. From the pinned Mathlib checkout run
`lake env lean ../../tools/math/OptionBridges.lean` for the option
and function equations. Injectivity, surjectivity and bijectivity are
also checked by `SetBridges.lean`.

The Array route uses the list view of a finite Lean array. Run
`lake env lean ../../tools/math/ArrayBridges.lean` inside the pinned
Mathlib checkout for the projection equations. Push appends an element,
pop drops the last one and extraction takes the prefix ending at the
exclusive stop before dropping the start. Proofs for indexed reads,
updates, erasures and both swap indices must refer to the original
operand and index trees. Capacity has no sequence content. The original
D1 record retains its Array name. The reversible `List.array_` identifier
routes it to the sequence headers after existing list translations.
For nested specializations to Nat the prefix is `List.array_nat_`.
The shortlist compares the original array name across both routes,
including candidates in the current batch. Array traversals lower to
list operations only with the checked argument order. Full-range
filter, all and any require a zero start and the size of the original
operand. Insertions accept a proof of an inclusive upper bound.
Reads and erasures require a strict upper bound.

For optional reads, first and last elements, and searches,
the decoder keeps a presence condition and an element expression. It
compares payloads only when both values are present. An absent value
is distinct from a present zero. For conditional options the decision
must use the original comparison operands. The bridge checks include
the empty list, out-of-range lookup, left-biased choice and the first
matching index. The same rules apply to the list view of arrays.

Closed MathComp operator properties are expanded only at homogeneous
natural number instances. The decoder checks arity, both operations
and their order before expanding distributivity or interchange. The
Rocq run checks the expansions by definitional equality for arbitrary
binary natural number operations. It also checks the witness equation
for binary natural divisibility. The translation handles divisor zero
by testing the dividend directly.

The native sequence adapter reads Stdlib.Lists.List and mathcomp.boot.seq
products directly. It specializes one element type to Z, rechecks that
application in Rocq and keeps preceding natural indices universally bound.
The two nth operations put the default in different argument positions.
MathComp rot concatenates drop and take even when the offset exceeds the
length. It uses no reduction modulo the length. The public prefixes are
List.rocq_std_ and List.rocq_mc_. Both adapters share the same sequence
representation and the same duplicate checks as the Lean list adapter.

List terms become a length and a function of an index. Extensional equality
requires equal lengths and equal values at each index within both lengths.
Only a top-level conclusion can introduce an arbitrary index parameter.
Membership uses a bounded existential. Prefixes and suffixes compare
lengths before indexing. Defaulted lookups select the fallback outside
the list, and partial lookups require the bound proof for the same list
and index. Erasing or updating beyond the end preserves the input.
Insertion at the end appends one element.
An infix has a bounded starting offset. A sublist has a strictly increasing
sequence of matching positions. For a permutation the positions are distinct
and the lengths agree. This preserves repeated elements. First occurrence
uses an index at most the sequence length, a matching element if in bounds
and no earlier match. The length itself represents an unsuccessful search.
Predicate parameters use sets of accepted integer values. A finite list
observes only finitely many values. Prefix searches stop at the first
failed test or at the end of the sequence.
List.map uses integer maps with zero for missing keys. Every function on
integers agrees with such a map on the finite set of observed inputs.
Fin parameters become natural numbers with explicit strict upper bounds.
Reversal maps an index i in a range of size n to n minus (i plus one).
Fin.succAbove skips the pivot by incrementing indices at or above it.
Fin.predAbove decrements indices strictly above the pivot. Fin.pred
requires the original nonzero proof for its operand. A different proof
or a value in the proof slot is rejected.
Rocq positive numbers are represented by naturals with a strict positive
bound for each parameter. Positive subtraction and predecessor clamp
at one. The binary constructors encode twice the argument, twice the
argument plus one, and one. Binary naturals retain zero.
Equivalence becomes two implications. Review the nested products and
definedness before selecting a new import. In particular reject a total
upstream operation whose partial C++L version would exclude an input,
including division by zero or truncated subtraction in a premise.
A C++L proof alone does not establish cross-language equivalence.

## Checking only changed laws

Use a separate working directory per concurrent editor. For a first
comparison, point `--against` at a checked render containing `laws`.
Use the same compiler and checker for that baseline. For example,
after running the full check on a stable library, keep the render of
that version as `$BASE`. A selection may use its proposed `library.ir`
before installing any header.

```sh
export CPPL_MATH_ITERATIONS="$PWD/tmp/math-iterations"
bash tools/math/iterate.sh --against "$BASE" "$SELECTION/library.ir"
bash tools/math/iterate.sh --plan "$SELECTION/library.ir"
bash tools/math/iterate.sh "$SELECTION/library.ir"
```

Omit the library path to work on the tracked library. Without a baseline
or saved state the first run schedules every goal. Each run renders and
validates the inputs, checks the dependency graph and compares exact
C++L declarations including names, types, premises and proof forms.
The restricted fragment admits only standalone goals. No goal can import
a proof of another law. Reordering or deleting a goal costs no proof run.
The planner keys its last work list on the compiler, independent checker,
platform and batch scripts. A changed toolchain forces a fresh pass.
A corrupt list fails closed. Choose a new work directory to start clean.
A failed proof leaves the previous list in place. `--plan` prints a
candidate path without running the prover or advancing the list.

This state only schedules local work. No consumer may use it as evidence.
The release path always runs the combined client, both independent passes
per header, erasure checks and mutation controls. Run
`bash tools/math/check-iterate.sh tmp` to test invalidation and rejection.

## Corpus and verification results

The public library contains 6,232 laws across 45 headers. It combines
6,165 selected environment records with 67 local laws. The latest
[import batch](batches/README.md) added 436 laws from 358 Lean, 69
Stdlib and nine MathComp declarations. The
[recovery pass](backlog/README.md#replaying-the-original-proof-queue)
added 792 laws after checking the original statements again. The
[typed selection](ports/GENERAL-REPLAY.md#typed-release) added 577
Laws with exact Lean source records and fresh C++L proofs. The
[P5 selection](ports/README.md#publishing-a-reviewed-selection) added
378 laws to this total, including 316 from Stdlib and 62 from MathComp.

The [native audit](NATIVE.md) covers every original declaration below.
The last row counts independent C++L replay in the original discovery
pipeline. The later schema passes have separate candidate queues.

| Pinned import run | Count |
| --- | ---: |
| Upstream declarations indexed | 296,619 |
| Theorem records from Mathlib modules within that index | 230,560 |
| Direct references in declaration types | 4,926,579 |
| Direct references in proof and definition bodies | 8,614,195 |
| Candidate translations that passed independent kernel replay | 10,317 of 14,744 |

Discovery writes the index totals to `counts`. Each declaration is counted
once per environment and fully qualified name. The combined MathComp dump
also contains Stdlib, which is counted only in the standalone dump.
The direct reference totals count each dependency once per declaration
in each of the type and body columns. They include references to external
definitions. They measure dependency analysis, not the number of proofs.

The first run produced 279,034 Lean records including 230,560 in Mathlib
modules, 9,853 Stdlib records and 7,732 MathComp records. See `other`
for out-of-scope namespaces, *.unsupported and *.refused for rejected
trees and `aliases` for repeated keys or names. Native declarations take
priority. Parameter renaming and whitespace are normalized. Algebraic
equivalence, redundant specializations and vacuous hypotheses still need
review.

The replayer processes at most 128 declarations per batch. It removes
only lines diagnosed by the driver, recompiles all survivors, requires
exact-name kernel replay and accounts for every input. The pinned run
yielded 10,317 entries in `review` and 4,427 in `rejected`. They include
variants and existing laws. Only the selected library counts as published.
Each group retains its diagnostics and evidence.
Run `bash tools/math/stats.sh REPLAY` with the printed replay directory
to compare the root README and this table with the discovery counts, candidate accounting
and generated header totals. Use the offline CTest separately to reprove
the published library.

For independent workers, `bash tools/math/parallel.sh DIR 3` distributes
the candidate TSV round-robin and checks the combined multiset. The
worker count ranges from two to eight. Each worker keeps its own log.
`bash tools/math/incremental.sh DIR PREVIOUS_REPLAY` can reuse complete
groups from a previous run with the same toolchain. An optional third
argument is a two-column TSV of previously rejected source and short ID
pairs to retry. Unknown, duplicate or absent pairs stop the run. If a
separate batch already checked exactly the delta with the same toolchain,
set `CPPL_MATH_DELTA_REPLAY` to its replay directory and omit the third
argument. The merge requires retained successes and a nonempty delta.
It compares the entire changed candidate set, pending batches and outcome
accounting. A stale batch fails closed. This saves an extra round of proof
search when indexing a reviewed correction. The release gate is unchanged.

Review
both renderings with `bash tools/math/native.sh shortlist BASE REVIEW LOCAL --decisions` to see
a reason and a matching ID where available. A signature hit is a review
hint only. See the [List v2 report](backlog/experiments/README.md#list-expansion-v2)
for an example of complete handoff accounting. Removed or changed
successes invalidate the whole group. Unchanged failures carry forward
as diagnostics. Use a fresh replay after changing the prover. Both tools
are for discovery. The library check always generates fresh evidence.

For incremental discovery, partition the exact candidate TSV into
disjoint directories, each with a file named `candidates`. Run
reconstruct.sh on each directory. `bash tools/math/combine.sh DISCOVERY REPLAY1 REPLAY2`
checks the complete multiset against discovery and prints an index
directory for stats.sh and select.sh. Keep the replay directories in
place. The index links their existing evidence. For slow cases set
`CPPL_MATH_SECONDS=30` to bisect timed out groups. Each half gets
a fresh proof attempt. Only a singleton timeout yields resource-limit.
Timing varies by machine. Leave the limit unset for a deterministic run.
Published figures use untimed batches. All selected statements still
go through the combined compilation and both complete per-header passes
in check.sh. Export evidence from individual header clients. A single
evidence document for all headers exceeds the serializer's form limit.

Use `bash scripts/cppl-context math TOPIC --replay REPLAY` to see up to
12 unpublished names. Replace TOPIC with one exact math_ identifier
and add `--detail` to inspect its translation.
For compact batch triage run `bash tools/math/native.sh shortlist EVIDENCE/translated REPLAY/review`
with the directories from check.sh and reconstruct.sh. This optional
filter writes candidate IDs to stdout and aggregate reasons to stderr.
It compares parameter permutations, commutative operators, min/max
branches and directions of equivalences. It conservatively skips some
useful laws, including cases with variables only in premises. Review
each family for domain restrictions and specialization overlap before
selection. These heuristics have no role in proof acceptance.
For an expansion, save the first two tab-separated fields of reviewed
rows in a request file. Run `bash tools/math/select.sh REPLAY REQUESTS`
with the printed replay directory and that file. It resolves identifiers
to the extracted records and writes a sorted proposed library.ir under
the replay directory. Missing and rejected requests fail. MC means
mathcomp.boot.ssrnat, Lean Z means Int. Review the proposed diff,
replace tools/math/library.ir with the approved selection and rerun
the native assumption audit, discovery, generation and CTest. Review
changed headers and update counts and notices. Never hand-edit evidence.
Refresh the [import queue](backlog/README.md) with
`bash tools/math/backlog.sh build REPLAY` after updating the published
results. Check it with `bash tools/math/backlog.sh check REPLAY`.

```sh
bash tests/support/bounded.sh bash tools/math/check.sh \
  build/dev/bin/cppl build/dev/bin/cppl-recheck tmp generate
ctest --test-dir build/dev -R '^e2e_math_library$' --output-on-failure
```
