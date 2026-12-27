#!/usr/bin/env bash
# The refinement front end end to end: the writers record the schema the Rocq
# model decodes, the extracted checker matches what this compiler records and
# refuses it changed, and Rocq itself evaluates the certification.
set -euo pipefail
[[ $# == 8 ]] || exit 2
root=$1 compiler=$2 schema=$3 cursors=$4 checker=$5 model=$6 prover=$7 work=$8
mkdir -p "$work"
"$schema" > "$work/schema.written"
awk -f "$root/tests/formal/refinement_schema.awk" "$work/schema.written" "$root/formal/rocq/CompilationSnapshotSchema.v"
bash "$root/tests/formal/refinement_laws.sh" "$root" "$compiler" "$checker" "$work/laws"

# Version 5 cannot express these dependencies. A capture must not publish
# the reduced goal alone or leave a stale wire file for the next replay.
refuse_projection() {
    local status=0
    printf 'stale\n' > "$work/unsupported.refinement.wire"
    CPPL_CAPTURE_REFINEMENT=1 "$compiler" -std=c++23 -fsyntax-only "$1" \
        "--cppl-emit-evidence=$work/unsupported" > "$work/unsupported.out" 2>&1 || status=$?
    if [[ $status != 1 || -e "$work/unsupported" || -e "$work/unsupported.refinement.wire" ]] ||
        ! grep -Fq "error [unsupported-semantics]: $2" "$work/unsupported.out"; then
        cat "$work/unsupported.out" >&2
        exit 1
    fi
}
printf 'law same(@Type T,T x) proves(x==x);\n' > "$work/typed.cpp"
refuse_projection "$work/typed.cpp" "refinement capture cannot represent typed Law same"
# The standalone evidence check runs before snapshot capture.
refuse_projection "$root/tests/fixtures/trusted_memory_use.cpp" \
    "standalone proof artifacts cannot preserve trusted memory requests"

capture() {
    local unit
    unit=$(basename "$1" .cpp)
    CPPL_CAPTURE_REFINEMENT=1 "$compiler" -std=c++23 -fsyntax-only -I"$root/include" \
        "--cppl-emit-evidence=$work/$unit" "$1" > "$work/$unit.out" 2>&1 || { cat "$work/$unit.out" >&2; exit 1; }
}
# The smallest unit the scalar certification admits.
cat > "$work/identity.cpp" <<'SOURCE'
verified int identity(int x)
    ensures (result == x)
{
    return x;
}
SOURCE
capture "$work/identity.cpp"
"$root/tools/formal/test-refinement-transport.sh" "$checker" "$work/identity.refinement.wire" "$work/certified.wire"

# certify UNIT CLAIMS FUNCTIONS: the goals the model reconstructs from the
# observation are provable, and the observation with their proofs is certified.
certify() {
    local unit=$1 result
    CPPL_REPLAY_BUILD_ERASURE=1 capture "$work/$unit.cpp"
    "$checker" --goals "$work/$unit.refinement.wire" > "$work/$unit.goals"
    "$prover" "$work/$unit.refinement.wire" "$work/$unit.goals" "$work/$unit.certified.wire"
    result=$("$root/tools/formal/validate-refinement.sh" "$checker" --certify-scalar "$work/$unit.certified.wire")
    [[ $result == "SCALAR-FRAGMENT-CERTIFIED claims=$2 functions=$3" ]] || {
        echo "unexpected certificate of $unit: $result" >&2; exit 1; }
    result=$("$root/tools/formal/validate-refinement.sh" "$checker" --certify-erasure \
        "$work/$unit.certified.wire" "$work/$unit.erasure")
    [[ $result == "SCALAR-ERASURE-CERTIFIED claims=$2 functions=$3" ]] || {
        echo "unexpected erasure certificate of $unit: $result" >&2; exit 1; }
}
# SPEC: ERASE-005. Retain the accepted analysis and its proof. Only the
# separate runtime observation changes, including in the callee cases.
refuse_runtime() {
    local unit=$1 status=0
    sed "$3" "$work/$unit.erasure" > "$work/runtime.changed"
    if cmp -s "$work/$unit.erasure" "$work/runtime.changed"; then
        echo "missing runtime mutation site: $2" >&2; exit 1
    fi
    "$checker" --certify-erasure "$work/$unit.certified.wire" "$work/runtime.changed" \
        > "$work/runtime.out" 2> "$work/runtime.err" || status=$?
    [[ $status == 1 && ! -s "$work/runtime.out" && -s "$work/runtime.err" ]] || {
        echo "accepted or crashed on altered runtime $2 (exit $status)" >&2; exit 1; }
}
# refuse_changed UNIT WHAT EDIT: the certified input, changed, has no certificate.
refuse_changed() {
    local unit=$1 status=0
    sed "$3" "$work/$unit.certified.wire" > "$work/$unit.changed.wire"
    if cmp -s "$work/$unit.certified.wire" "$work/$unit.changed.wire"; then
        echo "$unit no longer records the text this change edits: $2" >&2; exit 1
    fi
    "$checker" --certify-scalar "$work/$unit.changed.wire" > "$work/$unit.changed.out" 2> "$work/$unit.changed.err" || status=$?
    [[ $status == 1 && ! -s "$work/$unit.changed.out" && -s "$work/$unit.changed.err" ]] || {
        echo "$unit was certified after a change: $2 (exit $status)" >&2; exit 1; }
}
bytes_of() { printf '%s' "$1" | od -An -v -tx1 | tr -d ' \n'; }

# A precondition: what Clang resolved, what the VIR states and what is owed.
cat > "$work/bounded_identity.cpp" <<'SOURCE'
verified int bounded_identity(int x)
    expects (x > 0)
    ensures (result == x)
{
    return x;
}
SOURCE
certify bounded_identity 2 1
refuse_runtime bounded_identity 'parameter index' 's/(R CParameterRef (N 0)/(R CParameterRef (N 1)/'
refuse_runtime bounded_identity 'version' 's/ErasedExecution (N 2)/ErasedExecution (N 3)/'
refuse_runtime bounded_identity 'earlier version' 's/ErasedExecution (N 2)/ErasedExecution (N 1)/'
refuse_runtime bounded_identity 'proof bytes' "s/$(bytes_of 'expects (x > 0)')/$(bytes_of 'expects (x > 1)')/"
refuse_runtime bounded_identity 'runtime bytes' "s/$(bytes_of 'return x;')/$(bytes_of 'return 1;')/2"
refuse_changed bounded_identity 'the precondition Clang resolved' 's/(R CBinary (N 9) /(R CBinary (N 7) /'
refuse_changed bounded_identity 'the precondition the VIR states' 's/(R VBinary (N 7) /(R VBinary (N 5) /'
refuse_changed bounded_identity 'both statements of the precondition' \
    's/(R CBinary (N 9) /(R CBinary (N 7) /; s/(R VBinary (N 7) /(R VBinary (N 5) /'

# Locals and calls of verified functions. A callee's body is the one
# validated before its caller, and its precondition is owed at the call.
cat > "$work/locals_and_calls.cpp" <<'SOURCE'
verified int floored(int x)
    expects (x > -1000 && x < 1000)
    ensures (result >= 0 && result < 1000)
{
    int kept = x < 0 ? 0 : x;
    return kept;
}

verified int following(int x)
    expects (x >= 0 && x < 1000)
    ensures (result == x + 1)
{
    return x + 1;
}

verified int stepped(int x)
    expects (x > -1000 && x < 1000)
    ensures (result > 0)
{
    const int start = floored(x);
    return following(start);
}
SOURCE
certify locals_and_calls 6 3
floored=$(bytes_of 'c:@F@floored#I#') following=$(bytes_of 'c:@F@following#I#')
refuse_runtime locals_and_calls 'callee' "s/(R CCall (B x$following)/(R CCall (B x$floored)/"
refuse_runtime locals_and_calls 'body of callee' 's/(R CIntLiteral (I 1))/(R CIntLiteral (I 2))/'
refuse_changed locals_and_calls 'the callee Clang resolved' "s/(R CCall (B x$following)/(R CCall (B x$floored)/"
refuse_changed locals_and_calls 'the callee the VIR names' "s/(R VCall (B x$following)/(R VCall (B x$floored)/"
refuse_changed locals_and_calls 'the callee on both sides' \
    "s/(R CCall (B x$following)/(R CCall (B x$floored)/; s/(R VCall (B x$following)/(R VCall (B x$floored)/"
refuse_changed locals_and_calls 'a call of a function the unit does not certify' \
    's/(R CExposedCall (B x[0-9a-f]*)/(R CExposedCall (B x00)/'
refuse_changed locals_and_calls 'a call an initialized object depends on' \
    's/\((R CExposedCall \((B x[0-9a-f]*) \)\{3\}(R Location (B x[0-9a-f]*) (N [0-9]*) (N [0-9]*)) (B x) (N 0) \)(B x)/\1(B x00)/'
refuse_changed locals_and_calls 'the version of the object Clang reads' 's/(R CPlaceRef (N \([0-9]*\))/(R CPlaceRef (N 9\1)/'
refuse_changed locals_and_calls 'the version of the object the VIR reads' 's/(R VPlaceRef (N \([0-9]*\))/(R VPlaceRef (N 9\1)/'

# Early returns, updates of locals, a division and a conversion.
cat > "$work/branches_and_updates.cpp" <<'SOURCE'
verified int clamped(int x)
    ensures (result >= 0 && (result == x || x < 0))
{
    if (x < 0) {
        return 0;
    }
    return x;
}

verified int magnitude(int x)
    expects (x > -100)
    ensures (result >= 0)
{
    int kept = x;
    if (kept < 0) {
        kept = -kept;
    }
    return kept;
}

verified unsigned doubled(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    unsigned total = x;
    total += x;
    return total;
}

verified long halved(int x)
    expects (x >= 0)
    ensures (result <= x)
{
    return static_cast<long>(x / 2);
}
SOURCE
certify branches_and_updates 8 4
refuse_runtime branches_and_updates 'branch' 's/(R CBinary (N 7) /(R CBinary (N 9) /'
refuse_runtime branches_and_updates 'divisor' 's/(R CIntLiteral (I 2))/(R CIntLiteral (I 0))/'
refuse_changed branches_and_updates 'the branch Clang resolved' 's/(R CBinary (N 7) /(R CBinary (N 9) /'
refuse_changed branches_and_updates 'the branch the VIR lowers' 's/(R VBinary (N 5) /(R VBinary (N 7) /'
refuse_changed branches_and_updates 'the divisor Clang resolved' 's/(R CIntLiteral (I 2))/(R CIntLiteral (I 3))/'
refuse_changed branches_and_updates 'the divisor on both sides' \
    's/(R CIntLiteral (I 2))/(R CIntLiteral (I 0))/; s/(R VIntLiteral (I 2))/(R VIntLiteral (I 0))/'

# What the fragment does not model has no goals, so nothing to certify.
cat > "$work/unmodeled_loop.cpp" <<'SOURCE'
verified unsigned counted(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        ++i;
    }
    return i;
}
SOURCE
cat > "$work/unmodeled_bits.cpp" <<'SOURCE'
verified unsigned masked(unsigned x)
    ensures (result <= 15u)
{
    return x & 15u;
}
SOURCE
for unit in unmodeled_loop unmodeled_bits; do
    capture "$work/$unit.cpp"
    "$checker" --observe "$work/$unit.refinement.wire" > /dev/null
    status=0
    "$checker" --goals "$work/$unit.refinement.wire" > "$work/$unit.goals" 2> "$work/$unit.err" || status=$?
    [[ $status == 1 && ! -s "$work/$unit.goals" ]] && grep -Fq 'independent goals unavailable' "$work/$unit.err" || {
        echo "goals were built for a unit outside the fragment: $unit (exit $status)" >&2; exit 1; }
done

# Clauses that are formal propositions and calls, a Law and its proof.
cat > "$work/stated_propositions.cpp" <<'SOURCE'
pure unsigned following(unsigned x) {
    return x + 1u;
}

verified unsigned unchanged(unsigned x)
    ensures ((x < 10u ==> result < 10u) && following(result) == following(x))
{
    return x;
}

law following_adds_one(unsigned x)
    expects (x < 10u)
    proves (following(x) == 1u + x);

proof following_adds_one_holds(unsigned x)
    proves (following_adds_one(x))
{
    assume small : x < 10u;
    refl;
}

// A Law whose name and proposition Clang gives two declarations.
law small_follows(unsigned x)
    proves (x < 10u ==> following(x) == 1u + x);

proof small_follows_holds(unsigned x)
    proves (small_follows(x))
{
    assume small : x < 10u;
    refl;
}

proof unchanged_is_itself(unsigned x)
    proves (following(x) == following(x))
{
    refl;
}
SOURCE
certify stated_propositions 7 1
refuse_runtime stated_propositions 'pure helper used only by specifications' 's/(R CIntLiteral (I 1))/(R CIntLiteral (I 2))/'
refuse_changed stated_propositions 'the proposition Clang resolved' 's/(R CImplication /(R CConnective (N 1) /'
refuse_changed stated_propositions 'the proposition the VIR states' 's/(R VImplication /(R VConnective (N 1) /'
refuse_changed stated_propositions 'the proposition on both sides' \
    's/(R CImplication /(R CConnective (N 1) /; s/(R VImplication /(R VConnective (N 1) /'
refuse_changed stated_propositions 'the declaration a Law is read from' \
    "s/\((L (B x$(bytes_of following_adds_one)) (B x[0-9a-f]*) \)(B x[0-9a-f]*)/\1(B x00)/"
refuse_changed stated_propositions 'the declaration a proof is read from' \
    "s/(L (B x$(bytes_of unchanged_is_itself)) (B x[0-9a-f]*))/(L (B x$(bytes_of unchanged_is_itself)) (B x00))/"
refuse_changed stated_propositions 'the Law a proof names' \
    "s/\((L (B x$(bytes_of following_adds_one)) \)(B x[0-9a-f]*)/\1(B x00)/"
refuse_changed stated_propositions 'a withheld association of a Law' \
    "s/(L (B x$(bytes_of following_adds_one)) (B x[0-9a-f]*) (B x[0-9a-f]*) (B x[0-9a-f]*))/(L)/"

# CONTRACT-024. One probe per written clause: a function's row names its
# postconditions, then its preconditions, and a Law's row its premises.
cat > "$work/repeated_clauses.cpp" <<'SOURCE'
verified int larger_of(int a, int b)
    expects (a >= 0)
    expects (b > 0)
    ensures (result >= a)
    ensures (result >= b)
{
    if (a > b) {
        return a;
    }
    return b;
}

law ordered(int a, int b, int c)
    expects (a < b)
    expects (b < c)
    proves (a < c);

verified int single(int a)
    expects (a > 0)
    ensures (result == a)
{
    return a;
}
SOURCE
certify repeated_clauses 5 2
larger=$(bytes_of 'c:@F@larger_of#I#I#') ordered=$(bytes_of ordered)
refuse_changed repeated_clauses 'the order of two postcondition probes' \
    "s/(L (B x$larger) (B x\([0-9a-f]*\)) (B x\([0-9a-f]*\)) /(L (B x$larger) (B x\2) (B x\1) /"
refuse_changed repeated_clauses 'a postcondition probe withheld' \
    "s/(L (B x$larger) (B x[0-9a-f]*) /(L (B x$larger) /"
refuse_changed repeated_clauses 'the order of two premise probes' \
    "s/\((L (B x$ordered) (B x[0-9a-f]*) (B x[0-9a-f]*) \)(B x\([0-9a-f]*\)) (B x\([0-9a-f]*\)))/\1(B x\3) (B x\2))/"
refuse_changed repeated_clauses 'a premise probe withheld' \
    "s/\((L (B x$ordered) (B x[0-9a-f]*) (B x[0-9a-f]*) (B x[0-9a-f]*)\) (B x[0-9a-f]*))/\1)/"

# Units that together write most kinds of record. Every claim is replayed.
for unit in refined_evidence_consumers unsafe_exits_adversarial entry_values trust_closure disjunction \
    mathematical_collections indexed_collections integer_domains feature_interactions uninitialized_locals ghost_state \
    signed_arithmetic nonlinear_arithmetic dependent_signatures collection_bound_calls; do
    capture "$root/tests/fixtures/$unit.cpp"
    result=$("$root/tools/formal/validate-refinement.sh" "$checker" --observe "$work/$unit.refinement.wire") || {
        echo "observation refused: $unit" >&2; exit 1; }
    printf '%s: %s\n' "$unit" "$result"
done

# EXPR-002. Removing a whole continuation leaves a well-formed list of
# expressions. Reject the resulting edge in either tree independently.
capture "$root/tests/fixtures/operand_orders.cpp"
orders="$work/operand_orders.refinement.wire"
"$root/tools/formal/validate-refinement.sh" "$checker" --observe "$orders"
for edge in '(R CExceptionalEdge (L) (L ' '(R VExceptionalEdge (L '; do
    awk -v edge="$edge" '
        {
            start = index($0, edge)
            if (!start) exit 1
            start += length(edge)
            if (substr($0, start, 1) != "(") exit 1
            for (i = start; i <= length($0); ++i) {
                c = substr($0, i, 1)
                if (c == "(") depth++
                if (c == ")" && --depth == 0) break
            }
            if (substr($0, i+1, 2) != " (") exit 1
            print substr($0, 1, start-1) substr($0, i+2)
        }' "$orders" > "$work/one-path.wire"
    status=0
    "$checker" --observe "$work/one-path.wire" > "$work/path.out" 2> "$work/path.err" || status=$?
    [[ $status == 1 && ! -s "$work/path.out" && -s "$work/path.err" ]] || {
        echo "accepted or crashed on a missing continuation in $edge (exit $status)" >&2; exit 1; }
done

# RUNTIMECHECK-014/015. A real runtime dependency survives observation.
# The strict scalar checker must refuse the unit before proposing goals.
cat > "$work/validated.cpp" <<'SOURCE'
type Positive = int where (self > 0);
verified int validated(int input) ensures (result > 0) {
    if (validate<Positive>(input)) return input;
    return 1;
}
SOURCE
capture "$work/validated.cpp"
grep -Fq '(R ORuntimeCheck ' "$work/validated.refinement.wire"
"$root/tools/formal/validate-refinement.sh" "$checker" --observe "$work/validated.refinement.wire"
status=0
"$checker" --goals "$work/validated.refinement.wire" > "$work/validated.goals" 2> "$work/validated.err" || status=$?
[[ $status == 1 && ! -s "$work/validated.goals" ]] && grep -Fxq 'independent goals unavailable' "$work/validated.err" || {
    echo "expected refusal of runtime-dependent scalar goals (exit $status)" >&2; exit 1; }

# A malformed binder is not a constant and must not disappear on admission.
sed -E 's/(R BoundIndex \(N [0-9]+\) \(N [0-9]+\) \(N )[0-9]+/\10/' \
    "$work/indexed_collections.refinement.wire" > "$work/invalid-index.wire"
if cmp -s "$work/indexed_collections.refinement.wire" "$work/invalid-index.wire"; then
    echo 'missing collection index in the observation' >&2
    exit 1
fi
status=0
"$checker" --observe "$work/invalid-index.wire" > "$work/index.out" 2> "$work/index.err" || status=$?
[[ $status == 1 && ! -s "$work/index.out" && -s "$work/index.err" ]] || {
    echo "accepted or crashed on a zero-width collection index (exit $status)" >&2; exit 1; }

# Computed bounds must retain their operation and arity. Corrupt an
# addition into an unknown tag without changing either of its children.
sed -E 's/(R BoundIndex \(N [0-9]+\) \(N 0\) \(N 32\) false false \(N )7\)/\199)/' \
    "$work/indexed_collections.refinement.wire" > "$work/invalid-operation.wire"
if cmp -s "$work/indexed_collections.refinement.wire" "$work/invalid-operation.wire"; then
    echo 'missing computed collection index in the observation' >&2
    exit 1
fi
status=0
"$checker" --observe "$work/invalid-operation.wire" > "$work/operation.out" 2> "$work/operation.err" || status=$?
[[ $status == 1 && ! -s "$work/operation.out" && -s "$work/operation.err" ]] || {
    echo "accepted or crashed on an unknown index operation (exit $status)" >&2; exit 1; }

# DEP-009, ARITH-005. The observation was compiled in C++23. Require
# both directions with the newer operand rules. Retag a two-argument
# shift as a unary minus and require rejection by the typed reader.
for op in 26 27; do
    pattern="R BoundIndex \\(N [0-9]+\\) \\(N 0\\) \\(N 32\\) false false \\(N $op\\)"
    grep -Eq "$pattern" "$work/indexed_collections.refinement.wire" || {
        echo "missing C++20 shift operation $op" >&2; exit 1; }
    sed -E "s/($pattern)/R BoundIndex (N 0) (N 0) (N 32) false false (N 4)/" \
        "$work/indexed_collections.refinement.wire" > "$work/shift-arity.wire"
    status=0
    "$checker" --observe "$work/shift-arity.wire" > "$work/shift.out" 2> "$work/shift.err" || status=$?
    [[ $status == 1 && ! -s "$work/shift.out" && -s "$work/shift.err" ]] || {
        echo "malformed shift $op was not rejected (exit $status)" >&2; exit 1; }
done

# The same certification, evaluated by Rocq instead of the extracted program.
. "$root/tools/formal/rocq-env.sh"
"$root/tools/formal/validate-refinement.sh" "$checker" --rocq-scalar "$work/certified.wire" > "$work/Observed.v"
cat > "$work/larger.cpp" <<'SOURCE'
int larger(int a, int b) {
    return a < b ? b : a;
}
SOURCE
"$cursors" "$work/larger.cpp" 'c:@F@larger#I#I#' "$work/cursors.metadata" -- -std=c++23 > "$work/Cursors.v"
cat >> "$work/Cursors.v" <<'COQ'
Example larger_is_executable :
  match extracted_executable_candidate with Some _ => True | None => False end /\
  match extracted_invoke [3;5]%Z 20 with
  | FinishedCandidate (NativeExecution.Returned _ v) => integer v = 5%Z
  | _ => False end.
Proof. vm_compute. split; [exact I|reflexivity]. Qed.
COQ
cd "$work"
"$COQC" -q -Q "$model" CppL Observed.v > observed.audit
[[ $(cat observed.audit) == 'Closed under the global context' ]] || { cat observed.audit >&2; exit 1; }
"$COQC" -q -Q "$model" CppL Cursors.v
echo 'refinement front end passed'
