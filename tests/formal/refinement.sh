#!/usr/bin/env bash
# The refinement front end end to end: the writers record the schema the Rocq
# model decodes, the extracted checker matches what this compiler records and
# refuses it changed, and Rocq itself evaluates the certification.
set -euo pipefail
[[ $# == 7 ]] || exit 2
root=$1 compiler=$2 schema=$3 cursors=$4 checker=$5 model=$6 work=$7
mkdir -p "$work"
"$schema" > "$work/schema.written"
awk -f "$root/tests/formal/refinement_schema.awk" "$work/schema.written" "$root/formal/rocq/CompilationSnapshotSchema.v"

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

# Units that together write most kinds of record. Every claim is replayed.
for unit in refined_evidence_consumers unsafe_exits_adversarial entry_values trust_closure disjunction \
    mathematical_collections integer_domains feature_interactions uninitialized_locals ghost_state; do
    capture "$root/tests/fixtures/$unit.cpp"
    result=$("$root/tools/formal/validate-refinement.sh" "$checker" --observe "$work/$unit.refinement.wire") || {
        echo "observation refused: $unit" >&2; exit 1; }
    printf '%s: %s\n' "$unit" "$result"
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
