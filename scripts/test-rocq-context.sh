#!/usr/bin/env bash
# Pure navigation fixtures. No proof toolchain or external graph required.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
context() { bash scripts/cppl-context rocq "$@"; }
reject() {
    local output
    if output=$(context "$@" 2>"$work/error"); then
        echo "Unexpected success: $*" >&2
        exit 1
    fi
    [[ -z $output ]]
}

context changed >/dev/null
context theorem ErasureCore.execute_erasure | { grep -q '^Theorem execute_erasure ' && cat > /dev/null; }
# Create a small source and scheduler snapshot without touching the actual build.
mkdir -p "$work/formal/rocq" "$work/scripts" "$work/build"
cp scripts/{cppl-context,rocq-context.sh,rocq-*.awk,agent-log.sh} "$work/scripts/"
cd "$work"
export CPPL_COQ_BUILD_DIR=build CPPL_COQ_PROFILE_DIR=build
cat >formal/rocq/A.v <<'SOURCE'
(* Lemma fake : (* nested *) True. *)
Definition text := "Qed. (* *)".
Lemma shared :
  True.
Proof.
  exact I.
Qed.
Definition transparent : True.
Proof. exact I. Defined.
Lemma unfinished : True. Admitted.
SOURCE
printf 'From CppL Require Import\n A.\nLemma shared : True. Proof. exact I. Qed.\n' >formal/rocq/B.v
printf 'From CppL Require Import B.\n' >formal/rocq/C.v
context module A | { grep -Fxq '3 Lemma shared' && cat > /dev/null; }
reject theorem fake
reject theorem shared
reject proof A.unfinished
reject module ../A
reject proof A.shared --budget 4
diff -u <(sed -n '3,4p' formal/rocq/A.v) <(context theorem A.shared)
diff -u <(sed -n '3,7p' formal/rocq/A.v) <(context proof A.shared)
context proof transparent | { grep -Fxq 'Proof. exact I. Defined.' && cat > /dev/null; }
context users A | { grep -q '^Approximate' && cat > /dev/null; }
context deps B | { grep -Fxq A && cat > /dev/null; }
context impact A | { grep -Fxq C && cat > /dev/null; }
cp formal/rocq/*.v build/
printf 'A\nB\nC\n' >build/.coq-modules
printf 'A.vo : A.v\nB.vo : B.v A.vo\nC.vo : C.v B.vo\n' >build/depends.txt
awk -f "$root/tools/formal/rocq-build-graph.awk" build/.coq-modules build/depends.txt >build/.rocq-build.mk
context users A | { grep -q '^Scheduler snapshot' && cat > /dev/null; }
[[ $(context users A | tail -n +2) == B ]]
[[ $(context impact A | tail -n +2) == $'B\nC' ]]
printf '(* source change *)\n' >>formal/rocq/B.v
context impact A | { grep -q '^Approximate' && cat > /dev/null; }

reject cache
printf 'seconds\tstatus\tmodule\n2.5\tcompiled\tA\n0\tshared\tB\n0\tlocal\tC\n0\tfailed\tD\n' >build/coq-timing.tsv
context cache | { grep -Fxq 'visited=4 compiled=1 local=1 shared=1 failed=1' && cat > /dev/null; }
[[ $(context slowest --limit 1 | tail -1) == $'2.5\tcompiled\tA' ]]
context timing B | { grep -Fxq $'0\tshared\tB' && cat > /dev/null; }
reject timing Unknown
reject slowest --limit 0
printf 'seconds\tmodule\tcommand\n0.02\tA\tChars 3 - 10\n' >build/coq-command-timing.tsv
context timing A --commands | { grep -q 'Chars 3 - 10' && cat > /dev/null; }
printf 'broken\n' >build/coq-timing.tsv
reject cache
if result=$(sh scripts/agent-log.sh agent-rocq sh -c 'echo "File \"A.v\", line 6, characters 2-4:"; echo "Error: sample"; exit 19'); then
    exit 1
else
    [[ $? == 19 && $result == *"Nearby declaration: shared"* && $result == *"Error: sample"* ]]
fi
grep -Fxq 'Error: sample' tmp/agent/agent-rocq.*
cd "$root"
echo 'ok: Rocq source queries, graph freshness, timing and diagnostic status'
