#!/usr/bin/env bash
# SPEC: PROP-002 PROOF-003 PROOF-011 FORALL-001 EQ-007 DEP-003 DEP-007
# SPEC: INDUCT-001 INDUCT-002 INDUCT-003 INDUCT-005 LOOP-002 CONTRACT-001
# SPEC: CONTRACT-002 CONTRACT-009 VERIFIED-008 VERIFIED-009 EXCEPT-001 ERASE-002
set -euo pipefail
CPPL=$1
FIXTURES=$2
WORK=$3
CLANG=$4
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/judgments.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    dir="$run/$standard"
    mkdir "$dir"
    "$CPPL" "-std=$standard" "$FIXTURES/foundation_judgments.cpp" -o "$dir/program" \
        --cppl-trust-report "--cppl-emit-evidence=$dir/proofs" \
        "--cppl-emit-projection=$dir/runtime.ii" > "$dir/report"
    grep -Eq '^Proof declarations proven: +9$' "$dir/report"
    grep -Eq '^Function contracts proven: +2$' "$dir/report"
    grep -Eq '^Call preconditions proven: +2$' "$dir/report"
    grep -Eq '^Loop invariants proven: +4$' "$dir/report"
    grep -Eq '^Loop measures proven: +1$' "$dir/report"
    grep -Eq '^Unresolved obligations: +0$' "$dir/report"
    "$CPPL_TOOL" "$dir/proofs" > "$dir/replay"
    grep -q '^cppl-recheck: 18 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 18 obligations' "$dir/replay"
    # Indexed aliases retain their ordinary C++ carrier. Every symbolic
    # index disappears and only the inert template argument remains.
    grep -Eq 'using Slot *= *unsigned;' "$dir/runtime.ii"
    test "$(grep -o 'Slot<0>' "$dir/runtime.ii" | wc -l)" -eq 4
    if grep -Eq 'Slot<n>|\b(proof|where|verified|expects|ensures|invariant|decreases|induction|zero_plus|all_slots|first_rewrite|transport_slots|transport_by_proof|lift_bound|guarded_application|unsigned_chain|natural_chain|__builtin_trap)\b' "$dir/runtime.ii"; then
        exit 1
    fi
    "$dir/program"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$dir/runtime.ii" -o "$dir/erased"
    "$dir/erased"

    for part in transport contracts; do
        if "$CPPL" "-std=$standard" -c "$FIXTURES/negative/foundation_$part.cpp" \
            -o "$dir/$part.o" "--cppl-emit-evidence=$dir/$part.proofs" > "$dir/$part.log" 2>&1; then
            exit 1
        fi
        test ! -e "$dir/$part.o"
        test ! -e "$dir/$part.proofs"
    done
    grep -Fq "'slots' does not prove what proof 'wrong_index' claims" "$dir/transport.log"
    grep -Fq "'lift_bound' does not establish an equality" "$dir/transport.log"
    grep -Eq 'it establishes forall .*#0, #1.*and the goal is forall .*#0, #2' "$dir/transport.log"
    grep -Fq "call-site precondition for 'missing_entry -> next_below' is not proven" "$dir/contracts.log"
    grep -Eq "loop invariant 'bad_back_edge .*is not preserved" "$dir/contracts.log"
    grep -Eq "return path 'wrong_normal_exit .*does not satisfy" "$dir/contracts.log"
    test "$(grep -c 'status UNRESOLVED' "$dir/contracts.log")" -eq 4
    test "$(grep -c 'counterexample: the goal is false' "$dir/contracts.log")" -eq 4
done
