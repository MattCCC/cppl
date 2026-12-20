#!/usr/bin/env bash
set -euo pipefail
[[ $# == 5 ]] || exit 2
root=$1 compiler=$2 emitter=$3 checker=$4 work=$5
mkdir -p "$work"
mkdir "$work/records"
export CPPL_REPLAY_CAPTURE_DIR="$work/records"
# These invocations do not ask for --cppl-emit-evidence. Observation must
# still see their final candidate judgments, including a refused law.
"$compiler" -std=c++20 -fsyntax-only "$root/tests/fixtures/identity_law.cpp"
cat > "$work/refused.cpp" <<'SOURCE'
law impossible(unsigned x) proves (x == x + 1u);
SOURCE
if "$compiler" -std=c++20 -fsyntax-only "$work/refused.cpp"; then
    echo 'negative law unexpectedly accepted' >&2; exit 1
fi
"$compiler" -std=c++20 -fsyntax-only "$root/tests/fixtures/trust_closure.cpp"
# Direct written proofs are checked during generation, before verify. A
# refused proof is absent from program.proofs, so rechecking that final list
# cannot observe the judgment that actually rejected it.
cat > "$work/direct.cpp" <<'SOURCE'
proof direct_true()
    proves (Eq<unsigned>(1u, 1u))
{
    refl;
}
proof direct_false()
    proves (Eq<unsigned>(1u, 2u))
{
    refl;
}
SOURCE
status=0
"$compiler" -std=c++20 -fsyntax-only "$work/direct.cpp" || status=$?
[[ $status == 1 ]]
for name in direct_true direct_false; do
    found=0
    for evidence in "$work"/records/*/*.evidence; do
        if grep -Fq "proof:$name" "$evidence"; then
            found=$((found+1))
            if [[ $name == direct_true ]]; then verdict=PROVEN; else verdict=REJECTED; fi
            grep -qx "$verdict 0" "${evidence%.evidence}.expected"
            # A direct judgment must have its own context and completion,
            # independent of whether verify is subsequently called.
            grep -Fxq '0 0 0 0 1 0 1' "${evidence%/*}/complete"
        fi
    done
    [[ $found == 1 ]] || { echo "missing or duplicate original direct judgment: $name" >&2; exit 1; }
done

"$compiler" -std=c++20 -fsyntax-only "$root/tests/fixtures/induction.cpp"
"$compiler" -std=c++20 -fsyntax-only "$root/tests/fixtures/verified_calls.cpp"
"$compiler" -std=c++20 -fsyntax-only "$root/tests/fixtures/foundation_judgments.cpp"
# Force more than one batch of composition checks on a single context.
# Every return path and exported theorem must still reach the replay ledger.
mkdir "$work/many"
for ((i = 0; i < 40; ++i)); do
    printf 'verified unsigned next%d(unsigned x) ensures (result == x + %du) { return x + %du; }\n' "$i" "$i" "$i"
done > "$work/many.cpp"
CPPL_REPLAY_CAPTURE_DIR="$work/many" "$compiler" -std=c++20 -fsyntax-only "$work/many.cpp"
for record in "$work"/many/verify-*; do
    read -r _ _ _ _ _ auxiliary batches < "$record/complete"
    [[ $auxiliary == 80 && $batches -lt $auxiliary ]]
    [[ $(grep -c '^C ' "$record/inputs") == 1 ]]
    [[ $(grep -c '^AUXILIARY ' "$record/observations") == 80 ]]
    mv "$record" "$work/records/"
done
# A bitwise operation expands to an explicit term for every bit. Its
# composition checks exercise the large private transport and must agree
# with the extracted checker just like the smaller evidence batches.
mkdir "$work/large"
cat > "$work/large.cpp" <<'SOURCE'
verified unsigned long long common(unsigned long long x, unsigned long long y)
    ensures (result <= x && result <= y) { return x & y; }
SOURCE
CPPL_REPLAY_CAPTURE_DIR="$work/large" "$compiler" -std=c++20 -fsyntax-only "$work/large.cpp"
for record in "$work"/large/verify-*; do
    [[ $(grep -c '^AUXILIARY ' "$record/observations") == 2 ]]
    grep -Fq '(ReplayDocument ' "$record"/*.wire
    mv "$record" "$work/records/"
done
laws="$root/tests/fixtures/law_exchange"
"$compiler" -std=c++23 -c "$laws/relative.cpp" -o "$work/relative.o" "--cppl-emit-interface=$work/laws.cppli"
"$compiler" -std=c++23 -c "$laws/relative_trusting.cpp" -o "$work/user.o" "--cppl-import-interface=$work/laws.cppli"
grep -q '^RELATIVE ' "$work"/records/*/*.expected
for origin in "recorded law admission" "automatic induction" "contract-only reasoning" "callee contract linkage" "scoped premise"; do
    grep -Fq "$origin" "$work"/records/*/*.evidence || { echo "missing auxiliary judgment: $origin" >&2; exit 1; }
done
unset CPPL_REPLAY_CAPTURE_DIR
"$root/tools/formal/check-capture.sh" "$work/records" "$emitter" "$checker" > "$work/result"
"$root/tools/formal/check-capture.sh" "$work/records" "$emitter" "$checker" 3 > "$work/parallel-result"
cmp "$work/result" "$work/parallel-result"
grep -Eq '^M5 COMPLETE calls=([4-9]|[1-9][0-9]+) ' "$work/result"
grep -Eq 'checked=[1-9][0-9]* trusted=[1-9][0-9]* ' "$work/result"
grep -Eq 'written_checks=([2-9]|[1-9][0-9]+) auxiliary_checks=[1-9][0-9]*$' "$work/result"
# Refused candidates must not be silently omitted, nor accepted as assumptions.
grep -q '^REJECTED ' "$work"/records/*/*.expected
# A missing completion record is a hard failure, even for an expected failed compile.
mkdir "$work/records/incomplete"
if "$root/tools/formal/check-capture.sh" "$work/records" "$emitter" "$checker"; then exit 1; fi
cat "$work/result"
