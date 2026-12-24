#!/usr/bin/env bash
# Operations of std::optional, std::variant and std::expected, verified and run
# (SPEC.md Annex J.3-J.5, STDMODEL-003, STDMODEL-004, STDMODEL-005).
#
# Every function in fixtures/sum_type_operations.cpp and
# fixtures/expected_operations.cpp reads a payload only in its state, or
# establishes a state by a construction or a write, one step inside the
# boundary its refused counterpart in fixtures/negative/sum_*.cpp crosses
# (negative/sum_type_operations.sh). Each claim that reads or establishes a
# payload rests on the model of its type and says so. The program then runs and
# checks the values its contracts state; the erased program, compiled by Clang
# alone, runs the same: every operation reaches it exactly as written, and
# nothing checks a state at run time.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/sum-type-operations.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

erased() {
    local fixture="$1" standard="$2"
    shift 2
    # The text of the unit alone: a header of the library may use any word.
    awk -v unit="/$fixture" '/^# [0-9]+ "/ { split($0, part, "\""); own = substr(part[2], length(part[2]) - length(unit) + 1) == unit; next } own' \
        "$run/runtime.cpp" > "$run/own.cpp"
    for written in "$@"; do
        if ! grep -Fq -e "$written" "$run/own.cpp"; then
            echo "the runtime program of $fixture lost: $written" >&2
            exit 1
        fi
    done
    if grep -Eq '\b(verified|ensures|expects|invariant|cases|some|none|abort|__builtin_trap)\b' "$run/own.cpp"; then
        echo "formal syntax or a runtime check survived the erasure of $fixture" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/sum_type_operations.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: STDMODEL-003, STDMODEL-004
    expect '^Function contracts proven: +19$'
    expect '^Call preconditions proven: +[1-9][0-9]*$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    # A claim reading or establishing a payload rests on its type's model; one
    # that only observes a state does not.
    expect 'contract of rewritten .*$'
    expect 'rests on the std::optional model, in its own contract or body'
    expect 'rests on the std::variant model, in its own contract or body'
    if ! awk '/^Library-model-dependent claims:/ { listed = 1; next } /^[A-Z]/ { listed = 0 } listed' "$run/report" |
        grep -q 'contract of rewritten'; then
        echo 'rewritten is not reported as resting on the std::optional model' >&2
        cat "$run/report" >&2
        exit 1
    fi
    "$run/program"

    # SPEC: ERASE-003
    erased sum_type_operations.cpp "$standard" 'return *o;' 'o = b;' 'return o.value();' 'o.reset();' \
        'o.emplace(a);' 'p = std::nullopt;' 'v.emplace<unsigned>(3u);' 'v.emplace<1>(a);' \
        'v.emplace<last_slot - 1>(a);' 'return std::get<1>(v);' 'std::get<1>(v) = a;' \
        'v.emplace<const int>(a);' 'std::in_place_type<Qualified>' 'std::holds_alternative<Qualified>(v)' \
        'std::holds_alternative<int>(v)' 'return std::get<int>(v);'
done

for standard in c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/expected_operations.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: STDMODEL-005
    expect '^Function contracts proven: +4$'
    expect '^Unresolved obligations: +0$'
    expect 'rests on the std::expected model, in its own contract or body'
    "$run/program"
    erased expected_operations.cpp "$standard" 'std::expected<unsigned, int> x = std::unexpected(e);' 'return x.error();' \
        'return *x + x.value();' 'x = std::unexpected(e);'
done
# SPEC: STDMODEL-003, SPECEXPR-002
# A postcondition reading a payload whose state the precondition shows is
# proven (its twin without the precondition is refused).
"$CPPL" -std=c++17 -c "$FIXTURES/sum_payload_in_clause.cpp" -o "$run/clause.o" --cppl-trust-report > "$run/report"
expect '^Function contracts proven: +1$'
expect '^Unresolved obligations: +0$'
# SPEC: STDMODEL-003, SPECEXPR-002
# A struct payload, and payloads read in contracts under the state that holds
# them, over a struct of a count and its level.
"$CPPL" -std=c++17 "$FIXTURES/optional_struct_payloads.cpp" -o "$run/program" \
    --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
expect '^Function contracts proven: +10$'
expect '^Unresolved obligations: +0$'
expect '^Trusted solvers: +0$'
expect '^Trusted external axioms: +0$'
expect '^Assumption-free claims: +0$'
for claim in at_level matched added subtracted compared held_count held_level zero_count widened narrowed; do
    if ! awk '/^Library-model-dependent claims:/ { listed = 1; next } /^[A-Z]/ { listed = 0 } listed' "$run/report" |
        grep -q "contract of $claim "; then
        echo "$claim is not reported as resting on the std::optional model" >&2
        cat "$run/report" >&2
        exit 1
    fi
done
"$run/program"
erased optional_struct_payloads.cpp c++17 'return value;' 'return Reading{0, target};' \
    'return Reading{value.count / 10, target};' 'if (!levelledA || !levelledB) {' 'out.a = *levelledA;' \
    'return added(a, Reading{-b.count, b.level});' 'const Reading d = *o;' 'return (*o).level;' 'return 0;' \
    'o = a;' 'p.emplace(b);'
echo 'std::optional, std::variant and std::expected operations verified, with the runtime program unchanged'
