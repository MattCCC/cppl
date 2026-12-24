#!/usr/bin/env bash
# What a fixture is accepted or refused with. Sourced, never run, by a script
# that sets `CPPL`, `FIXTURES`, `RECHECK` and its own directory `run`.

# The standards a fixture is compiled in. A script names fewer where a fixture
# uses what the earlier ones do not have.
standards=(c++17 c++20 c++23 c++26)

# accept <fixture>: the fixture verifies in every standard, the kernel accepts
# its evidence again with nothing trusted, and its program returns 0.
accept() {
    local fixture="$1" standard output
    for standard in "${standards[@]}"; do
        output="$run/$fixture-$standard"
        if ! "$CPPL" "-std=$standard" "$FIXTURES/$fixture.cpp" "--cppl-emit-evidence=$output.ev" -o "$output" \
            > "$output.log" 2>&1; then
            echo "$fixture was refused in $standard" >&2
            cat "$output.log" >&2
            exit 1
        fi
        "$RECHECK" "$output.ev" > "$output.recheck"
        grep -Eq ' 0 trusted, 0 rejected of [1-9][0-9]* obligations' "$output.recheck"
        "$output"
    done
}

# refuse <fixture> <place> <reason>...: the fixture is refused in the first and
# the last standard with an error for the reason at each place and nowhere else,
# and produces no program. A place is a line and a column, or a line alone where
# the column is one of the text written for Clang.
refuse() {
    local fixture="$1" file standard status log stated at
    file=$(basename "$fixture").cpp
    shift
    for standard in "${standards[0]}" "${standards[${#standards[@]} - 1]}"; do
        status=0
        stated=0
        log="$run/$(basename "$fixture")-$standard.log"
        "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/negative/$fixture.cpp" -o "$run/refused" \
            > "$log" 2>&1 || status=$?
        if [ "$status" -ne 1 ] || [ -e "$run/refused" ]; then
            echo "$fixture was not refused in $standard: status $status" >&2
            cat "$log" >&2
            exit 1
        fi
        for ((at = 1; at < $#; at += 2)); do
            if ! grep -E "$file:${!at}(:[0-9]+)?: error \[" "$log" | grep -qF -- "${*:at+1:1}"; then
                echo "$fixture was not refused at ${!at} in $standard: ${*:at+1:1}" >&2
                cat "$log" >&2
                exit 1
            fi
            stated=$((stated + 1))
        done
        if [ "$(grep -c ': error \[' "$log")" -ne "$stated" ]; then
            echo "$fixture reported other errors than the $stated stated in $standard" >&2
            cat "$log" >&2
            exit 1
        fi
    done
}
