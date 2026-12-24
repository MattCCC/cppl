#!/usr/bin/env bash
# SPEC: UNSAFE-005
#
# Some options have Clang call a function where no call stands: at the entry and
# the exit of every function, or wherever one branches or compares. The program
# may define that function, and no proof sees what it changes. A unit with C++L
# is refused under each of them, however the option is handed on, and is verified
# under those that only count or check.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative/inserted_calls"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/inserted-calls.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

# The proof is of the program as its text says it runs.
"$CPPL" -std=c++20 --cppl-trust-report -c "$FIXTURES/program.cpp" -o plain.o > plain.out
grep -Eq 'Function contracts proven: *2$' plain.out || fail "the program was not proven without an option"
"$CLANG" -std=c++20 -c "$FIXTURES/hooks.cpp" -o hooks.o
"$CLANG" plain.o hooks.o -o plain
./plain || fail "the program does not return what was proven"

# With a hook it returns another value: what was proven does not hold there.
sed -e 's/^verified //' -e '/^ *ensures /d' "$FIXTURES/program.cpp" > ordinary.cpp
for option in -finstrument-functions -fsanitize-coverage=trace-pc; do
    "$CPPL" -std=c++20 "$option" -c ordinary.cpp -o "ordinary$option.o"
    "$CLANG" "ordinary$option.o" hooks.o -o "ordinary$option"
    if "./ordinary$option"; then
        fail "the hook that $option calls changes nothing here, so the program shows nothing"
    fi
done

# refuse <option as the compile job has it> <argument>...: a unit with C++L is
# refused for the option and leaves no object.
refuse() {
    local named="$1" status=0
    shift
    "$CPPL" -std=c++20 "$@" -c "$FIXTURES/program.cpp" -o refused.o > refused.log 2>&1 || status=$?
    if [ "$status" -ne 1 ] || [ -e refused.o ] || [ "$(grep -c 'error \[' refused.log)" -ne 1 ] ||
        ! grep -qF -- "is not verified: with '$named' its functions call one that the program may define where no \
call stands, and nothing shows what that one changes; verify the unit without the option (SPEC.md UNSAFE-005)" \
            refused.log; then
        cat refused.log >&2
        fail "not refused for '$named' under $*: status $status"
    fi
}

for option in -finstrument-functions -finstrument-functions-after-inlining -finstrument-function-entry-bare \
    -fxray-instrument; do
    refuse "$option" "$option"
done
refuse -fsanitize-coverage-trace-pc -fsanitize-coverage=trace-pc
refuse -fsanitize-coverage-trace-pc-guard -fsanitize-coverage=trace-pc-guard
refuse -fsanitize-coverage-trace-cmp -fsanitize-coverage=trace-cmp
refuse -fsanitize-coverage-type=3 -fsanitize-coverage=edge
refuse -fsanitize-coverage-indirect-calls -fsanitize=fuzzer-no-link
# Apple's systems have no such profiler, and Clang takes the option out there.
if [ "$(uname -s)" = Linux ]; then
    refuse -pg -pg
fi

# However it reaches the compile.
printf -- '-finstrument-functions\n' > instrumented.cfg
refuse -finstrument-functions -Xclang -finstrument-functions
refuse -finstrument-functions -Xclang=-finstrument-functions
refuse -finstrument-functions -Xarch_host -finstrument-functions
refuse -finstrument-functions "--config=$run/instrumented.cfg"

# What counts, or checks what a verified function never does wrong, calls none.
for option in -fsanitize-coverage=inline-8bit-counters -fprofile-instr-generate -fsanitize=undefined \
    -fsanitize=address; do
    "$CPPL" -std=c++20 "$option" --cppl-trust-report -c "$FIXTURES/program.cpp" -o "accepted$option.o" > accepted.out
    grep -Eq 'Function contracts proven: *2$' accepted.out || fail "the program was not proven under $option"
done
