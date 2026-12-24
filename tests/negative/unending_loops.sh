#!/usr/bin/env bash
# SPEC: CORRECT-005, CORRECT-007, TERMINATION-007
#
# Every way by which Clang would take a loop to end that no contract shows to
# end (SPEC.md CORRECT-007). A program built so returns where the loop does not
# end, and there the contract it is partial for is false, so the command is
# refused, naming what assumes it, the loop, and the rule:
#
#   - an option that asks for the assumption, however it reaches the compiler
#     proper, and a driver that does not say whether one does. The same unit
#     without it, and a unit whose loops are shown to end with it, are accepted
#     (tests/e2e/unending_loops.sh);
#   - a module interface with a function that the units importing the module
#     compile themselves: inline, constexpr, a template, or one that only calls
#     such a function. Each is accepted where its loops are shown to end, and a
#     function that its own unit alone compiles is accepted either way.
#
# A header that is written without its C++L is refused for the same reason
# (tests/negative/erased_headers.sh). Beside the loops stand a recursion that
# states no measure and an instantiation that another unit makes: each is
# refused by a rule of its own, and could be accepted only with the same care.
set -euo pipefail

CPPL="$1"
ACCEPTED="$2/unending_loops"
REFUSED="$2/negative/unending_loops"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/unending-loops-refused.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# refuse <name> <diagnostic> <output> <cppl arguments...>: the command fails
# with <diagnostic> and writes no <output>.
refuse() {
    local name="$1" diagnostic="$2" output="$3"
    shift 3
    if "$CPPL" -w "$@" > "$name.out" 2> "$name.err"; then
        fail "accepted what must be refused: $name"
    fi
    grep -Fq -- "$diagnostic" "$name.err" || {
        cat "$name.err" >&2
        fail "$name was refused, but not with '$diagnostic'"
    }
    [ ! -e "$output" ] || fail "$name was refused and wrote $output"
}

assumed='Clang lets the program return where a loop does not end (SPEC.md CORRECT-007), and the contract of'
partial='is proven for partial correctness only'
unmeasured="states no 'decreases', so it is not shown to terminate (SPEC.md CORRECT-002)"

# option <name> <what the message names> <cppl arguments...>: the unit is
# refused under these options, and named with its first loop.
option() {
    local name="$1" named="$2"
    shift 2
    refuse "$name" "steps.hpp:11:5: error [unsupported-semantics]: with '$named' $assumed 'stepped_inline' $partial: the loop at $ACCEPTED/steps.hpp:11:5 $unmeasured" \
        "$name.o" -std=c++20 -O2 "$@" -c "$ACCEPTED/own.cpp" -o "$name.o"
}

# interface <kind> <function> <reason>: the module interface is refused, and
# not written; its own unit is compiled.
interface() {
    local kind="$1" function="$2" reason="$3"
    refuse "$kind" "error [unsupported-semantics]: a unit that imports the module compiles '$function' itself, and Clang lets it return there where a loop does not end (SPEC.md CORRECT-007), and the contract of '$function' $partial: $reason" \
        "$kind.pcm" -std=c++20 -c "$REFUSED/$kind.cpp" -Xclang -emit-module-interface -o "$kind.pcm"
    grep -Fq 'note: a function that is neither inline nor a template is compiled here alone, without that assumption' \
        "$kind.err" || fail "the refusal of $kind does not say what else may be done"
    "$CPPL" -std=c++20 -w -c "$REFUSED/$kind.cpp" -o "$kind.o" ||
        fail "the unit of $kind was refused where it writes no interface"
}

# written <name> <unit> <cppl arguments...>: the module interface is written.
written() {
    local name="$1" unit="$2"
    shift 2
    "$CPPL" -std=c++20 -w "$@" -c "$ACCEPTED/$unit.cpp" -Xclang -emit-module-interface -o "$name.pcm" 2> "$name.err" || {
        cat "$name.err" >&2
        fail "refused a module interface that takes no loop to end: $name"
    }
    [ -s "$name.pcm" ] || fail "$name wrote no module interface"
}

# A contract that is not proven is refused for that alone.
refused_already() {
    refuse refused_interface "refused_interface.cpp:16:12: error [kernel-rejection]: return path 'reach path 1' does not satisfy its contract" \
        refused_interface.pcm -std=c++20 -c "$REFUSED/refused_interface.cpp" -Xclang -emit-module-interface \
        -o refused_interface.pcm
    ! grep -q 'CORRECT-007' refused_interface.err || {
        cat refused_interface.err >&2
        fail "a contract that is not proven was refused for a loop as well"
    }
}

# Where the caller of a function of another unit is all that is partial, it is
# what the refusal names.
caller() {
    printf 'verified unsigned reach(unsigned n)\n    ensures (result == 1u)\n{\n    while (n != 0u) {\n        n = n - 2u;\n    }\n    return 1u;\n}\n' > provider.cpp
    printf 'verified unsigned reach(unsigned n)\n    ensures (result == 1u);\n\nverified unsigned calls_reach(unsigned n)\n    ensures (result == 1u)\n{\n    return reach(n);\n}\n' > client.cpp
    "$CPPL" -std=c++20 -w -c provider.cpp -o provider.o --cppl-emit-interface=provider.cppli
    refuse caller "client.cpp:4:19: error [unsupported-semantics]: with '-ffinite-loops' $assumed 'calls_reach' $partial: it calls 'reach', whose termination is not established" \
        client.o -std=c++20 -ffinite-loops -c client.cpp -o client.o --cppl-import-interface=provider.cppli
}

# The options the compiler proper gets, whoever hands them on.
cd "$run"
printf -- '-ffinite-loops\n' > finite.cfg
cases_begin "$run/cases"
case_run option finite -ffinite-loops -ffinite-loops
case_run option last_wins -ffinite-loops -fno-finite-loops -ffinite-loops
case_run option handed_on -ffinite-loops -Xclang -ffinite-loops
case_run option handed_on_beside -ffinite-loops -fno-finite-loops -Xclang -ffinite-loops
case_run option handed_on_joined -ffinite-loops -Xclang=-ffinite-loops
case_run option for_the_host -ffinite-loops -Xarch_host -ffinite-loops
case_run option configured -ffinite-loops "--config=$run/finite.cfg"
# An attribute that LLVM is told to give a function, among them that it returns.
case_run option forced '-mllvm -force-attribute=stepped:willreturn' -mllvm -force-attribute=stepped:willreturn
case_run option forced_apart '-mllvm --force-attribute' -mllvm --force-attribute -mllvm stepped:willreturn
case_run option forced_from_a_file '-mllvm -forceattrs-csv-path=forced.csv' -mllvm -forceattrs-csv-path=forced.csv
case_run caller
case_run interface inline_interface reach "the loop at $REFUSED/inline_interface.cpp:11:5 $unmeasured"
case_run interface constexpr_interface reach "the loop at $REFUSED/constexpr_interface.cpp:10:5 $unmeasured"
case_run interface template_interface reach "the loop at $REFUSED/template_interface.cpp:12:5 $unmeasured"
case_run interface caller_interface calls_relays "it calls 'relays', whose termination is not established"
case_run refused_already
case_run written plain plain_interface
case_run written measured measured_interface
case_run written measured_and_assumed measured_interface -ffinite-loops
cases_end

# A driver that does not say what it runs leaves the question open. The unit
# includes nothing, so it is compiled for a target whose driver is asked for
# nothing else.
printf '#!/usr/bin/env bash\nfor given in "$@"; do [ "$given" != "-###" ] || exit 1; done\nexec "%s" "$@"\n' \
    "$CLANG" > silent-clang++
chmod +x silent-clang++
silent=("--cppl-clang=$run/silent-clang++" --target=x86_64-unknown-linux-gnu -std=c++20 -w)
refuse unanswered "the Clang driver '$run/silent-clang++' could not be asked whether it takes the loops of the program to end (SPEC.md CORRECT-007), and the contract of 'reach' $partial" \
    unanswered.o "${silent[@]}" -c provider.cpp -o unanswered.o

# The option this compiler adds is not the value of an option that misses its own.
mkdir dangling
cp provider.cpp dangling/
(cd dangling && refuse without_value "argument to '-o' is missing" -fno-finite-loops -std=c++20 -c provider.cpp -o)
[ -z "$(find dangling -name '-*')" ] || fail "a command without the value of '-o' wrote a file named by an option"

# Refused by rules of their own.
refuse recursion "recursion.cpp:27:12: error [proof-failure]: the termination of verified function 'stepped_recursion' is not established: it calls itself and states no measure" \
    recursion -std=c++20 "$REFUSED/recursion.cpp" -o recursion
refuse extern_template "error [unsupported-semantics]: the contract of 'stepped' cannot be stated for this specialization" \
    extern_template -std=c++20 "$REFUSED/extern_template.cpp" -o extern_template

echo "nothing that takes a loop to end is accepted where a contract is partial because of it"
