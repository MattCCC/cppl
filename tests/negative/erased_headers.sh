#!/usr/bin/env bash
# SPEC: TU-006, TU-007, TU-008, TU-009, TU-010, CORRECT-007
#
# Every header `--cppl-emit-erased-header` must refuse, and every command it
# must refuse, in every supported standard (RFC 0032 CLI-032).
#
# Each header in fixtures/negative/shared_headers/ carries C++L erasure cannot
# delete faithfully, or C++L the compiler refuses; fixtures/shared_headers/
# half.h is refused where its configuration leaves a contract unread. A header
# C++ cannot read is refused, and so is one whose erased form C reads otherwise
# than it reads the header. So is one that defines a verified function with a
# loop not shown to end: the units that include the erased header compile it,
# and their compiler may take the loop to end. Each is refused with its reason,
# and writes no erased header, not even in part.
# Beside the two refused for what their configuration does not read, the same
# header with the macro that selects the line is erased, and the header
# included_construct.h, refused through the header that includes it, is
# erased on its own. Beside those refused for a loop, ending_loops.h, whose
# loops are shown to end, is verified and erased.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
NEGATIVE="$FIXTURES/negative/shared_headers"

# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/erased-headers-refused.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

standards=(c++17 c++20 c++23 c++26)

# refuse <name> <diagnostic> <cppl arguments...>: the command fails with
# <diagnostic> and writes nothing where its erased header would go.
refuse() {
    local name="$1" diagnostic="$2"
    shift 2
    local base="$run/$name"
    mkdir -p "$base/out"
    if "$CPPL" "$@" > "$base/log.out" 2> "$base/log.err"; then
        fail "accepted what must be refused: $name"
    fi
    if ! grep -Fq -- "$diagnostic" "$base/log.err"; then
        cat "$base/log.err" >&2
        fail "$name was refused, but not with '$diagnostic'"
    fi
    if [ -n "$(ls -A "$base/out")" ]; then
        ls -A "$base/out" >&2
        fail "$name wrote a file though it was refused"
    fi
}

# erase <name> <header> <cppl arguments...>: the header is erased.
erase() {
    local name="$1" header="$2"
    shift 2
    local base="$run/$name"
    mkdir -p "$base"
    if ! "$CPPL" "--cppl-emit-erased-header=$base/erased.h" "$header" "$@" > "$base/log.out" 2> "$base/log.err"; then
        cat "$base/log.err" >&2
        fail "refused what should be erased: $name"
    fi
    [ -s "$base/erased.h" ] || fail "$name wrote no erased header"
    if grep -n -w -e verified -e expects -e ensures "$base/erased.h" | grep -v -e '^[0-9]*: \{0,1\}[/*]'; then
        fail "the erased form of $name keeps a C++L word outside its comments"
    fi
}

# headers <standard>: each refused header, and its accepted neighbour.
headers() {
    local standard="$1"
    local s="$standard"
    refused_header() {
        local name="$1" header="$2" diagnostic="$3"
        shift 3
        refuse "$name.$s" "$diagnostic" "--cppl-emit-erased-header=$run/$name.$s/out/erased.h" \
            "$header" "-std=$s" "$@"
    }
    refused_header macro_clause "$NEGATIVE/macro_clause.h" \
        "this C++L construct is spelled by a macro's expansion"
    printf '%s\n' 'verified int f(int n) expects (n > 0) POST (result > 0);' > "$run/inner.$s.h"
    refused_header inner_clause "$run/inner.$s.h" "macro's expansion at 'ensures'" -DPOST=ensures
    printf '%s\n' '%:define HIDDEN ens\' 'ures (result > 0)' 'int f(int n);' > "$run/hidden.$s.h"
    refused_header spliced_definition "$run/hidden.$s.h" "the macro 'HIDDEN' expands to 'ensures'"
    printf '%s\n' '#line NEXT' 'int f(int n);' > "$run/line.$s.h"
    refused_header macro_line "$run/line.$s.h" "a shared header cannot be erased past a line directive" -DNEXT=10
    refused_header unread_branch "$NEGATIVE/unread_branch.h" \
        "line 5 writes 'verified', and no language mode reads it in this configuration"
    erase "unread_branch_selected.$s" "$NEGATIVE/unread_branch.h" "-std=$s" -DHALF_STRICT
    refused_header defined_clause "$NEGATIVE/defined_clause.h" "the macro 'HALF_CONTRACT' expands to 'expects'"
    refused_header refinement "$NEGATIVE/refinement.h" \
        "the refinement type 'Small' cannot be erased from a shared header"
    refused_header unchecked_clauses "$NEGATIVE/unchecked_clauses.h" \
        "the contract of 'half', which is not 'verified', cannot be erased from a shared header"
    # An inline function, a template, and a definition apart from its contract.
    local endless="error [unsupported-semantics]: every unit that includes the erased header compiles 'halted' itself, and its compiler lets it return there where this loop does not end (SPEC.md CORRECT-007)"
    refused_header unmeasured_inline "$NEGATIVE/unmeasured_inline.h" "unmeasured_inline.h:8:5: $endless"
    refused_header unmeasured_template "$NEGATIVE/unmeasured_template.h" "unmeasured_template.h:9:5: $endless"
    refused_header unmeasured_definition "$NEGATIVE/unmeasured_definition.h" "unmeasured_definition.h:7:5: $endless"
    erase "ending_loops.$s" "$FIXTURES/shared_headers/ending_loops.h" "-std=$s"
    cat > "$run/ending_loops.$s/unit.cpp" <<'CPP'
#include "ending_loops.h"
verified unsigned drained_apart(unsigned)
    ensures (result == 0u)
{
    return 0u;
}
unsigned drained_all(unsigned n) {
    return drained(n) + drained_as(n) + drained_apart(n);
}
CPP
    "$CPPL" "-std=$s" -w "-I$FIXTURES/shared_headers" -c "$run/ending_loops.$s/unit.cpp" \
        -o "$run/ending_loops.$s/unit.o" || fail "ending_loops.h ($s) states what is not proven of it"
    refused_header leftover_word "$NEGATIVE/leftover_word.h" "is not accepted by Clang as C++"
    refused_header enclosing_unread "$NEGATIVE/enclosing_unread.h" \
        "this C++L construct encloses line 7, which C++ does not read"
    erase "enclosing_unread_selected.$s" "$NEGATIVE/enclosing_unread.h" "-std=$s" -DHALF_NARROW
    refused_header split_construct "$NEGATIVE/split_construct.h" \
        "the verified function 'half' is written partly in another file"
    refused_header line_directive "$NEGATIVE/line_directive.h" \
        "a shared header cannot be erased past a line directive"
    refused_header malformed "$NEGATIVE/malformed.h" "error [cppl-syntax]: 'expects' requires an expression"
    refused_header includes_construct "$NEGATIVE/includes_construct.h" "is not accepted by Clang as C++"
    grep -Fq "included_construct.h" "$run/includes_construct.$s/log.err" ||
        fail "includes_construct.h ($s) is refused, but the header carrying C++L is not named"
    erase "included_construct.$s" "$NEGATIVE/included_construct.h" "-std=$s"
    refused_header c_only "$NEGATIVE/c_only.h" "cannot be erased: Clang cannot preprocess it as C++"
    refused_header mode_dependent "$NEGATIVE/mode_dependent.h" \
        "the erased header does not read as the header does with its C++L erased"
    grep -Fq "here C reads ';' in the erased header, and 'ensures' in the header erased as a unit is" \
        "$run/mode_dependent.$s/log.err" || {
        cat "$run/mode_dependent.$s/log.err" >&2
        fail "mode_dependent.h ($s) is refused, but not for what C reads on its last line"
    }
    refused_header half_unselected "$FIXTURES/shared_headers/half.h" \
        "line 33 writes 'verified', and no language mode reads it in this configuration"
    refused_header half_selected_once "$FIXTURES/shared_headers/half.h" \
        "line 33 writes 'verified', and no language mode reads it in this configuration" -DHALF_EXTRAS=1
    refused_header half_unlimited "$FIXTURES/shared_headers/half.h" \
        "line 42 writes 'ensures', and no language mode reads it in this configuration" -DHALF_EXTRAS=2 \
        -DHALF_LIMIT=0
}

# commands <standard>: the commands that erase nothing.
commands() {
    local s="$1"
    local header="$FIXTURES/shared_headers/ordinary.h"
    local out="$run/commands.$s"
    refuse "two_inputs.$s" "erases the one header a command names, and this command names 2 inputs" \
        "--cppl-emit-erased-header=$run/two_inputs.$s/out/erased.h" "$header" \
        "$FIXTURES/shared_headers/half_types.h" "-std=$s"
    refuse "source_input.$s" "this command names 1 input that is not a header" \
        "--cppl-emit-erased-header=$run/source_input.$s/out/erased.h" "$FIXTURES/shared_headers/half.cpp" "-std=$s"
    refuse "no_input.$s" "this command names 0 inputs" \
        "--cppl-emit-erased-header=$run/no_input.$s/out/erased.h" "-std=$s"
    refuse "language.$s" "'-x' is not supported with '--cppl-emit-erased-header'" \
        "--cppl-emit-erased-header=$run/language.$s/out/erased.h" -x c-header "$header" "-std=$s"
    refuse "output.$s" "'-o' is not supported with '--cppl-emit-erased-header'" \
        "--cppl-emit-erased-header=$run/output.$s/out/erased.h" "$header" -o "$run/output.$s/out/other.h" "-std=$s"
    refuse "check.$s" "'cppl check' writes nothing" \
        check "--cppl-emit-erased-header=$run/check.$s/out/erased.h" "$header" "-std=$s"
    refuse "interface.$s" "'--cppl-emit-interface' has nothing to do" \
        "--cppl-emit-erased-header=$run/interface.$s/out/erased.h" "$header" "-std=$s" \
        "--cppl-emit-interface=$run/interface.$s/out/half.cppli"
    refuse "memory.$s" "'--cppl-proof-cache-memory' has nothing to do" \
        "--cppl-emit-erased-header=$run/memory.$s/out/erased.h" "$header" "-std=$s" --cppl-proof-cache-memory=128
    refuse "unnamed.$s" "'--cppl-emit-erased-header=' names no file" \
        "--cppl-emit-erased-header=" "$header" "-std=$s"
    refuse "twice.$s" "'--cppl-emit-erased-header' is given more than once" \
        "--cppl-emit-erased-header=$run/twice.$s/out/erased.h" \
        "--cppl-emit-erased-header=$run/twice.$s/out/again.h" "$header" "-std=$s"
    # The header itself, however its path is spelled, is never written over.
    mkdir -p "$out"
    cp "$FIXTURES/shared_headers/half.h" "$FIXTURES/shared_headers/half_types.h" "$out/"
    cp "$out/half.h" "$out/half.h.before"
    refuse "itself.$s" "is the header itself" \
        "--cppl-emit-erased-header=$out/../commands.$s/half.h" "$out/half.h" "-std=$s" -DHALF_EXTRAS=2
    cmp "$out/half.h.before" "$out/half.h" || fail "the header itself ($s) was written over"
}

cases_begin "$run/cases"
checked=0
for standard in "${standards[@]}"; do
    case_run headers "$standard"
    case_run commands "$standard"
    checked=$((checked + 2))
done
cases_end

echo "refused erased headers: $checked cases in ${#standards[@]} standards"
