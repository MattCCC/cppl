#!/usr/bin/env bash
# SPEC: TU-005, TU-006, TU-007, TU-008, TU-009, TU-010
#
# A header shared between C++L and native consumers (RFC 0032 CLI-032).
#
# `fixtures/shared_headers/half.h` holds C-linkage declarations, macros, nested
# conditionals, includes and an Objective-C section, with C++L constructs among
# them; `half.erased.h` is its erased header, byte for byte. In every supported
# standard:
#
#   - `--cppl-emit-erased-header` writes exactly `half.erased.h`, twice the
#     same and the same under another HALF_LIMIT, and a header with no C++L
#     (`ordinary.h`, `half_types.h`) unchanged;
#   - the erased header only deletes: it has the original's lines, each the
#     same or with characters replaced by spaces, and every directive line as
#     written; and no C++L word is left in it;
#   - plain Clang refuses `half.h` in C, Objective-C, C++ and Objective-C++,
#     and accepts the erased header in all four, warning about nothing, with
#     HALF_EXTRAS unset, 1 and 2;
#   - `not_objective.h`, which Objective-C and Objective-C++ cannot read, is
#     erased for C and C++, with a warning naming each mode that does not
#     read it;
#   - a C caller and a C++ caller compiled by plain Clang against the erased
#     header link with the object C++L wrote for half.cpp, so the linkage is the
#     one the header gives, and print what half.cpp computes; the same callers
#     read as Objective-C and Objective-C++ are accepted;
#   - a C++L caller relies on half's contract through half.h and half.cpp's
#     verification interface, and through nothing else: without the interface,
#     through the erased header, through the erased header and the interface,
#     and with an interface produced in another standard or under another
#     HALF_LIMIT, it is refused; under the HALF_LIMIT both were built with, it
#     is accepted.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/shared_headers"
WORK="$3"
CLANG="$4"

# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/erased-headers.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

standards=(c++17 c++20 c++23 c++26)

# The C standard each C++ standard is paired with for the native C compiles.
c_standard() {
    case "$1" in
        c++17) echo c11 ;;
        c++20) echo c17 ;;
        *) echo c23 ;;
    esac
}

# The standard whose interface a compile in $1 must refuse (SPEC.md TUBOUND-005).
other_standard() {
    case "$1" in
        c++17) echo c++20 ;;
        c++20) echo c++23 ;;
        *) echo c++17 ;;
    esac
}

# emit <output> <header> [arguments...]: writes the erased form of <header>.
emit() {
    local output="$1" header="$2"
    shift 2
    if ! "$CPPL" "--cppl-emit-erased-header=$output" "$header" "$@" > "$output.out" 2> "$output.err"; then
        cat "$output.err" >&2
        fail "the erased form of $header ($*) was refused"
    fi
    [ -f "$output" ] || fail "the erased form of $header ($*) was not written"
}

# deletion_only <original> <erased>: every line of <erased> is the line of
# <original> it stands for, with characters replaced by spaces at most, and
# every directive line is kept as written (SPEC.md TU-006).
deletion_only() {
    awk '
        NR == FNR { written[FNR] = $0; lines = FNR; next }
        {
            erased_lines = FNR
            original = written[FNR]
            if (length(original) != length($0)) { print "line " FNR " changes length"; bad = 1; next }
            if (original ~ /^[ \t]*#/ && original != $0) { print "directive line " FNR " changes"; bad = 1; next }
            for (i = 1; i <= length($0); i++) {
                c = substr($0, i, 1)
                if (c != substr(original, i, 1) && c != " ") { print "line " FNR " gains \"" c "\""; bad = 1; next }
            }
        }
        END {
            if (lines != erased_lines) { print "the line count changes"; bad = 1 }
            exit bad
        }' "$1" "$2"
}

# emitted <standard>: the erased header written in <standard> is half.erased.h,
# the same twice, and a header with no C++L is written as it is.
emitted() {
    local standard="$1"
    local base="$run/emitted.$standard"
    mkdir -p "$base"
    emit "$base/half.h" "$FIXTURES/half.h" "-std=$standard" -DHALF_EXTRAS=2
    cp "$FIXTURES/half.h" "$base/shared.H"
    emit "$base/uppercase.h" "$base/shared.H" "-std=$standard" -DHALF_EXTRAS=2 -I"$FIXTURES"
    cmp "$base/half.h" "$base/uppercase.h" || fail "header suffix changed erasure ($standard)"
    cmp "$FIXTURES/half.erased.h" "$base/half.h" ||
        fail "the erased form of half.h ($standard) is not half.erased.h"
    emit "$base/again.h" "$FIXTURES/half.h" "-std=$standard" -DHALF_EXTRAS=2
    cmp "$base/half.h" "$base/again.h" || fail "two erasures of half.h ($standard) differ"
    # Erasure only deletes, so a configuration that reads the same lines
    # writes the same bytes.
    emit "$base/limited.h" "$FIXTURES/half.h" "-std=$standard" -DHALF_EXTRAS=2 -DHALF_LIMIT=2000
    cmp "$base/half.h" "$base/limited.h" || fail "erasing half.h with HALF_LIMIT=2000 ($standard) writes other bytes"
    for header in ordinary.h half_types.h; do
        emit "$base/$header" "$FIXTURES/$header" "-std=$standard"
        cmp "$FIXTURES/$header" "$base/$header" ||
            fail "$header holds no C++L, but its erased form ($standard) differs from it"
    done
    [ ! -s "$base/half.h.err" ] || {
        cat "$base/half.h.err" >&2
        fail "the erasure of half.h ($standard) warned"
    }
}

# The reference itself only deletes, keeps every directive and leaves no C++L.
structure() {
    deletion_only "$FIXTURES/half.h" "$FIXTURES/half.erased.h" ||
        fail "half.erased.h does more than delete from half.h"
    ! cmp -s "$FIXTURES/half.h" "$FIXTURES/half.erased.h" || fail "half.erased.h erases nothing"
    local kept
    for kept in 'int native_only(int value); /* untouched */' 'extern "C" {' \
        '#define HALF_TWICE(value) ((value) * 2)' '@interface HLFHalver' 'int half_extra(int value);' \
        '         int half(int value)' '     inline unsigned half_identity(unsigned value) { return value; }'; do
        grep -Fxq -- "$kept" "$FIXTURES/half.erased.h" || fail "half.erased.h does not keep the line '$kept'"
    done
}

# native <standard> <extras>: plain Clang refuses half.h and accepts its erased
# form, without a warning, in all four languages.
native() {
    local standard="$1" extras="$2"
    local base="$run/native.$standard.$extras"
    local defines=() language
    mkdir -p "$base"
    cp "$FIXTURES/half.erased.h" "$base/half.h"
    cp "$FIXTURES/half_types.h" "$base/half_types.h"
    if [ "$extras" != unset ]; then
        defines=("-DHALF_EXTRAS=$extras")
    fi
    for language in c objective-c c++ objective-c++; do
        local version
        case "$language" in
            c | objective-c) version=$(c_standard "$standard") ;;
            *) version="$standard" ;;
        esac
        if "$CLANG" -x "$language" "-std=$version" ${defines[@]+"${defines[@]}"} -fsyntax-only \
            "$FIXTURES/half.h" > "$base/$language.original.out" 2> "$base/$language.original.err"; then
            fail "plain Clang accepts half.h, C++L and all, as $language ($version)"
        fi
        grep -q "error: unknown type name 'verified'" "$base/$language.original.err" || {
            cat "$base/$language.original.err" >&2
            fail "plain Clang refuses half.h as $language ($version), but not at its C++L"
        }
        if ! "$CLANG" -x "$language" "-std=$version" ${defines[@]+"${defines[@]}"} -Wall -Wextra -Werror \
            -pedantic-errors -fsyntax-only "$base/half.h" > "$base/$language.out" 2> "$base/$language.err"; then
            cat "$base/$language.err" >&2
            fail "plain Clang refuses the erased header as $language ($version, HALF_EXTRAS $extras)"
        fi
        # What the language reads of the header itself, comments gone.
        "$CLANG" -x "$language" "-std=$version" ${defines[@]+"${defines[@]}"} -E "$base/half.h" 2> /dev/null |
            awk '/^# [0-9]+ "/ { own = index($0, "/half.h\"") > 0; next } own' > "$base/$language.read"
        grep -q 'int half(int value)' "$base/$language.read" ||
            fail "the erased header, read as $language ($version), does not declare half"
        if grep -n -w -E 'verified|expects|ensures|law|proves|pure|invariant|decreases' "$base/$language.read"; then
            fail "the erased header, read as $language ($version, HALF_EXTRAS $extras), keeps a C++L word"
        fi
    done
}

# unread_modes <standard>: a header Objective-C and Objective-C++ do not read is
# erased for C and C++, with a warning for each mode that does not read it.
unread_modes() {
    local standard="$1"
    local base="$run/unread_modes.$standard"
    mkdir -p "$base"
    emit "$base/not_objective.h" "$FIXTURES/not_objective.h" "-std=$standard"
    local mode
    for mode in Objective-C++ Objective-C; do
        grep -Fq "warning [unsupported-semantics]: '$FIXTURES/not_objective.h' is not read as $mode:" \
            "$base/not_objective.h.err" || {
            cat "$base/not_objective.h.err" >&2
            fail "erasing not_objective.h ($standard) does not warn that $mode does not read it"
        }
    done
    deletion_only "$FIXTURES/not_objective.h" "$base/not_objective.h" ||
        fail "the erased form of not_objective.h ($standard) does more than delete"
    [ "$(sed -n 11p "$base/not_objective.h" | tr -s ' ')" = " int quarter(int value) ;" ] ||
        fail "the erased form of not_objective.h ($standard) does not declare quarter alone on line 11"
    "$CLANG" -x c "-std=$(c_standard "$standard")" -Wall -Wextra -Werror -pedantic-errors -fsyntax-only \
        "$base/not_objective.h" 2> "$base/c.err" || {
        cat "$base/c.err" >&2
        fail "plain Clang refuses the erased form of not_objective.h as C ($standard)"
    }
    "$CLANG" -x c++ "-std=$standard" -Wall -Wextra -Werror -pedantic-errors -fsyntax-only \
        "$base/not_objective.h" 2> "$base/cpp.err" || {
        cat "$base/cpp.err" >&2
        fail "plain Clang refuses the erased form of not_objective.h as C++ ($standard)"
    }
    if "$CLANG" -x objective-c -fsyntax-only "$base/not_objective.h" 2> "$base/objc.err"; then
        fail "plain Clang accepts not_objective.h as Objective-C, which it says it is not"
    fi
    grep -Fq 'error: "not an Objective-C header"' "$base/objc.err" ||
        fail "not_objective.h is refused as Objective-C, but not by its own #error"
}

# expect_refused <name> <log> <diagnostic> <command...>: the C++L compile is
# refused with <diagnostic> and writes no program.
expect_refused() {
    local name="$1" log="$2" diagnostic="$3"
    shift 3
    if "$@" > "$log.out" 2> "$log.err"; then
        fail "$name is accepted"
    fi
    grep -Fq -- "$diagnostic" "$log.err" || {
        cat "$log.err" >&2
        fail "$name is refused, but not with '$diagnostic'"
    }
}

# callers <standard>: native callers through the erased header, and a C++L
# caller through half.h and the interface only.
callers() {
    local standard="$1"
    local other
    other=$(other_standard "$standard")
    local base="$run/callers.$standard"
    local erased="$base/erased"
    mkdir -p "$erased"
    # Compile consumers against the header this driver actually emits. Keep
    # the golden file independent for the byte comparison in emitted().
    emit "$erased/half.h" "$FIXTURES/half.h" "-std=$standard" -DHALF_EXTRAS=2
    cp "$FIXTURES/half_types.h" "$FIXTURES/caller.c" "$FIXTURES/caller.cpp" "$FIXTURES/consumer.cpp" "$erased/"

    "$CPPL" "-std=$standard" -c "$FIXTURES/half.cpp" -o "$base/half.o" \
        "--cppl-emit-interface=$base/half.cppli" > "$base/half.report" 2> "$base/half.err" || {
        cat "$base/half.err" >&2
        fail "half.cpp ($standard) is refused"
    }
    "$CPPL" "-std=$other" -c "$FIXTURES/half.cpp" -o "$base/half.other.o" \
        "--cppl-emit-interface=$base/half.other.cppli" > "$base/half.other.report" 2> "$base/half.other.err" || {
        cat "$base/half.other.err" >&2
        fail "half.cpp ($other) is refused"
    }

    # Native callers: C and C++ link and run; Objective-C and Objective-C++
    # are read.
    "$CLANG" -x c "-std=$(c_standard "$standard")" -Wall -Wextra -Werror -c "$erased/caller.c" \
        -o "$base/caller_c.o" 2> "$base/caller_c.err" || {
        cat "$base/caller_c.err" >&2
        fail "the C caller of the erased header ($standard) is refused"
    }
    "$CLANG" -x c++ "-std=$standard" -Wall -Wextra -Werror -c "$erased/caller.cpp" \
        -o "$base/caller_cpp.o" 2> "$base/caller_cpp.err" || {
        cat "$base/caller_cpp.err" >&2
        fail "the C++ caller of the erased header ($standard) is refused"
    }
    local caller output
    for caller in caller_c caller_cpp; do
        "$CLANG" "$base/$caller.o" "$base/half.o" -o "$base/$caller" 2> "$base/$caller.link.err" || {
            cat "$base/$caller.link.err" >&2
            fail "$caller ($standard) does not link with half.cpp's object"
        }
        output=$("$base/$caller") || fail "$caller ($standard) failed its runtime check"
        [ "$output" = "5 3 4 5" ] || fail "$caller ($standard) does not print '5 3 4 5'"
    done
    "$CLANG" -x objective-c "-std=$(c_standard "$standard")" -Wall -Wextra -Werror -fsyntax-only \
        "$erased/caller.c" 2> "$base/caller_objc.err" || {
        cat "$base/caller_objc.err" >&2
        fail "the Objective-C caller of the erased header ($standard) is refused"
    }
    "$CLANG" -x objective-c++ "-std=$standard" -Wall -Wextra -Werror -fsyntax-only \
        "$erased/caller.cpp" 2> "$base/caller_objcpp.err" || {
        cat "$base/caller_objcpp.err" >&2
        fail "the Objective-C++ caller of the erased header ($standard) is refused"
    }

    # SPEC: TU-007. Generate the caller's C declarations from Clang's AST
    # of the erased header, including the typedef from its include. Compile
    # this consumer in isolation so no original declaration can rescue it.
    "$CLANG" -x c "-std=$(c_standard "$standard")" -Xclang -ast-print -Xclang -ast-dump-filter=half \
        -fsyntax-only "$erased/half.h" |
        awk '/^typedef .* half_count;?$|^int half\(|^half_count half_count_of\(/ {
            sub(/;$/, ""); print $0 ";"; count++
        } END { exit count != 3 }' > "$base/bindings.c"
    cat >> "$base/bindings.c" <<'C'
int main(void) {
    half_count (*count)(half_count) = &half_count_of;
    int (*scalar)(int) = &half;
    return count(9u) == 4u && scalar(10) == 5 ? 0 : 1;
}
C
    "$CLANG" -x c "-std=$(c_standard "$standard")" -Wall -Wextra -Werror -pedantic-errors \
        -c "$base/bindings.c" -o "$base/bindings.o"
    "$CLANG" "$base/bindings.o" "$base/half.o" -o "$base/bindings"
    "$base/bindings" || fail "bindings generated from the erased header ($standard) failed"

    # The C++L caller: half.h and the interface, and nothing less.
    "$CPPL" "-std=$standard" "$FIXTURES/consumer.cpp" -o "$base/consumer" \
        "--cppl-import-interface=$base/half.cppli" "$base/half.o" > "$base/consumer.report" \
        2> "$base/consumer.err" || {
        cat "$base/consumer.err" >&2
        fail "consumer.cpp ($standard) with half.h and half.cpp's interface is refused"
    }
    "$base/consumer" || fail "consumer.cpp ($standard) does not halve 8 to 4"
    expect_refused "consumer.cpp ($standard) without half.cpp's interface" "$base/no_interface" \
        "verified function 'half' is declared but not defined in this translation unit" \
        "$CPPL" "-std=$standard" "$FIXTURES/consumer.cpp" -o "$base/no_interface"
    expect_refused "consumer.cpp ($standard) through the erased header" "$base/erased_only" \
        "it calls a function that is not declared pure" \
        "$CPPL" "-std=$standard" "$erased/consumer.cpp" -o "$base/erased_only"
    expect_refused "consumer.cpp ($standard) through the erased header and the interface" \
        "$base/erased_interface" "it calls a function that is not declared pure" \
        "$CPPL" "-std=$standard" "$erased/consumer.cpp" -o "$base/erased_interface" \
        "--cppl-import-interface=$base/half.cppli"
    expect_refused "consumer.cpp ($standard) with the interface written in $other" "$base/other_mode" \
        "it was produced in another C++ language mode" \
        "$CPPL" "-std=$standard" "$FIXTURES/consumer.cpp" -o "$base/other_mode" \
        "--cppl-import-interface=$base/half.other.cppli"
    # A contract checked under one configuration is not used under another:
    # with HALF_LIMIT=2000, half's precondition is not the one half.cpp proved
    # its contract under, though halved would verify against either.
    expect_refused "consumer.cpp ($standard) with HALF_LIMIT=2000 and an interface written without it" \
        "$base/other_limit" "the contract this translation unit declares for 'half' is not the one" \
        "$CPPL" "-std=$standard" -DHALF_LIMIT=2000 "$FIXTURES/consumer.cpp" -o "$base/other_limit" \
        "--cppl-import-interface=$base/half.cppli"
    "$CPPL" "-std=$standard" -DHALF_LIMIT=2000 -c "$FIXTURES/half.cpp" -o "$base/half.limited.o" \
        "--cppl-emit-interface=$base/half.limited.cppli" > "$base/half.limited.report" 2> "$base/half.limited.err" || {
        cat "$base/half.limited.err" >&2
        fail "half.cpp ($standard, HALF_LIMIT=2000) is refused"
    }
    "$CPPL" "-std=$standard" -DHALF_LIMIT=2000 "$FIXTURES/consumer.cpp" -o "$base/limited" \
        "--cppl-import-interface=$base/half.limited.cppli" "$base/half.limited.o" > "$base/limited.report" \
        2> "$base/limited.err" || {
        cat "$base/limited.err" >&2
        fail "consumer.cpp ($standard) with HALF_LIMIT=2000 and an interface written with it is refused"
    }
    "$base/limited" || fail "consumer.cpp ($standard, HALF_LIMIT=2000) does not halve 8 to 4"
    local refused
    for refused in no_interface erased_only erased_interface other_mode other_limit; do
        [ ! -e "$base/$refused" ] || fail "the refused compile $refused ($standard) wrote a program"
    done
}

cases_begin "$run/cases"
checked=0
case_run structure
checked=$((checked + 1))
for standard in "${standards[@]}"; do
    case_run emitted "$standard"
    checked=$((checked + 1))
    for extras in unset 1 2; do
        case_run native "$standard" "$extras"
        checked=$((checked + 1))
    done
    case_run unread_modes "$standard"
    case_run callers "$standard"
    checked=$((checked + 2))
done
cases_end

echo "erased headers: $checked cases in ${#standards[@]} standards"
