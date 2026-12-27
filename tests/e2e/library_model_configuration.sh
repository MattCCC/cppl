#!/usr/bin/env bash
# SPEC: STDOBL-044, STDOBL-063
# RFC 0031 workstream D: MSP-028; TRUST.md TCB-LIB-017.
#
# Under a memory safety profile, each unit's library-model configuration is
# read from what that unit defines once preprocessed as it is compiled, after
# its own headers. The trust report states it, or why no model applies there:
#
#   - libstdc++ and libc++ are bound by the standard and the release the
#     unit's own headers name, with the binding component a certificate is
#     checked under, in the text report and the JSON member `library_models`;
#   - libstdc++'s debug mode and its pre-C++11 string ABI, whether the
#     arguments or the unit's own text select them, and a unit whose headers
#     name no standard library are refused by name, and the claim is the same
#     as it would otherwise be;
#   - each unit of a command is read on its own;
#   - outside the profile nothing is reported.
# Each in C++17, C++20, C++23 and C++26.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/library-models.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

expect_line() {
    if ! grep -Eq -- "$2" "$1"; then
        echo "expected a line matching '$2' in $1:" >&2
        cat "$1" >&2
        exit 1
    fi
}

refuse_line() {
    if grep -Eq -- "$2" "$1"; then
        echo "expected no line matching '$2' in $1:" >&2
        cat "$1" >&2
        exit 1
    fi
}

# A string as an extended regular expression matching only itself.
literal() {
    printf '%s' "$1" | sed 's/[].*^$+?(){}|\\[]/\\&/g'
}

json_member() {
    python3 -c 'import json, sys
document = json.load(open(sys.argv[1]))
value = eval(sys.argv[2], {"d": document})
print(json.dumps(value))' "$1" "$2"
}

# The value a library's own header defines a macro as, asked of the Clang that
# compiles the units, apart from the compiler under test.
library_macro() {
    printf '#include <cstddef>\n' | "$CLANG" "$@" -x c++ -E -dM - | sed -n "s/^#define $LIBRARY_MACRO \\([0-9]*\\)L\\{0,1\\}\$/\\1/p"
}

LIBRARY_MACRO=_GLIBCXX_RELEASE
gnu_flags=()
gnu_release=$(library_macro -std=c++20)
# The Darwin driver defaults to libc++ and does not discover Homebrew's
# libstdc++ headers. Use the same real headers for the independent macro
# probe and every GNU configuration, including both units of one command.
if [[ -z $gnu_release && $(uname -s) == Darwin ]] && command -v brew >/dev/null; then
    prefix=$(brew --prefix gcc)
    target=$("$CLANG" -print-effective-triple)
    arch=${target%%-*}
    if [[ $arch == arm64 ]]; then arch=aarch64; fi
    for headers in "$prefix"/include/c++/*; do
        for machine in "$headers"/"$arch"-apple-darwin*; do
            [[ -f $machine/bits/c++config.h ]] || continue
            gnu_flags=(-nostdinc++ -isystem "$headers" -isystem "$machine" -isystem "$headers/backward")
            gnu_release=$(library_macro -std=c++20 "${gnu_flags[@]}")
            [[ -z $gnu_release ]] || break 2
        done
    done
fi
LIBRARY_MACRO=_LIBCPP_VERSION
llvm_version=$(library_macro -std=c++20 -stdlib=libc++)
[ -n "$gnu_release" ] || fail "the Clang driver '$CLANG' resolves no libstdc++ for the test to bind"
[ -n "$llvm_version" ] || fail "the Clang driver '$CLANG' resolves no libc++ for the test to bind"
llvm_release=$((llvm_version / 10000))

# A unit that includes the headers of the modeled types and runs nothing, and
# one that includes no standard header, and so names no standard library.
printf '%s\n' '#include <array>' '#include <memory>' '#include <string>' '#include <vector>' \
    'using Cells = std::vector<int>;' 'using Name = std::string;' > "$run/models.cpp"
# A library is identified by any header of its own; one that declares no
# function keeps the unit free of runtime-bearing definitions in every standard
# and configuration.
printf '%s\n' '#include <cstddef>' 'using Size = std::size_t;' > "$run/sizes.cpp"
printf '%s\n' '// A unit that includes no header.' 'struct Plain {' '    int value;' '};' > "$run/plain.cpp"
printf '%s\n' '#define _GLIBCXX_USE_CXX11_ABI 0' '#include <cstddef>' 'using Size = std::size_t;' > "$run/old_abi.cpp"

for standard in c++17 c++20 c++23 c++26; do
    out="$run/$standard"
    mkdir -p "$out"
    fixture="$run/models.cpp"

    # The configuration is bound, as the unit's own headers name it.
    for library in libstdc++ libc++; do
        if [ "$library" = libstdc++ ]; then
            stdlib=("${gnu_flags[@]}")
            release=$gnu_release
            unit="$fixture"
        else
            stdlib=(-stdlib=libc++)
            release=$llvm_release
            unit="$run/sizes.cpp"
        fi
        report="$out/$library.report"
        json="$out/$library.json"
        "$CPPL" "-std=$standard" "${stdlib[@]}" --cppl-profile=memory-safe -c "$unit" -o "$out/$library.o" \
            --cppl-trust-report --cppl-emit-trust-report="$json" > "$report" 2> "$out/$library.err" ||
            fail "a unit whose declarations run nothing was refused with $library ($standard)"
        binding="library-models=$standard/$library-$release"
        expect_line "$report" '^  library models: +1 unit$'
        expect_line "$report" "^    '$(literal "$unit")': bound to $(literal "$standard, $library $release ($binding)")\$"
        expect_line "$report" '^  claim: +Checked memory safety$'
        [ "$(json_member "$json" 'len(d["memory_safety"]["library_models"])')" = 1 ] ||
            fail "the report does not state one unit's library models ($library, $standard)"
        [ "$(json_member "$json" 'd["memory_safety"]["library_models"][0]["configuration"]')" = "\"$standard, $library $release\"" ] ||
            fail "the configuration is not reported ($library, $standard)"
        [ "$(json_member "$json" 'd["memory_safety"]["library_models"][0]["binding"]')" = "\"$binding\"" ] ||
            fail "the binding component is not reported ($library, $standard)"
        [ "$(json_member "$json" 'd["memory_safety"]["library_models"][0]["refusal"]')" = null ] ||
            fail "a bound configuration was given a refusal ($library, $standard)"
    done

    # A configuration no model is bound to is refused by name, and changes no
    # claim, since no model is used.
    refused() {
        local name="$1" reason="$2" unit="$3"
        shift 3
        local report="$out/$name.report" json="$out/$name.json"
        "$CPPL" "-std=$standard" "${gnu_flags[@]}" "$@" --cppl-profile=memory-safe -c "$unit" -o "$out/$name.o" \
            --cppl-trust-report --cppl-emit-trust-report="$json" > "$report" 2> "$out/$name.err" ||
            fail "a unit using no model was refused for its configuration ($name, $standard)"
        expect_line "$report" "^    '$(literal "$unit")': no model applies: .*$(literal "$reason")"
        refuse_line "$report" ': bound to '
        expect_line "$report" '^  claim: +Checked memory safety$'
        [ "$(json_member "$json" 'd["memory_safety"]["library_models"][0]["configuration"]')" = null ] ||
            fail "a refused configuration was reported as bound ($name, $standard)"
        [ "$(json_member "$json" 'd["memory_safety"]["library_models"][0]["binding"]')" = null ] ||
            fail "a refused configuration was given a binding ($name, $standard)"
        json_member "$json" 'd["memory_safety"]["library_models"][0]["refusal"]' | { grep -Fq -- "$reason" && cat > /dev/null; } ||
            fail "the refusal is not reported by name ($name, $standard)"
    }
    refused debug "libstdc++'s debug mode (_GLIBCXX_DEBUG)" "$run/sizes.cpp" -D_GLIBCXX_DEBUG
    old_abi="libstdc++'s C++11 string ABI, and the unit's headers define _GLIBCXX_USE_CXX11_ABI '0'"
    refused old-string-abi "$old_abi" "$run/sizes.cpp" -D_GLIBCXX_USE_CXX11_ABI=0
    # What the unit's own text defines before its headers is read as well:
    # the configuration is the unit's, not its arguments' alone.
    refused own-old-string-abi "$old_abi" "$run/old_abi.cpp"

    # Each unit is read on its own: one that names no standard library, then
    # one that does, in the order they are compiled.
    report="$out/two.report"
    json="$out/two.json"
    (cd "$out" && "$CPPL" "-std=$standard" "${gnu_flags[@]}" --cppl-profile=memory-safe -c "$run/plain.cpp" "$fixture" \
        --cppl-trust-report --cppl-emit-trust-report="$json" > "$report" 2> "$out/two.err") ||
        fail "two units whose declarations run nothing were refused ($standard)"
    expect_line "$report" '^  library models: +2 units$'
    expect_line "$report" "^    '$(literal "$run/plain.cpp")': no model applies: the unit's headers identify no standard library"
    expect_line "$report" "^    '$(literal "$fixture")': bound to $(literal "$standard, libstdc++ $gnu_release")"
    [ "$(json_member "$json" '[unit["unit"] for unit in d["memory_safety"]["library_models"]]')" = "[\"$run/plain.cpp\", \"$fixture\"]" ] ||
        fail "the units are not each reported, in order ($standard)"
    [ "$(json_member "$json" 'd["memory_safety"]["library_models"][1]["binding"]')" = "\"library-models=$standard/libstdc++-$gnu_release\"" ] ||
        fail "the second unit is not bound by its own headers ($standard)"

    # Outside the profile nothing is reported.
    "$CPPL" "-std=$standard" "${gnu_flags[@]}" -c "$fixture" -o "$out/ordinary.o" --cppl-trust-report \
        --cppl-emit-trust-report="$out/ordinary.json" > "$out/ordinary.report"
    refuse_line "$out/ordinary.report" 'library models'
    [ "$(json_member "$out/ordinary.json" '"memory_safety" in d')" = false ] ||
        fail "an ordinary report states a library-model configuration ($standard)"
done

echo "each unit's library-model configuration is read from its own headers and reported, or refused by name"
