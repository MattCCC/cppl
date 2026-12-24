#!/usr/bin/env bash
# RFC 0032: CLI-020
# SPEC: TUBOUND-005
#
# SPEC: FFI-009
# What is proven in an Objective-C++ unit is bound to the mode it was proven
# in: its C++ standard, and the Objective-C semantics Clang compiles it with,
# the runtime and its version, ARC, ARC exceptions, weak references and blocks
# among them. A verification interface records that mode, and a unit compiled
# in another, a C++ unit or an Objective-C++ unit under other options, is
# refused it by name. A C++ unit's interface records its mode exactly as before.
# A runtime this compiler cannot identify is refused rather than given a
# default, and one command never binds units of both languages to one mode.
# Every case runs in C++17, C++20, C++23 and C++26.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/objective_cpp/interfaces"
WORK="$3"

# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objective-cpp-interfaces.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# accept <name> <cppl arguments...>: the compile succeeds.
accept() {
    local name="$1"
    shift
    if ! "$CPPL" "$@" > "$name.out" 2> "$name.err"; then
        tail -30 "$name.err" >&2
        fail "refused what should verify: $name"
    fi
}

# refuse <name> <pattern> <cppl arguments...>: the compile fails, writes no
# object, interface or report, reports the reason matching <pattern>, and
# describes nothing as proven.
refuse() {
    local name="$1" pattern="$2"
    shift 2
    if "$CPPL" "$@" --cppl-trust-report > "$name.out" 2> "$name.err"; then
        fail "accepted what must be refused: $name"
    fi
    local written
    for written in "$name.o" "$name.cppli" "$name.report" client.o twice.o; do
        [ ! -e "$written" ] || fail "$name wrote $written"
    done
    if ! grep -Eq "$pattern" "$name.err"; then
        tail -30 "$name.err" >&2
        fail "$name was refused, but not because: $pattern"
    fi
    if grep -Eq 'PROVEN|C\+\+L Trust Report|Function contracts proven: *[1-9]' "$name.out" "$name.err"; then
        fail "$name was described as proven"
    fi
}

# language <interface>: the language mode the interface records, decoded from
# its percent-encoded `language` line.
language() {
    sed -n 's/^language //p' "$1" | sed 's/%20/ /g'
}

# The refusal of an interface proven in another mode, which names both.
other_mode() {
    printf "cannot use verification interface '%s': it was produced in another C\\\\+\\\\+ language mode: it records '%s', and this compile uses '%s'" "$1" "$2" "$3"
}

standard_case() {
    local std="$1" identity="${1/%26/2c}"
    local cxx="c\\+\\+${identity#c++}"
    local dir="$run/$std"
    mkdir -p "$dir"
    cp "$FIXTURES"/* "$dir/"
    cd "$dir"
    # GNUstep 2 has no Mach-O objects, so macOS compares two versions before it.
    # Clang turns blocks on by default there.
    local version=2.0 earlier=1.9 blocks=''
    if [ "$(uname -s)" = Darwin ]; then version=1.9 earlier=1.8 blocks='-fblocks '; fi
    local gnustep=(-fobjc-runtime="gnustep-$version")
    local arc=(-fobjc-runtime="gnustep-$version" -fobjc-arc)

    # With RTTI and exceptions enabled, a C++ unit records the standard
    # alone, byte for byte, with nothing of Objective-C in it.
    accept twice_cpp -std="$std" -c twice.cpp -o twice_cpp.o --cppl-emit-interface=twice_cpp.cppli
    [ "$(grep -c '^language ' twice_cpp.cppli)" = 1 ] || fail "twice_cpp.cppli records no single language mode"
    grep -qx "language $identity" twice_cpp.cppli || fail "twice_cpp.cppli does not record exactly 'language $identity'"
    if grep -v '^\(unit\|source\|library\|object\) ' twice_cpp.cppli | { grep -qi 'objc\|objective' && cat > /dev/null; }; then
        fail "twice_cpp.cppli records Objective-C semantics for a C++ unit"
    fi
    accept cpp_client -std="$std" -c client.cpp -o cpp_client.o --cppl-import-interface=twice_cpp.cppli

    # An Objective-C++ unit's interface records the language, the standard and
    # every Objective-C option of the compile, the runtime among them, and is
    # used by a unit compiled in the same mode, by name or by `-x`.
    accept twice_mm -std="$std" -c twice.mm -o twice_mm.o --cppl-emit-interface=twice_mm.cppli
    local mm
    mm=$(language twice_mm.cppli)
    case "$mm" in
        "objective-c++ $identity "*-fobjc-runtime=*) ;;
        *) fail "twice_mm.cppli records the language mode '$mm', with no Objective-C++ runtime" ;;
    esac
    accept mm_client -std="$std" -c client.mm -o mm_client.o --cppl-import-interface=twice_mm.cppli

    # SPEC: TUBOUND-005, FFI-009. The effective RTTI mode participates in
    # both identities, even if a command-line definition mimics the probe.
    for ext in cpp mm; do
        accept "off_$ext" -std="$std" -frtti -fno-rtti -D__cppl_probe_rtti=1 -c "twice.$ext" \
            -o "off_$ext.o" "--cppl-emit-interface=off_$ext.cppli"
        accept "same_$ext" -std="$std" -fno-rtti -c "client.$ext" -o "same_$ext.o" \
            "--cppl-import-interface=off_$ext.cppli"
        refuse "on_off_$ext" 'another C\+\+ language mode.*-fno-rtti' -std="$std" -fno-rtti \
            -c "client.$ext" "--cppl-import-interface=twice_$ext.cppli"
        refuse "off_on_$ext" 'another C\+\+ language mode.*-fno-rtti' -std="$std" -fno-rtti -frtti \
            -c "client.$ext" "--cppl-import-interface=off_$ext.cppli"

        # SPEC: TUBOUND-005, FFI-009. COMPAT-EXC-001 applies even to
        # a contract whose implementation never explicitly throws.
        accept "noeh_$ext" -std="$std" -fexceptions -fno-exceptions -D__cppl_probe_exceptions=1 \
            -c "twice.$ext" -o "noeh_$ext.o" "--cppl-emit-interface=noeh_$ext.cppli"
        accept "same_noeh_$ext" -std="$std" -fno-exceptions -c "client.$ext" -o "same_noeh_$ext.o" \
            "--cppl-import-interface=noeh_$ext.cppli"
        refuse "eh_off_$ext" 'another C\+\+ language mode.*-fno-exceptions' -std="$std" -fno-exceptions \
            -c "client.$ext" -o "eh_off_$ext.o" "--cppl-import-interface=twice_$ext.cppli"
        refuse "eh_on_$ext" 'another C\+\+ language mode.*-fno-exceptions' -std="$std" -fno-exceptions -fexceptions \
            -c "client.$ext" -o "eh_on_$ext.o" "--cppl-import-interface=noeh_$ext.cppli"
    done
    [ "$(language noeh_cpp.cppli)" = "$identity -fno-exceptions" ] || fail "wrong C++ exception mode"
    refuse eh_vs_rtti 'another C\+\+ language mode.*-fno-exceptions.*-fno-rtti' -std="$std" -fno-rtti \
        -c client.cpp -o eh_vs_rtti.o --cppl-import-interface=noeh_cpp.cppli
    accept typed_client -std="$std" -c -x objective-c++ client.cpp -o typed_client.o \
        --cppl-import-interface=twice_mm.cppli

    # Across languages, either way.
    refuse cpp_uses_mm "$(other_mode twice_mm.cppli "objective-c\\+\\+ $cxx [^']*-fobjc-runtime=[^']*" "$cxx")" \
        -std="$std" -c client.cpp -o cpp_uses_mm.o --cppl-import-interface=twice_mm.cppli
    refuse mm_uses_cpp "$(other_mode twice_cpp.cppli "$cxx" "objective-c\\+\\+ $cxx [^']*-fobjc-runtime=[^']*")" \
        -std="$std" -c client.mm -o mm_uses_cpp.o --cppl-import-interface=twice_cpp.cppli
    refuse typed_cpp_uses_mm "$(other_mode twice_mm.cppli "objective-c\\+\\+ $cxx [^']*" "$cxx")" \
        -std="$std" -c -x c++ client.cpp -o typed_cpp_uses_mm.o --cppl-import-interface=twice_mm.cppli

    # Across runtimes: another kind, and another version of one.
    accept twice_gnustep -std="$std" "${gnustep[@]}" -c twice.mm -o twice_gnustep.o \
        --cppl-emit-interface=twice_gnustep.cppli
    case "$(language twice_gnustep.cppli)" in
        "objective-c++ $identity $blocks-fobjc-runtime=gnustep-$version "*) ;;
        *) fail "twice_gnustep.cppli records the language mode '$(language twice_gnustep.cppli)'" ;;
    esac
    accept gnustep_client -std="$std" "${gnustep[@]}" -c client.mm -o gnustep_client.o \
        --cppl-import-interface=twice_gnustep.cppli
    local recorded="[^']*-fobjc-runtime=gnustep-${version/./\\.}[^']*"
    refuse other_runtime "$(other_mode twice_gnustep.cppli "$recorded" "[^']*-fobjc-runtime=gcc[^']*")" \
        -std="$std" -fobjc-runtime=gcc -c client.mm -o other_runtime.o --cppl-import-interface=twice_gnustep.cppli
    refuse other_version "$(other_mode twice_gnustep.cppli "$recorded" "[^']*-fobjc-runtime=gnustep-${earlier/./\\.}[^']*")" \
        -std="$std" -fobjc-runtime="gnustep-$earlier" -c client.mm -o other_version.o --cppl-import-interface=twice_gnustep.cppli

    # Across ARC, either way, and across ARC exceptions.
    accept twice_arc -std="$std" "${arc[@]}" -c twice.mm -o twice_arc.o --cppl-emit-interface=twice_arc.cppli
    grep -q '%20-fobjc-arc%20' twice_arc.cppli || fail "twice_arc.cppli does not record ARC"
    accept arc_client -std="$std" "${arc[@]}" -c client.mm -o arc_client.o --cppl-import-interface=twice_arc.cppli
    refuse arc_uses_manual "$(other_mode twice_gnustep.cppli "[^']*" "[^']* -fobjc-arc [^']*")" \
        -std="$std" "${arc[@]}" -c client.mm -o arc_uses_manual.o --cppl-import-interface=twice_gnustep.cppli
    refuse manual_uses_arc "$(other_mode twice_arc.cppli "[^']* -fobjc-arc [^']*" "[^']*")" \
        -std="$std" "${gnustep[@]}" -c client.mm -o manual_uses_arc.o --cppl-import-interface=twice_arc.cppli
    refuse arc_exceptions "$(other_mode twice_arc.cppli "[^']* -fobjc-arc-exceptions [^']*" "[^']*")" \
        -std="$std" "${arc[@]}" -fno-objc-arc-exceptions -c client.mm -o arc_exceptions.o \
        --cppl-import-interface=twice_arc.cppli

    # Across weak references and blocks.
    refuse weak "$(other_mode twice_gnustep.cppli "[^']*" "[^']* -fobjc-weak [^']*")" \
        -std="$std" "${gnustep[@]}" -fobjc-weak -c client.mm -o weak.o --cppl-import-interface=twice_gnustep.cppli
    accept twice_no_blocks -std="$std" "${gnustep[@]}" -fno-blocks -c twice.mm -o twice_no_blocks.o \
        --cppl-emit-interface=twice_no_blocks.cppli
    refuse blocks "$(other_mode twice_no_blocks.cppli "[^']*" "[^']* -fblocks [^']*")" \
        -std="$std" "${gnustep[@]}" -fblocks -c client.mm -o blocks.o --cppl-import-interface=twice_no_blocks.cppli

    # SPEC: ARITH-014, FFI-009, TUBOUND-005. Clang expands deployment
    # versions in cc1. Match the same job, retain the simulator environment
    # and refuse a different OS version even under one driver target.
    accept simulator -std="$std" -target arm64-apple-ios15.0-simulator -fobjc-arc -c twice.mm \
        -o simulator.o --cppl-emit-interface=simulator.cppli --cppl-emit-trust-report=simulator.json
    grep -Fxq 'target arm64-apple-ios15.0.0-simulator' simulator.cppli
    grep -Fq '"target": "arm64-apple-ios15.0.0-simulator"' simulator.json
    accept simulator_client -std="$std" -target arm64-apple-ios15.0.0-simulator -fobjc-arc -c client.mm \
        -o simulator_client.o --cppl-import-interface=simulator.cppli
    refuse ambiguous "could not identify a single Apple deployment target" \
        -std="$std" -target arm64-apple-ios15.0-simulator -Xclang -triple -Xclang arm64-apple-ios15.0.0-simulator \
        -c twice.mm -o ambiguous.o --cppl-emit-interface=ambiguous.cppli
    # Clang compiles in several jobs where each stage is saved or bitcode is
    # embedded. All of them are the one compile, with one target and one kind
    # of semantics, so what is recorded is what a single job gives.
    local stages
    for stages in -save-temps=obj -fembed-bitcode; do
        accept "staged$stages" -std="$std" -target arm64-apple-ios15.0-simulator -fobjc-arc "$stages" -c twice.mm \
            -o "staged$stages.o" --cppl-emit-interface="staged$stages.cppli"
        grep -Fxq 'target arm64-apple-ios15.0.0-simulator' "staged$stages.cppli"
        [ "$(language "staged$stages.cppli")" = "$(language simulator.cppli)" ] ||
            fail "$stages records another language mode: $(language "staged$stages.cppli")"
    done
    accept macos -std="$std" -target arm64-apple-darwin -mmacosx-version-min=12.0 -c twice.cpp \
        -o macos.o --cppl-emit-interface=macos.cppli
    grep -Fxq 'target arm64-apple-macosx12.0.0' macos.cppli
    refuse deployment "it was produced for another target.*arm64-apple-macosx12.0.0.*arm64-apple-macosx13.0.0" \
        -std="$std" -target arm64-apple-darwin -mmacosx-version-min=13.0 -c client.cpp -o deployment.o \
        --cppl-import-interface=macos.cppli

    # A runtime this compiler does not identify is refused by name, and no
    # interface is written for it.
    refuse unidentified "the Objective-C runtime 'objfw-1\\.0' the program is compiled for is not one this compiler identifies" \
        -std="$std" -fobjc-runtime=objfw-1.0 -c twice.mm -o unidentified.o --cppl-emit-interface=unidentified.cppli

    # One command never binds units of both languages to one mode.
    refuse mixed_import "'--cppl-import-interface' binds what is proven to one language mode, and this command compiles units both as C\\+\\+ and as Objective-C\\+\\+" \
        -std="$std" -c client.mm client.cpp --cppl-import-interface=twice_mm.cppli
    refuse mixed_report "'--cppl-emit-trust-report' binds what is proven to one language mode, and this command compiles units both as C\\+\\+ and as Objective-C\\+\\+" \
        -std="$std" -c twice.mm twice.cpp --cppl-emit-trust-report=mixed_report.report
    refuse mixed_emit "'--cppl-emit-interface' records the verification interface of one translation unit" \
        -std="$std" -c twice.mm twice.cpp --cppl-emit-interface=mixed_emit.cppli
}

cases_begin "$run/cases"
for std in c++17 c++20 c++23 c++26; do
    case_run standard_case "$std"
done
cases_end

echo "objective-c++ interfaces: bound to the language mode and Objective-C semantics they were proven in"
