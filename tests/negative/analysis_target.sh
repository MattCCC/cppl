#!/usr/bin/env bash
# SPEC: ARITH-014, ARITH-002, DOMAIN-002
# TRUST.md TCB-CLANG-006
#
# A unit is verified for the target its program is compiled for, and for no
# other. The Clang driver compiles the object and decides its target, and it
# may decide from more than the arguments say: from the target prefix of its
# own name, or from a configuration file it reads. libclang, which resolves the
# C++ the proof is about, sees only the arguments. Each case below is one where
# an analysis left to the arguments would be made for another machine than the
# one the object is compiled for, and would prove a contract false of the
# program that runs.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
TARGET="$FIXTURES/target"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/analysis-target.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

# accept <name> <driver> <cppl arguments...>: the unit verifies, its contract
# is reported proven, and its object is produced.
accept() {
    local name="$1" driver="$2"
    shift 2
    if ! "$CPPL" --cppl-clang="$driver" -std=c++17 -c "$@" -o "$name.o" --cppl-trust-report \
        > "$name.out" 2> "$name.err"; then
        tail -30 "$name.err" >&2
        fail "refused what should verify: $name"
    fi
    [ -s "$name.o" ] || fail "$name produced no object"
    grep -Eq 'Function contracts proven: *1$' "$name.out" || fail "$name did not report its contract proven"
}

# refuse <name> <driver> <pattern> <cppl arguments...>: the compile fails,
# produces no object, reports the reason matching <pattern>, and reports
# nothing proven.
refuse() {
    local name="$1" driver="$2" pattern="$3"
    shift 3
    if "$CPPL" --cppl-clang="$driver" -std=c++17 -c "$@" -o "$name.o" --cppl-trust-report \
        > "$name.out" 2> "$name.err"; then
        fail "accepted what must be refused: $name"
    fi
    [ ! -e "$name.o" ] || fail "$name produced an object"
    if ! grep -Eq "$pattern" "$name.err"; then
        tail -30 "$name.err" >&2
        fail "$name was refused, but not because: $pattern"
    fi
    if grep -Eq 'Function contracts proven: *[1-9]' "$name.out"; then
        fail "$name reported a contract proven"
    fi
}

contract_false="verified function '[a-z_]+' does not satisfy its contract"

# The host's predefined macros, read whole: a grep that stops at its first
# match would leave the driver writing to a closed pipe, and under pipefail a
# driver killed that way would decide the host's case.
host_macros=$("$CLANG" -x c++ -E -dM - < /dev/null)

# Which fixture holds on the host, where `unsigned long` is 64 bits wide on
# LP64 systems and 32 bits on LLP64 ones.
if grep -q '^#define __SIZEOF_LONG__ 8$' <<< "$host_macros"; then
    host_true=widened
    host_false=wrapped
else
    host_true=wrapped
    host_false=widened
fi

# The host itself: the analysis and the object are both the host's.
accept host_true "$CLANG" "$TARGET/$host_true.cpp"
refuse host_false "$CLANG" "$contract_false" "$TARGET/$host_false.cpp"

# ---- the target prefix of the driver's name ---------------------------------
#
# `i686-linux-gnu-clang++` compiles for i686 because of its name; no argument
# says so. Its `unsigned long` is 32 bits wide, so `widened` is false of the
# object it compiles and `wrapped` true, whatever the host.
ln -s "$CLANG" "$run/i686-linux-gnu-clang++"
prefixed="$run/i686-linux-gnu-clang++"
[ "$("$prefixed" -print-target-triple)" = "i686-unknown-linux-gnu" ] ||
    fail "the prefixed driver does not select i686, so this test shows nothing"

refuse prefix_widened "$prefixed" "$contract_false" "$TARGET/widened.cpp"
accept prefix_wrapped "$prefixed" "$TARGET/wrapped.cpp" --cppl-emit-interface=prefix_wrapped.cppli
# The interface records the target the unit was verified for.
grep -q '^target i686-unknown-linux-gnu$' prefix_wrapped.cppli ||
    fail "the interface of the prefixed unit does not record target i686"

# ---- a configuration file the driver reads ----------------------------------
#
# A `clang++` driver reads `clang++.cfg` from its user configuration directory;
# libclang, which runs as a `clang` of its own, would not. The file gives plain
# `char` the signedness the host does not give it, so the fixture that holds of
# the host's `char` is false of the object compiled with the file.
if grep -q '^#define __CHAR_UNSIGNED__ ' <<< "$host_macros"; then
    host_char=plain_char_nonnegative
    other_char_fixture=plain_char
    other_char=-fsigned-char
else
    host_char=plain_char
    other_char_fixture=plain_char_nonnegative
    other_char=-funsigned-char
fi
refuse char_other_host "$CLANG" "$contract_false" "$TARGET/$other_char_fixture.cpp"
accept char_other_flag "$CLANG" "$TARGET/$other_char_fixture.cpp" "$other_char"
mkdir "$run/config"
printf -- '%s\n' "$other_char" > "$run/config/clang++.cfg"
configured=(--config-user-dir="$run/config")
configured_version=$("$CLANG" "${configured[@]}" --version)
grep -q "^Configuration file: .*clang++.cfg" <<< "$configured_version" ||
    fail "the driver does not read clang++.cfg from its user configuration directory, so this test shows nothing"

accept char_host "$CLANG" "$TARGET/$host_char.cpp"
refuse char_configured "$CLANG" "$contract_false" "$TARGET/$host_char.cpp" "${configured[@]}"

# The other way round: `clang.cfg` is what libclang would read by default, and
# the `clang++` driver does not read it. The object's `char` is the host's, so
# the contract holds of it, and the analysis must not read `char` as that file
# says.
mkdir "$run/libclang-config"
printf -- '%s\n' "$other_char" > "$run/libclang-config/clang.cfg"
unconfigured_version=$("$CLANG" --config-user-dir="$run/libclang-config" --version)
# A driver may read a configuration file of its own installation all the same,
# as Homebrew's does.
if grep -q "^Configuration file: .*libclang-config" <<< "$unconfigured_version"; then
    fail "the driver reads clang.cfg as well, so this case shows nothing"
fi
accept char_unconfigured "$CLANG" "$TARGET/$host_char.cpp" --config-user-dir="$run/libclang-config"

# ---- a driver whose compile job runs for another triple ---------------------
#
# Stands in for a driver whose compile job is for another triple than the one
# the analysis was given, however that comes about: it names its effective
# triple as i686's and otherwise is the real driver. What the analysis was made
# for is compared with that, so the unit is refused rather than proven for the
# host and compiled as though for i686.
lying="$run/lying-clang++"
printf '#!/bin/sh\nfor argument in "$@"; do\n    if [ "$argument" = -print-effective-triple ]; then\n        echo i686-unknown-linux-gnu\n        exit 0\n    fi\ndone\nexec "%s" "$@"\n' \
    "$CLANG" > "$lying"
chmod +x "$lying"
refuse lying_effective "$lying" \
    "its C\+\+ semantics were resolved for target '[^']+', and the Clang driver '[^']+' compiles the program for 'i686-unknown-linux-gnu'" \
    "$TARGET/$host_true.cpp"

# SPEC: ARITH-014, CXXTYPE-001. A matching triple does not make
# two releases of Clang interchangeable. The wrapper only changes
# the first line of the version answer. The next line even names the
# right release, so searching the whole output would miss the error.
version_driver="$run/version-clang++"
cat > "$version_driver" <<'DRIVER'
#!/bin/sh
for argument in "$@"; do
    if [ "$argument" = --version ]; then
        printf '%s\n' "$REPORTED_RELEASE"
        break
    fi
done
exec "$REAL_CLANG" "$@"
DRIVER
chmod +x "$version_driver"
export REAL_CLANG="$CLANG"
version=$("$CLANG" --version)
export REPORTED_RELEASE="${version%%$'\n'*}"
cache="--cppl-proof-cache=$run/search"
accept matching "$version_driver" "$TARGET/$host_true.cpp" "$cache"
accept warm "$version_driver" "$TARGET/$host_true.cpp" "$cache" --cppl-proof-cache-stats="$run/warm.stats"
grep -Eq '^reused [1-9][0-9]*$' "$run/warm.stats" || fail 'the positive control did not reuse evidence'
REPORTED_RELEASE="$REPORTED_RELEASE-other"
refuse mismatched "$version_driver" "differs from the analysis release" "$TARGET/$host_true.cpp" "$cache" \
    --cppl-emit-evidence="$run/mismatched.evidence" --cppl-proof-cache-stats="$run/mismatched.stats"
test ! -e "$run/mismatched.evidence"
grep -q '^consulted 0$' "$run/mismatched.stats"
REPORTED_RELEASE=""
refuse absent "$version_driver" "did not report its release" "$TARGET/$host_true.cpp"
# No verification has been requested for an ordinary translation unit.
echo 'int plain() { return 7; }' > plain.cpp
"$CPPL" --cppl-clang="$version_driver" -std=c++17 -c plain.cpp -o plain.o
test -s plain.o
unset REAL_CLANG REPORTED_RELEASE

# ---- more than one target ---------------------------------------------------
#
# Each `-arch` is a slice the driver compiles the program for, and one analysis
# is made for one target. Nothing in C++L refuses several: the driver refuses to
# preprocess under them, and a unit is read only once it is preprocessed. That
# is what this case keeps true (compiler/driver/src/target.hpp).
refuse two_architectures "$CLANG" "with multiple -arch options" \
    "$TARGET/$host_true.cpp" --target=x86_64-apple-macosx11 -arch x86_64 -arch arm64

# A device beside the host is a second compile of the program, here even one for
# the same target. The deployment target of an Apple system and the semantics of
# Objective-C++, which an interface records, are those of one compile, so
# neither is identified.
apple=--target=arm64-apple-macosx12.0.0
# SPEC: TUBOUND-005. For the very same triple the Darwin PCS makes the
# caller extend a narrow argument, while AAPCS can leave its upper bits set.
printf '%s\n' 'verified unsigned get(unsigned char c) ensures (result == c) { return c; }' > get.cpp
printf '%s\n' 'verified unsigned get(unsigned char c) ensures (result == c);' \
    'verified unsigned low(unsigned x) ensures (result <= 255u) { return get(static_cast<unsigned char>(x)); }' \
    > low.cpp
accept darwin "$CLANG" "$apple" -O2 get.cpp --cppl-emit-interface=darwin.cppli
accept aapcs "$CLANG" "$apple" -O2 -mabi=aapcs get.cpp --cppl-emit-interface=aapcs.cppli
accept same_abi "$CLANG" "$apple" -O2 -mabi=aapcs low.cpp --cppl-import-interface=aapcs.cppli
abi='different or unknown target ABI'
refuse to_aapcs "$CLANG" "$abi" "$apple" -O2 -mabi=aapcs low.cpp --cppl-import-interface=darwin.cppli
refuse to_darwin "$CLANG" "$abi" "$apple" -O2 low.cpp --cppl-import-interface=aapcs.cppli
printf '%s\n' '-mabi=aapcs' > abi.cfg
refuse configured_abi "$CLANG" "$abi" "$apple" -O2 "--config=$run/abi.cfg" low.cpp --cppl-import-interface=darwin.cppli
refuse layout "$CLANG" "$abi" "$apple" -fpack-struct=1 low.cpp --cppl-import-interface=darwin.cppli

# A pure link compares the interfaces of the actual objects, even when
# neither unit needed the other's contract at compile time.
printf '%s\n' 'verified unsigned local() ensures (result == 1u) { return 1u; }' \
    'int main() { return local() != 1u; }' > local.cpp
accept original "$CLANG" get.cpp --cppl-emit-interface=original.cppli
accept packed "$CLANG" -fpack-struct=1 local.cpp --cppl-emit-interface=packed.cppli
if "$CPPL" --cppl-clang="$CLANG" original.o packed.o --cppl-import-interface=original.cppli \
    --cppl-import-interface=packed.cppli -o mixed > mixed.log 2>&1 || [[ -e mixed ]] ||
    ! grep -Fq "$abi" mixed.log; then
    cat mixed.log >&2
    fail 'different object ABIs did not prevent a validated link'
fi

cp "$TARGET/widened.cpp" widened.mm
refuse device_target "$CLANG" "could not identify a single Apple deployment target" \
    "$TARGET/widened.cpp" "$apple" -fopenmp -fopenmp-targets=arm64-apple-macosx12.0.0
refuse device_semantics "$CLANG" "could not be asked which Objective-C semantics it compiles the program with" \
    -x objective-c++ widened.mm --target=x86_64-unknown-linux-gnu -fopenmp \
    -fopenmp-targets=x86_64-unknown-linux-gnu --cppl-emit-interface=device_semantics.cppli

# ---- one compile in several stages ------------------------------------------
#
# With `-save-temps` one job preprocesses the source and the next compiles what
# it wrote: both together are the one compile. Stands in for a driver that says
# something else of its second job than of its first: what the analysis is made
# for is read from every job, so none is made for two that differ.
staged="$run/staged-clang++"
cat > "$staged" <<'DRIVER'
#!/usr/bin/env bash
for argument in "$@"; do
    if [ "$argument" = '-###' ]; then
        "$REAL_CLANG" "$@" 2>&1 |
            awk -v first="$FIRST_JOB" -v second="$SECOND_JOB" '/"-cc1"/ && ++jobs == 2 { gsub(first, second) } 1' >&2
        exit "${PIPESTATUS[0]}"
    fi
done
exec "$REAL_CLANG" "$@"
DRIVER
chmod +x "$staged"
export REAL_CLANG="$CLANG"
staged_arc=(-x objective-c++ widened.mm "$apple" -save-temps=obj -fobjc-arc --cppl-emit-interface=arc.cppli)
export FIRST_JOB=macosx12 SECOND_JOB=macosx12
accept one_target "$staged" "$TARGET/widened.cpp" "$apple" -save-temps=obj
SECOND_JOB=macosx13
refuse two_targets "$staged" "could not identify a single Apple deployment target" \
    "$TARGET/widened.cpp" "$apple" -save-temps=obj
export FIRST_JOB=-fobjc-arc SECOND_JOB=-fobjc-arc
accept one_semantics "$staged" "${staged_arc[@]}"
SECOND_JOB=-fobjc-weak
refuse two_semantics "$staged" "could not be asked which Objective-C semantics it compiles the program with" \
    "${staged_arc[@]}"
unset REAL_CLANG FIRST_JOB SECOND_JOB

echo "every unit is verified for the target its program is compiled for, or refused"
