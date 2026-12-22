#!/usr/bin/env bash
# SPEC: MEM-034, MEM-035, MEM-036, MEM-037, MEM-038, MEM-039, MEM-041, MEM-042, MEM-043, MEM-044, MEM-045, MEM-046, MEM-052, MEM-053, MEM-054, MEM-055, MEM-056, MEM-057, MEM-058, MEM-059
# RFC 0031 workstream A: MSP-001 to MSP-005, MSP-025 to MSP-027, MSP-038 to
# MSP-044, MSP-052 to MSP-054; TRUST.md 37, TCB-POLICY-001 to TCB-POLICY-003.
#
# `--cppl-profile=memory-safe` and `--cppl-profile=memory-safe-strict` put every
# unit a command compiles in a runtime domain and decide a claim of it. This
# compiler has no resource checker yet, so the claim can be Checked only where
# the domain holds no runtime-bearing definition:
#
#   - a unit whose declarations run nothing is Checked, modular and open, and
#     the JSON report is version 2 with a `memory_safety` member;
#   - each runtime-bearing definition is refused by name, the compile fails and
#     the claim is Rejected, under either policy;
#   - a declared unsafe boundary is Unchecked under memory-safe, reported with
#     its open entry point, and refused under memory-safe-strict; `main`
#     linked into an executable makes a closed claim;
#   - trusted laws are listed as declared dependencies, and memory-safe-strict
#     refuses a trusted law admitting a memory proposition wherever declared;
#   - an interface a profile compile writes records its policy, claim, scope,
#     baseline, definitions and dependencies, and an ordinary one none of
#     them; an imported interface written under a weaker policy than the one
#     that governs is refused, and one written under the same or a stronger
#     one is listed as a declared dependency;
#   - a link input, a link option, an instrumentation option, a response file
#     and arguments the environment edits are refused, and so is a command
#     that only links;
#   - a system header's out-of-line definition is refused and its inline one
#     is not, and a variable template's instantiation is read like a variable;
#   - an unsafe block is named with the function reaching it under the strict
#     policy, and a shared library is open over what it exports;
#   - the stronger policy governs in either order, an unknown one is refused;
#   - outside the profile nothing changes: the same units compile, the report
#     is version 1 with no `memory_safety` member, and Clang's own `--profile`
#     reaches Clang;
#   - a function with a pointer parameter is covered against the summary its
#     verified contract states, and each caller against its callee's: in a
#     modular claim each is an open entry and the claim is Conditional, in an
#     executable whose callers are all checked it is Checked, and one an
#     unsafe function may call rests on it; callers holding nothing the
#     contract requires are refused by the resource checker, and contracts
#     the profile derives no summary of are refused by name (MEM-059);
#   - the profile's words stay ordinary names.
# Each in C++17, C++20, C++23 and C++26.
set -euo pipefail
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

CPPL="$1"
FIXTURES="$2/memory_safety"
TWINS="$2/negative/twins"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/memory-safety.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# Whether a file holds a line matching an extended regular expression.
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

# A JSON member of a report, read with the interpreter the suite already has.
json_member() {
    python3 -c 'import json, sys
document = json.load(open(sys.argv[1]))
value = eval(sys.argv[2], {"d": document})
print(json.dumps(value))' "$1" "$2"
}

check_standard() {
    local standard="$1" out
    out="$run/$standard"
    mkdir -p "$out"

    # A domain with no runtime-bearing definition, under either policy.
    for profile in memory-safe memory-safe-strict; do
        "$CPPL" "-std=$standard" "--cppl-profile=$profile" -c "$FIXTURES/no_runtime.cpp" -o "$out/no_runtime.o" \
            --cppl-trust-report --cppl-emit-trust-report="$out/no_runtime.$profile.json" \
            > "$out/no_runtime.$profile.report" 2> "$out/no_runtime.$profile.err" ||
            fail "a unit whose declarations run nothing was refused under $profile ($standard)"
        [ -s "$out/no_runtime.$profile.err" ] && fail "a unit whose declarations run nothing drew a diagnostic ($standard)"
        [ -f "$out/no_runtime.o" ] || fail "no object was written ($standard)"
        report="$out/no_runtime.$profile.report"
        expect_line "$report" "^Memory safety profile: +$profile \\(requested: $profile\\)\$"
        expect_line "$report" '^  claim: +Checked memory safety$'
        expect_line "$report" '^  scope: +modular: '
        expect_line "$report" '^  closed: +no$'
        expect_line "$report" '^  runtime-bearing definitions: 0 \(0 checked, 0 conditional, 0 unchecked, 0 rejected\)$'
        expect_line "$report" '^  baseline: +version 1$'
        expect_line "$report" '^    resource-checker: '
        expect_line "$report" '^TCB correspondence: .* memory_profile_lowering resource_checker( |$)'
        json="$out/no_runtime.$profile.json"
        [ "$(json_member "$json" 'd["version"]')" = 2 ] || fail "a profile report is not version 2 ($standard)"
        [ "$(json_member "$json" '"resource_checker" in d["trust_model"]["layers"]["correspondence"]')" = true ] ||
            fail "the profile omits the resource checker dependency"
        [ "$(json_member "$json" 'd["memory_safety"]["policy"]')" = "\"$profile\"" ] || fail "the policy is not recorded"
        [ "$(json_member "$json" 'd["memory_safety"]["claim"]')" = '"checked"' ] || fail "the claim is not recorded"
        [ "$(json_member "$json" 'd["memory_safety"]["scope"]')" = '"modular"' ] || fail "the scope is not recorded"
        [ "$(json_member "$json" 'd["memory_safety"]["closed"]')" = false ] || fail "a modular claim was closed"
        [ "$(json_member "$json" 'len(d["memory_safety"]["baseline"]["assumptions"])')" = 9 ] ||
            fail "the baseline is not enumerated"
    done

    # Outside the profile the report is what it has always been.
    "$CPPL" "-std=$standard" -c "$FIXTURES/no_runtime.cpp" -o "$out/no_runtime.o" --cppl-trust-report \
        --cppl-emit-trust-report="$out/ordinary.json" > "$out/ordinary.report"
    [ "$(json_member "$out/ordinary.json" 'd["version"]')" = 1 ] || fail "an ordinary report is not version 1"
    [ "$(json_member "$out/ordinary.json" '"resource_checker" in d["trust_model"]["layers"]["correspondence"]')" = false ] ||
        fail "an ordinary report introduced the profile checker"
    [ "$(json_member "$out/ordinary.json" '"memory_safety" in d')" = false ] ||
        fail "an ordinary report has a memory_safety member"
    refuse_line "$out/ordinary.report" 'Memory safety'

    # MEM-036. Clang folds signed overflow even when it cannot guarantee
    # constant initialization. Check the boundary under both policies.
    for profile in memory-safe memory-safe-strict; do
        "$CPPL" "-std=$standard" "--cppl-profile=$profile" -c "$FIXTURES/integer_initializer.cpp" -o "$out/limit.o"
        if "$CPPL" "-std=$standard" "--cppl-profile=$profile" -c \
            "$FIXTURES/../negative/twins/integer_initializer.cpp" -o "$out/overflow.o" 2> "$out/overflow.err"; then
            fail "signed overflow passed as a constant initializer under $profile ($standard)"
        fi
        test ! -e "$out/overflow.o"
        expect_line "$out/overflow.err" "variable of static storage duration 'largest' is not covered: its initializer contains integer arithmetic"
    done

    # Each runtime-bearing definition is refused by name, under either policy;
    # outside the profile the unit is ordinary C++.
    for profile in memory-safe memory-safe-strict; do
        err="$out/runtime.$profile.err"
        if "$CPPL" "-std=$standard" "--cppl-profile=$profile" -c "$FIXTURES/runtime_definitions.cpp" \
            -o "$out/runtime.o" --cppl-emit-trust-report="$out/runtime.json" 2> "$err"; then
            fail "runtime-bearing definitions were admitted under $profile ($standard)"
        fi
        [ -f "$out/runtime.o" ] && fail "a rejected compile wrote its object ($standard)"
        [ -f "$out/runtime.json" ] && fail "a rejected compile wrote a trust report ($standard)"
        prefix="error \\[unsupported-semantics\\]: $profile profile:"
        expect_line "$err" "runtime_definitions.cpp:6:5: $prefix function 'scale' is not covered: its runtime operations are not modeled"
        expect_line "$err" "runtime_definitions.cpp:10:12: $prefix function 'unused_helper' is not covered"
        expect_line "$err" "runtime_definitions.cpp:14:5: $prefix variable of static storage duration 'started' is not covered: its initializer calls 'scale'"
        expect_line "$err" "runtime_definitions.cpp:15:7: $prefix variable of static storage duration 'chosen' is not covered: its initializer refers to the function 'scale'"
        expect_line "$err" "runtime_definitions.cpp:16:6: $prefix variable of static storage duration 'doubler' is not covered: its initializer holds a lambda"
        expect_line "$err" "runtime_definitions.cpp:19:13: $prefix variable of static storage duration 'label' is not covered: its type has a destructor that is not trivial"
        expect_line "$err" "runtime_definitions.cpp:22:5: $prefix function 'Closer::~Closer' is not covered"
        expect_line "$err" "runtime_definitions.cpp:24:8: $prefix variable of static storage duration 'closer' is not covered"
        expect_line "$err" "runtime_definitions.cpp:29:1: $prefix explicit instantiation 'int twice<int>\\(int\\)' is not covered"
        expect_line "$err" "runtime_definitions.cpp:31:1: $prefix namespace-scope assembly 'asm' is not covered"
        # A trivial class's default construction runs nothing; another's runs
        # its constructor.
        expect_line "$err" "runtime_definitions.cpp:37:9: $prefix variable of static storage duration 'counter' is not covered: its initializer calls 'Counter'"
        # A variable template's instantiation and explicit specialization are
        # variables; its partial specialization is a pattern.
        expect_line "$err" "runtime_definitions.cpp:39:22: $prefix variable of static storage duration 'made' is not covered: its initializer calls 'scale'"
        expect_line "$err" "runtime_definitions.cpp:41:19: $prefix variable of static storage duration 'made' is not covered: its initializer calls 'scale'"
        expect_line "$err" "runtime_definitions.cpp:45:5: $prefix variable of static storage duration 'made_int' is not covered: its initializer refers to 'made'"
        refuse_line "$err" 'runtime_definitions.cpp:(40|42|43|44):'
        expect_line "$err" '^  .*note: not modeled: the profile does not check this yet, which is not a finding that it is unsafe$'
        expect_line "$err" "^error \\[policy\\]: $profile profile: the memory-safety claim of this compile is Rejected \\(RFC 0031 MSP-038\\): 15 of 15 runtime-bearing definitions refused, 0 inputs or options refused\$"
        [ "$(grep -c 'is not covered' "$err")" = 15 ] || fail "a definition was refused twice, or one more was ($standard)"
    done
    "$CPPL" "-std=$standard" -c "$FIXTURES/runtime_definitions.cpp" -o "$out/runtime.o" 2> "$out/runtime.err" ||
        fail "the runtime definitions do not compile outside the profile ($standard)"
    [ -s "$out/runtime.err" ] && fail "the runtime definitions drew a diagnostic outside the profile ($standard)"

    # A system header's inline function is emitted only where emitted code
    # refers to it; one it defines out of line is emitted by every unit.
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -isystem "$FIXTURES/system" -c "$FIXTURES/system_header.cpp" \
        -o "$out/system.o" 2> "$out/system.err"; then
        fail "a system header's out-of-line definition was admitted ($standard)"
    fi
    expect_line "$out/system.err" "defines.hpp:12:5: error \\[unsupported-semantics\\]: memory-safe profile: function 'system_defined' is not covered: a system header defines it out of line"
    refuse_line "$out/system.err" 'system_inline'
    expect_line "$out/system.err" '1 of 1 runtime-bearing definitions refused'

    # An unsafe block an ordinary function reaches: the function is not
    # modeled under either policy, and the strict one refuses the block too.
    for profile in memory-safe memory-safe-strict; do
        if "$CPPL" "-std=$standard" "--cppl-profile=$profile" -c "$FIXTURES/unsafe_block.cpp" -o "$out/block.o" \
            2> "$out/block.$profile.err"; then
            fail "a function with an unsafe block was admitted under $profile ($standard)"
        fi
        expect_line "$out/block.$profile.err" "unsafe_block.cpp:4:5: error \\[unsupported-semantics\\]: $profile profile: function 'first_cell' is not covered"
    done
    expect_line "$out/block.memory-safe-strict.err" "unsafe_block.cpp:5:5: error \\[policy\\]: memory-safe-strict profile: the unsafe block \\(.*unsafe_block.cpp:5\\), which function 'first_cell' reaches, is refused"
    expect_line "$out/block.memory-safe-strict.err" "note: reached through function 'first_cell'"
    refuse_line "$out/block.memory-safe.err" 'the unsafe block'

    # A declared unsafe boundary: Unchecked and open under memory-safe,
    # refused under memory-safe-strict.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/unsafe_boundary.cpp" -o "$out/boundary.o" \
        --cppl-trust-report --cppl-emit-trust-report="$out/boundary.json" > "$out/boundary.report" \
        2> "$out/boundary.err" || fail "a declared boundary was refused under memory-safe ($standard)"
    expect_line "$out/boundary.err" '^warning \[policy\]: memory-safe profile: the memory-safety claim of this compile is Unchecked \(RFC 0031 MSP-038\): 1 of 1 runtime-bearing definitions run unchecked'
    expect_line "$out/boundary.report" '^  claim: +Unchecked$'
    expect_line "$out/boundary.report" '^    unchecked: function read_cell \(.*unsafe_boundary\.cpp:4:12\), it is declared unsafe'
    expect_line "$out/boundary.report" '^  open entry points: +1$'
    expect_line "$out/boundary.report" '^    read_cell, whose memory safety holds only for callers that meet its entry contract$'
    [ "$(json_member "$out/boundary.json" 'd["memory_safety"]["claim"]')" = '"unchecked"' ] ||
        fail "the Unchecked claim is not recorded ($standard)"
    [ "$(json_member "$out/boundary.json" 'd["memory_safety"]["definitions"][0]["coverage"]')" = '"declared_unsafe"' ] ||
        fail "the boundary's coverage is not recorded ($standard)"
    [ "$(json_member "$out/boundary.json" 'd["memory_safety"]["open_entries"]')" = '["read_cell"]' ] ||
        fail "the open entry point is not recorded ($standard)"
    # -w silences the warning, never the claim.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -w -c "$FIXTURES/unsafe_boundary.cpp" -o "$out/boundary.o" \
        2> "$out/boundary.silenced.err"
    [ -s "$out/boundary.silenced.err" ] && fail "-w did not silence the Unchecked warning ($standard)"
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe-strict -c "$FIXTURES/unsafe_boundary.cpp" \
        -o "$out/boundary-strict.o" 2> "$out/boundary.strict.err"; then
        fail "the strict policy admitted a declared boundary ($standard)"
    fi
    expect_line "$out/boundary.strict.err" "unsafe_boundary.cpp:4:12: error \\[policy\\]: memory-safe-strict profile: function 'read_cell' is refused: it is declared unsafe"
    expect_line "$out/boundary.strict.err" "note: '--cppl-profile=memory-safe' admits a declared boundary"
    # The stronger policy governs in either order, and is the one reported.
    for order in "--cppl-profile=memory-safe --cppl-profile=memory-safe-strict" \
        "--cppl-profile=memory-safe-strict --cppl-profile=memory-safe"; do
        # shellcheck disable=SC2086
        if "$CPPL" "-std=$standard" $order -c "$FIXTURES/unsafe_boundary.cpp" -o "$out/boundary-both.o" \
            2> "$out/boundary.both.err"; then
            fail "a weaker policy named with the strict one weakened it ($order, $standard)"
        fi
        expect_line "$out/boundary.both.err" 'memory-safe-strict profile: the memory-safety claim of this compile is Rejected'
    done

    # An executable whose `main` is a declared boundary: closed and Unchecked.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe "$FIXTURES/unsafe_main.cpp" -o "$out/program" \
        --cppl-trust-report > "$out/program.report" 2> "$out/program.err" ||
        fail "an executable with an unsafe main was refused under memory-safe ($standard)"
    expect_line "$out/program.report" '^  claim: +Unchecked$'
    expect_line "$out/program.report" '^  scope: +executable: '
    expect_line "$out/program.report" '^  closed: +yes$'
    expect_line "$out/program.report" '^  open entry points: +0$'
    "$out/program"

    # A shared library is closed over what it defines, and every function it
    # exports is an open entry point.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -shared -fPIC "$FIXTURES/unsafe_boundary.cpp" \
        -o "$out/library.so" --cppl-trust-report > "$out/library.report" 2> "$out/library.err" ||
        fail "a shared library with a declared boundary was refused under memory-safe ($standard)"
    expect_line "$out/library.report" '^  scope: +shared library: '
    expect_line "$out/library.report" '^  closed: +no$'
    expect_line "$out/library.report" '^    read_cell, whose memory safety holds only for callers that meet its entry contract$'

    # Trusted laws no runtime-bearing definition rests on are declared
    # dependencies, listed, and the claim stays Checked under either policy;
    # the strict one refuses a trusted law admitting a memory proposition
    # wherever it is declared.
    twin="$TWINS/memory_safety_trusted_laws.cpp"
    for profile in memory-safe memory-safe-strict; do
        "$CPPL" "-std=$standard" "--cppl-profile=$profile" -c "$FIXTURES/trusted_laws.cpp" -o "$out/laws.o" \
            --cppl-trust-report --cppl-emit-interface="$out/laws.$profile.cppli" > "$out/laws.$profile.report" \
            2> "$out/laws.$profile.err" || fail "trusted laws nothing runtime rests on were refused under $profile ($standard)"
        [ -s "$out/laws.$profile.err" ] && fail "trusted laws nothing runtime rests on drew a diagnostic ($standard)"
        expect_line "$out/laws.$profile.report" '^  claim: +Checked memory safety$'
        expect_line "$out/laws.$profile.report" '^  declared dependencies: +1$'
        expect_line "$out/laws.$profile.report" "^    the trusted law 'adding_zero' \\(.*trusted_laws\\.cpp:10\\), checked: it takes effect only through a definition resting on it\$"
    done
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$twin" -o "$out/memory-law.o" --cppl-trust-report \
        > "$out/memory-law.report" 2> "$out/memory-law.err" ||
        fail "a trusted memory law nothing rests on was refused under memory-safe ($standard)"
    expect_line "$out/memory-law.report" '^  claim: +Checked memory safety$'
    expect_line "$out/memory-law.report" '^  declared dependencies: +2$'
    expect_line "$out/memory-law.report" "^    the trusted law 'device_window' \\(.*memory_safety_trusted_laws\\.cpp:18\\), which admits a memory proposition, checked: "
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe-strict -c "$twin" -o "$out/memory-law-strict.o" \
        --cppl-emit-trust-report="$out/memory-law-strict.json" 2> "$out/memory-law.strict.err"; then
        fail "the strict policy admitted a trusted memory law ($standard)"
    fi
    [ -f "$out/memory-law-strict.o" ] && fail "a rejected compile wrote its object ($standard)"
    [ -f "$out/memory-law-strict.json" ] && fail "a rejected compile wrote a trust report ($standard)"
    expect_line "$out/memory-law.strict.err" "memory_safety_trusted_laws\\.cpp:18:13: error \\[policy\\]: memory-safe-strict profile: the trusted law 'device_window' \\(.*memory_safety_trusted_laws\\.cpp:18\\), which admits a memory proposition, is a program-specific memory-safety assumption, which the strict policy does not admit"
    refuse_line "$out/memory-law.strict.err" "'adding_zero'"
    expect_line "$out/memory-law.strict.err" 'the memory-safety claim of this compile is Rejected \(RFC 0031 MSP-038\): 0 of 0 runtime-bearing definitions refused'

    # An interface records the policy it was written under and what its
    # compile claimed; one written under the ordinary rules records neither.
    "$CPPL" "-std=$standard" -c "$FIXTURES/trusted_laws.cpp" -o "$out/laws.o" \
        --cppl-emit-interface="$out/laws.ordinary.cppli"
    refuse_line "$out/laws.ordinary.cppli" '^(profile|claim|scope|baseline|definition|assumes) '
    strict_interface="$out/laws.memory-safe-strict.cppli"
    expect_line "$strict_interface" '^profile memory-safe-strict$'
    expect_line "$strict_interface" '^claim checked$'
    expect_line "$strict_interface" '^scope modular$'
    expect_line "$strict_interface" '^baseline 1$'
    expect_line "$strict_interface" "^assumes trusted-law the%20trusted%20law%20'adding_zero'%20\\("
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -w -c "$FIXTURES/unsafe_boundary.cpp" \
        -o "$out/boundary-unit.o" --cppl-emit-interface="$out/boundary.cppli" ||
        fail "a declared boundary's interface was not written under memory-safe ($standard)"
    expect_line "$out/boundary.cppli" '^profile memory-safe$'
    expect_line "$out/boundary.cppli" '^claim unchecked$'
    expect_line "$out/boundary.cppli" '^definition [^ ]+ unchecked external read_cell$'

    # An imported interface is judged by the policy it records: one written
    # under a policy weaker than the one that governs is refused by name, and
    # one written under the same or a stronger one is a declared dependency.
    for written in ordinary memory-safe memory-safe-strict; do
        interface="$out/laws.$written.cppli"
        for profile in memory-safe memory-safe-strict; do
            stem="$out/importer.$written.$profile"
            if [ "$written" = ordinary ] || [ "$written:$profile" = memory-safe:memory-safe-strict ]; then
                if "$CPPL" "-std=$standard" "--cppl-profile=$profile" -c "$FIXTURES/no_runtime.cpp" -o "$stem.o" \
                    --cppl-import-interface="$interface" 2> "$stem.err"; then
                    fail "an interface written under $written was admitted under $profile ($standard)"
                fi
                [ -f "$stem.o" ] && fail "a rejected compile wrote its object ($standard)"
                expect_line "$stem.err" "^error \\[policy\\]: $profile profile: the verification interface '$(literal "$interface")' is refused: it was written under '$written', weaker than '$profile', the policy that governs this command, and no artifact weakens that policy"
            else
                "$CPPL" "-std=$standard" "--cppl-profile=$profile" -c "$FIXTURES/no_runtime.cpp" -o "$stem.o" \
                    --cppl-import-interface="$interface" --cppl-trust-report > "$stem.report" 2> "$stem.err" ||
                    fail "an interface written under $written was refused under $profile ($standard)"
                expect_line "$stem.report" '^  claim: +Checked memory safety$'
                expect_line "$stem.report" "^    the imported contract '$(literal "$interface")', checked: "
            fi
        done
    done

    # What the link closure cannot account for is refused: a link input, a
    # link option, an instrumentation option, a response file, and a command
    # that only links.
    : > "$out/arguments.rsp"
    for extra in "$out/runtime.o" -lm -Wl,-z,now -pg -fsanitize=address; do
        if "$CPPL" "-std=$standard" --cppl-profile=memory-safe "$FIXTURES/no_runtime.cpp" "$FIXTURES/unsafe_main.cpp" \
            "$extra" -o "$out/linked" 2> "$out/linked.err"; then
            fail "'$extra' was admitted under the profile ($standard)"
        fi
        expect_line "$out/linked.err" "error \\[unsupported-semantics\\]: memory-safe profile: '$(literal "$extra")' is refused: "
        expect_line "$out/linked.err" 'inputs or options refused$'
    done
    # A unit with no C++L in it is refused under the profile for a response
    # file, as one with C++L in it already is outside it.
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/no_runtime.cpp" "@$out/arguments.rsp" \
        -o "$out/response.o" 2> "$out/response.err"; then
        fail "a response file was admitted under the profile ($standard)"
    fi
    expect_line "$out/response.err" "'$(literal "@$out/arguments.rsp")' is refused: the arguments a response file holds are not the ones the runtime domain was analyzed with"
    # What the driver compiles with and the analysis does not read: the
    # environment variable by which the driver edits its arguments.
    if CCC_OVERRIDE_OPTIONS='+-fsanitize=address' "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c \
        "$FIXTURES/no_runtime.cpp" -o "$out/edited.o" 2> "$out/edited.err"; then
        fail "a compile whose arguments the environment edits was admitted under the profile ($standard)"
    fi
    expect_line "$out/edited.err" "the environment variable CCC_OVERRIDE_OPTIONS is refused: the Clang driver edits the arguments"
    # What a unit reads without its text: a forced include, for which Clang
    # may read a precompiled header, and a header compiled on its own.
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -include "$FIXTURES/system/defines.hpp" -c \
        "$FIXTURES/no_runtime.cpp" -o "$out/forced.o" 2> "$out/forced.err"; then
        fail "a forced include was admitted under the profile ($standard)"
    fi
    expect_line "$out/forced.err" "'-include' is refused: it has the compile read declarations from a precompiled header or a module"
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/system/defines.hpp" -o "$out/defines.pch" \
        2> "$out/header.err"; then
        fail "a header compiled on its own was admitted under the profile ($standard)"
    fi
    expect_line "$out/header.err" "defines\\.hpp' is refused: a header compiled on its own is a precompiled header"
    # A unit compiled in a language the profile does not read.
    if "$CPPL" --cppl-profile=memory-safe -x c -c "$FIXTURES/plain_value.cpp" -o "$out/plain.o" 2> "$out/plain.err"; then
        fail "a unit compiled as C was admitted under the profile ($standard)"
    fi
    expect_line "$out/plain.err" "plain_value\\.cpp' is refused: it is compiled as 'c', selected by '-x c', a language the profile does not read"
    # What the profile covers in a C++ unit it does not in an Objective-C++ one.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/covered_value.cpp" -o "$out/covered.o" ||
        fail "a covered definition was refused under the profile ($standard)"
    # MEM-058. A call is checked against its callee's own certificate in one
    # document; a caller of a function that is not covered is not covered.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/calls.cpp" -o "$out/calls.o" \
        2> "$out/calls.err" || fail "a chain of calls was refused under the profile ($standard)"
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/calls_uncovered.cpp" \
        -o "$out/uncovered.o" 2> "$out/uncovered.err"; then
        fail "a caller of a function that is not covered was admitted under the profile ($standard)"
    fi
    expect_line "$out/uncovered.err" "calls_uncovered.cpp:11:14: error \\[unsupported-semantics\\]: memory-safe profile: function 'scaled_once' is not covered: it calls 'scaled', which is not covered: "
    # MEM-056. An object `new` made, read and deleted is covered; deleted
    # twice, the body is refused and no object is written.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/dynamic_value.cpp" -o "$out/dynamic.o" \
        --cppl-trust-report > "$out/dynamic.report" 2> "$out/dynamic.err" ||
        fail "an object made by 'new' and deleted was refused under the profile ($standard)"
    expect_line "$out/dynamic.report" "^    checked: function dynamic_value "
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/dynamic_twice.cpp" \
        -o "$out/twice.o" 2> "$out/twice.err"; then
        fail "an object deleted twice was admitted under the profile ($standard)"
    fi
    [ ! -e "$out/twice.o" ] || fail "a unit deleting an object twice wrote an object ($standard)"
    expect_line "$out/twice.err" "dynamic_twice.cpp:6:19: error \\[unsupported-semantics\\]: "
    # RFC 0031 section 10. A read through a pointer to an object whose block
    # has ended, or whose storage was deleted, names where the storage went.
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/released_access.cpp" \
        -o "$out/released.o" 2> "$out/released.err"; then
        fail "a read of released storage was admitted under the profile ($standard)"
    fi
    [ ! -e "$out/released.o" ] || fail "a unit reading released storage wrote an object ($standard)"
    expect_line "$out/released.err" "released_access.cpp:11:5: error .*'scoped' is not covered: .*the access at [^ ]*released_access.cpp:17:12 designates storage released at [^ ]*released_access.cpp:13:5"
    expect_line "$out/released.err" "released_access.cpp:20:5: error .*'deleted' is not covered: .*the access at [^ ]*released_access.cpp:23:12 designates storage released at [^ ]*released_access.cpp:22:5"
    # MEM-057. A local array read and written within its bounds is covered;
    # read past its end, the body is refused and no object is written.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/arrays.cpp" -o "$out/arrays.o" \
        --cppl-trust-report > "$out/arrays.report" 2> "$out/arrays.err" ||
        fail "a local array within its bounds was refused under the profile ($standard)"
    expect_line "$out/arrays.report" "^    checked: function arrays "
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/arrays_beyond.cpp" \
        -o "$out/beyond.o" 2> "$out/beyond.err"; then
        fail "a read past the end of an array was admitted under the profile ($standard)"
    fi
    [ ! -e "$out/beyond.o" ] || fail "a unit reading past the end of an array wrote an object ($standard)"
    expect_line "$out/beyond.err" "arrays_beyond.cpp:6:19: error \\[unsupported-semantics\\]: "
    # In a function that is not verified the resource checker decides: the
    # bound the read past the end owes is refused, and no object is written.
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/arrays_past_end.cpp" \
        -o "$out/past_end.o" 2> "$out/past_end.err"; then
        fail "a read past the end of an array in a plain function was admitted under the profile ($standard)"
    fi
    [ ! -e "$out/past_end.o" ] || fail "a unit reading past the end of an array wrote an object ($standard)"
    expect_line "$out/past_end.err" "arrays_past_end.cpp:12:10: error .*'arrays_past_end' is not covered: the logical kernel refused resource obligation"
    # MEM-055, MEM-057. The address of an element and the address a
    # reference binds to are covered; the address of the element one past
    # the end owes an element that is not there, and is refused.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/address_designated.cpp" \
        -o "$out/address.o" --cppl-trust-report > "$out/address.report" 2> "$out/address.err" ||
        fail "the address of a designated object was refused under the profile ($standard)"
    expect_line "$out/address.report" "^    checked: function address_designated "
    expect_line "$out/address.report" "^    checked: function address_referenced "
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/address_past_end.cpp" \
        -o "$out/address_past.o" 2> "$out/address_past.err"; then
        fail "the address of the element one past the end was admitted under the profile ($standard)"
    fi
    [ ! -e "$out/address_past.o" ] || fail "a unit taking the address one past the end wrote an object ($standard)"
    expect_line "$out/address_past.err" "address_past_end.cpp:12:10: error .*'address_past_end' is not covered: the logical kernel refused resource obligation"
    # MEM-056. An allocation function a header defines is refused by name.
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -isystem "$FIXTURES/system" -c \
        "$FIXTURES/dynamic_replaced.cpp" -o "$out/replaced.o" 2> "$out/replaced.err"; then
        fail "a 'new' under a replaced allocation function was admitted under the profile ($standard)"
    fi
    [ ! -e "$out/replaced.o" ] || fail "a unit replacing an allocation function wrote an object ($standard)"
    expect_line "$out/replaced.err" "dynamic_replaced.cpp:15:10: error .*'dynamic_replaced' is not covered: .*declares an allocation or deallocation function of its own .*MEM-056"
    # MEM-056. In a plain function the resource checker refuses an object
    # deleted twice and a read after delete; no object is written.
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/dynamic_released.cpp" \
        -o "$out/released_dynamic.o" 2> "$out/released_dynamic.err"; then
        fail "a plain function deleting twice was admitted under the profile ($standard)"
    fi
    [ ! -e "$out/released_dynamic.o" ] || fail "a unit deleting twice wrote an object ($standard)"
    expect_line "$out/released_dynamic.err" "dynamic_released.cpp:14:6: error .*'deleted_twice' is not covered: resource certificate production refused: .*MEM-013"
    expect_line "$out/released_dynamic.err" "dynamic_released.cpp:21:10: error .*'read_after_delete' is not covered: resource certificate production refused: .*MEM-013"
    refuse_line "$out/released_dynamic.err" "'kept' is not covered"
    # MEM-052. A function reserved to the implementation, defined or called,
    # is refused by name; one of a namespace of the program's is not.
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/reserved_names.cpp" \
        -o "$out/reserved.o" 2> "$out/reserved.err"; then
        fail "a function reserved to the implementation was admitted under the profile ($standard)"
    fi
    [ ! -e "$out/reserved.o" ] || fail "a unit defining a reserved function wrote an object ($standard)"
    expect_line "$out/reserved.err" "reserved_names.cpp:12:17: error .*'exit' is not covered: a function reserved to the implementation .*C language linkage"
    expect_line "$out/reserved.err" "reserved_names.cpp:14:10: error .*'continues' is not covered: a call of 'exit', a function reserved to the implementation"
    expect_line "$out/reserved.err" "reserved_names.cpp:21:10: error .*'std::clamp_one' is not covered: .*namespace 'std', which is reserved"
    refuse_line "$out/reserved.err" "'own::exit' is not covered|'stays' is not covered|'kept' is not covered"
    expect_line "$out/reserved.err" "3 of 6 runtime-bearing definitions refused"
    # MEM-058. A function the checker refuses is named with its own reason,
    # its callers as depending on it, and nothing else in the unit is refused.
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/calls_isolated.cpp" \
        -o "$out/isolated.o" 2> "$out/isolated.err"; then
        fail "a unit with a function deleting twice was admitted under the profile ($standard)"
    fi
    [ ! -e "$out/isolated.o" ] || fail "a unit with a refused function wrote an object ($standard)"
    expect_line "$out/isolated.err" "calls_isolated.cpp:12:6: error .*'twice' is not covered: resource certificate production refused: .*MEM-013"
    expect_line "$out/isolated.err" "calls_isolated.cpp:19:6: error .*'caller' is not covered: it calls 'twice', which is not covered: "
    expect_line "$out/isolated.err" "calls_isolated.cpp:24:6: error .*'top' is not covered: it calls 'caller', which is not covered: "
    refuse_line "$out/isolated.err" "'unrelated' is not covered|'alone' is not covered|'kept' is not covered"
    expect_line "$out/isolated.err" "3 of 6 runtime-bearing definitions refused"
    # MEM-059. Pointer parameters are covered against the summary each
    # verified contract states, and callers against their callees'; callers
    # holding nothing a contract requires are refused by the checker, and a
    # contract the profile derives no summary of is refused by name.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/pointer_contracts.cpp" -o "$out/pointers.o" \
        --cppl-trust-report > "$out/pointers.report" 2> "$out/pointers.err" ||
        fail "pointer parameters with resource contracts were refused under the profile ($standard)"
    expect_line "$out/pointers.report" '^  claim: +Conditional memory safety$'
    expect_line "$out/pointers.report" '^  runtime-bearing definitions: 7 \(7 checked, 0 conditional, 0 unchecked, 0 rejected\)$'
    for function in get put maybe forward local_passed pointer_passed none_passed; do
        expect_line "$out/pointers.report" "^    checked: function $function "
        expect_line "$out/pointers.report" "^    $function, whose memory safety holds only for callers that meet its entry contract\$"
    done
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/pointer_callers.cpp" \
        -o "$out/pointer_callers.o" 2> "$out/pointer_callers.err"; then
        fail "callers holding nothing a contract requires were admitted under the profile ($standard)"
    fi
    [ ! -e "$out/pointer_callers.o" ] || fail "a unit with refused callers wrote an object ($standard)"
    held="resource certificate production refused: MEM-019: the caller does not hold a chunk the callee requires"
    expect_line "$out/pointer_callers.err" "pointer_callers.cpp:39:10: error \\[unsupported-semantics\\]: memory-safe profile: function 'ended' is not covered: $held"
    expect_line "$out/pointer_callers.err" "pointer_callers.cpp:49:10: error \\[unsupported-semantics\\]: memory-safe profile: function 'released' is not covered: $held"
    expect_line "$out/pointer_callers.err" "pointer_callers.cpp:56:10: error \\[unsupported-semantics\\]: memory-safe profile: function 'twice' is not covered: $held"
    expect_line "$out/pointer_callers.err" "pointer_callers.cpp:64:10: error \\[unsupported-semantics\\]: memory-safe profile: function 'read_after' is not covered: resource certificate production refused: .*MEM-011: .*a read needs initialized objects at the version it reads"
    expect_line "$out/pointer_callers.err" "pointer_callers.cpp:71:10: error \\[unsupported-semantics\\]: memory-safe profile: function 'consumed' is not covered: resource certificate production refused: MEM-019: a return does not leave exactly its contract's outcome"
    expect_line "$out/pointer_callers.err" '5 of 9 runtime-bearing definitions refused'
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/pointer_contracts_unmodeled.cpp" \
        -o "$out/unmodeled.o" 2> "$out/unmodeled.err"; then
        fail "contracts the profile derives no summary of were admitted under the profile ($standard)"
    fi
    expect_line "$out/unmodeled.err" "pointer_contracts_unmodeled.cpp:8:19: error .*'swap_in' is not covered: its resource contract is not modeled: 'writable' states more than the whole of an object other clauses already state; .*\\(SPEC\\.md MEM-029\\)"
    expect_line "$out/unmodeled.err" "pointer_contracts_unmodeled.cpp:17:19: error .*'first_of' is not covered: its resource contract is not modeled: its contract states a sized 'readable\\(p, n\\)' or 'writable\\(p, n\\)', which the resource program does not model yet \\(SPEC\\.md MEM-059\\)"
    expect_line "$out/unmodeled.err" "pointer_contracts_unmodeled.cpp:24:10: error .*'plain' is not covered: parameter 'p' is a value of type 'unsigned int \\*', which the resource program does not model yet \\(SPEC\\.md MEM-052\\)"
    # The verification refuses these bodies before the profile is consulted.
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/pointer_bodies.cpp" \
        -o "$out/bodies.o" 2> "$out/bodies.err"; then
        fail "accesses no contract allows were admitted under the profile ($standard)"
    fi
    expect_line "$out/bodies.err" "pointer_bodies.cpp:15:15: error .*writing through 'p' requires 'writable\\(p\\)', which was not established"
    expect_line "$out/bodies.err" "pointer_bodies.cpp:21:19: error .*reading 'q' requires 'readable\\(q\\)', which was not established"
    expect_line "$out/bodies.err" "pointer_bodies.cpp:28:19: error .*reading 'p' requires 'readable\\(p\\)', which the contract states only where 'p' is not null"
    expect_line "$out/bodies.err" "pointer_bodies.cpp:38:5: error .*calling 'put' requires 'writable\\(p\\)', which is not established"
    # MSP-044. In an executable whose callers are all checked, a function
    # with a resource contract is covered and the claim is closed and
    # Checked; one an unsafe function may call rests on it.
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe "$FIXTURES/pointer_program.cpp" -o "$out/pointer_program" \
        --cppl-trust-report > "$out/pointer_program.report" 2> "$out/pointer_program.err" ||
        fail "an executable passing pointers to its checked callees was refused ($standard)"
    expect_line "$out/pointer_program.report" '^  claim: +Checked memory safety$'
    expect_line "$out/pointer_program.report" '^  closed: +yes$'
    expect_line "$out/pointer_program.report" '^  open entry points: +0$'
    expect_line "$out/pointer_program.report" '^    checked: function get '
    expect_line "$out/pointer_program.report" '^    checked: function main '
    "$out/pointer_program"
    "$CPPL" "-std=$standard" --cppl-profile=memory-safe "$FIXTURES/pointer_program_unsafe.cpp" \
        -o "$out/pointer_unsafe" --cppl-trust-report > "$out/pointer_unsafe.report" 2> "$out/pointer_unsafe.err" ||
        fail "an executable with an unsafe caller was refused under memory-safe ($standard)"
    expect_line "$out/pointer_unsafe.report" '^  claim: +Unchecked$'
    expect_line "$out/pointer_unsafe.report" "^    conditional: function get \\(.*pointer_program_unsafe.cpp:7:19\\), it rests on the unsafe function 'outside'"
    refuse_line "$out/pointer_unsafe.report" '^    checked: function get '
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe-strict "$FIXTURES/pointer_program_unsafe.cpp" \
        -o "$out/pointer_strict" 2> "$out/pointer_strict.err"; then
        fail "an executable with an unsafe caller was admitted under memory-safe-strict ($standard)"
    fi
    expect_line "$out/pointer_strict.err" "pointer_program_unsafe.cpp:7:19: error \\[policy\\]: memory-safe-strict profile: function 'get' is refused: it rests on the unsafe function 'outside'"
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -x objective-c++ -c "$FIXTURES/covered_value.cpp" \
        -o "$out/objective.o" 2> "$out/objective.err"; then
        fail "an Objective-C++ definition was admitted under the profile ($standard)"
    fi
    [ ! -e "$out/objective.o" ] || fail "a refused Objective-C++ unit wrote an object ($standard)"
    expect_line "$out/objective.err" "covered_value.cpp:4:19: error \\[unsupported-semantics\\]: memory-safe profile: function 'covered_value' is not covered: its runtime operations are not modeled"
    # A configuration file the driver reads may add any option.
    printf '%s\n' -O1 > "$out/extra.cfg"
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe "--config=$out/extra.cfg" -c "$FIXTURES/no_runtime.cpp" \
        -o "$out/configured.o" 2> "$out/configured.err"; then
        fail "a configuration file was admitted under the profile ($standard)"
    fi
    expect_line "$out/configured.err" "the configuration file '.*extra\\.cfg' is refused: the Clang driver reads options from it"
    if "$CPPL" --cppl-profile=memory-safe "$out/no_runtime.o" -o "$out/linked" 2> "$out/link-only.err"; then
        fail "a command that only links was admitted under the profile ($standard)"
    fi
    expect_line "$out/link-only.err" "'$(literal "$out/no_runtime.o")' is refused: it is linked into the program"

    # The profile's words are ordinary names, and a definition is refused by
    # the name it has.
    "$CPPL" "-std=$standard" -c "$FIXTURES/contextual_names.cpp" -o "$out/names.o" 2> "$out/names.err" ||
        fail "the profile's words as names do not compile outside the profile ($standard)"
    [ -s "$out/names.err" ] && fail "the profile's words as names drew a diagnostic ($standard)"
    if "$CPPL" "-std=$standard" --cppl-profile=memory-safe -c "$FIXTURES/contextual_names.cpp" -o "$out/names.o" \
        2> "$out/names.err"; then
        fail "a function definition was admitted under the profile ($standard)"
    fi
    expect_line "$out/names.err" "contextual_names.cpp:13:5: error \\[unsupported-semantics\\]: memory-safe profile: function 'memory' is not covered"
    expect_line "$out/names.err" '1 of 1 runtime-bearing definitions refused'
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run check_standard "$standard"
done
cases_end

# Only the two profiles are named, and only with the `--cppl-` spelling.
for option in --cppl-profile=ordinary --cppl-profile= --cppl-profile=Memory-Safe --cppl-profile; do
    if "$CPPL" "$option" -c "$FIXTURES/no_runtime.cpp" -o "$run/unknown.o" 2> "$run/unknown.err"; then
        fail "'$option' was accepted"
    fi
    expect_line "$run/unknown.err" '^cppl: error: '
done

# A command that hands its arguments to Clang unread, or compiles nothing,
# never silently drops the profile.
for passthrough in -v -E --version; do
    if "$CPPL" --cppl-profile=memory-safe "$passthrough" -c "$FIXTURES/no_runtime.cpp" -o "$run/passthrough.o" \
        > /dev/null 2> "$run/passthrough.err"; then
        fail "'$passthrough' dropped the profile"
    fi
    expect_line "$run/passthrough.err" "^cppl: error: '--cppl-profile=memory-safe' decides a memory-safety claim about what a command compiles"
done

# Clang's own `--profile` is Clang's: it reaches the Clang driver, which
# reports on it, under the profile and outside it alike.
for profile in "" --cppl-profile=memory-safe; do
    # shellcheck disable=SC2086
    if "$CPPL" $profile --profile -c "$FIXTURES/no_runtime.cpp" -o "$run/clang-profile.o" 2> "$run/clang-profile.err"; then
        refuse_line "$run/clang-profile.err" '^cppl: error: '
    else
        expect_line "$run/clang-profile.err" "^clang.*'--profile'"
    fi
done

# `cppl prove` states the claim.
"$CPPL" prove -std=c++20 --cppl-profile=memory-safe "$FIXTURES/unsafe_boundary.cpp" > "$run/prove.out" 2> /dev/null
expect_line "$run/prove.out" '^memory safety \(memory-safe\): Unchecked$'
