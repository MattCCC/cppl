#!/usr/bin/env bash
# The `cppl` commands (docs/DEVELOPER_GUIDE.md 18.4): `build` is the compile
# `cppl` runs without one; `check`, `prove` and `explain` verify through the
# same pipeline and write nothing; `prove` reports every obligation's status and
# `explain` takes apart the ones that are not proven. A report is a copy of the
# kernel's verdicts: nothing in it says PROVEN where the compile would not, and
# a counterexample changes no status (SPEC.md CEX-001, CEX-002).
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/cli-commands.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

# expect <status> <name> <arguments...>: runs cppl with the arguments, its
# output in <name>.out and <name>.err, and checks its exit status.
expect() {
    local wanted="$1" name="$2"
    shift 2
    local status=0
    "$CPPL" "$@" > "$name.out" 2> "$name.err" || status=$?
    if [ "$wanted" = 0 ] && [ "$status" -ne 0 ]; then
        cat "$name.err" >&2
        fail "$name: exited $status, not 0"
    fi
    if [ "$wanted" != 0 ] && [ "$status" -eq 0 ]; then
        cat "$name.out" >&2
        fail "$name: succeeded"
    fi
}

# same <name> <file>: the expected text of <name>'s output, exactly.
same() {
    if ! diff -u "$2" "$1.out" > "$1.diff"; then
        cat "$1.diff" >&2
        fail "$1: the output is not the one expected"
    fi
}

# unresolved_id <name>: the identity the diagnostic in <name>.err gives its one
# unresolved obligation, which every report must name it by.
unresolved_id() {
    local id
    id=$(sed -n 's/.*note: obligation \([0-9a-f]\{16\}\), status UNRESOLVED$/\1/p' "$1.err")
    [ "$(printf '%s\n' "$id" | grep -c .)" = 1 ] || fail "$1: not exactly one unresolved obligation"
    printf '%s' "$id"
}

identity="$FIXTURES/identity_law.cpp"
false_law="$FIXTURES/false_law.cpp"
division="$FIXTURES/negative/arith_division_by_zero.cpp"

# --- build: the compile `cppl` runs without a command ------------------------
expect 0 plain -std=c++20 "$identity" -o plain.bin
expect 0 build build -std=c++20 "$identity" -o build.bin
cmp -s plain.bin build.bin || fail "'cppl build' produced another program than 'cppl'"
[ "$(./build.bin)" = 41 ] || fail "the program 'cppl build' produced does not run"
expect 1 build_false build -std=c++20 "$false_law" -o build_false.bin
[ ! -e build_false.bin ] || fail "'cppl build' produced a program for a false law"
grep -q "error \[kernel-rejection\]: law 'add_one_changes_nothing' is not proven" build_false.err ||
    fail "'cppl build' did not refuse the false law"

# The identities the reports below must use: a refused obligation's from its
# diagnostic, a proven one's from the JSON trust report, whose content identity
# it is the first 16 digits of.
false_id=$(unresolved_id build_false)
expect 1 division_compile -std=c++20 -fsyntax-only "$division"
division_id=$(unresolved_id division_compile)
expect 0 identity_report -std=c++20 -fsyntax-only --cppl-emit-trust-report=identity.json "$identity"
identity_id=$(sed -n 's/.*"identity": "\([0-9a-f]\{16\}\)[0-9a-f]*",$/\1/p' identity.json)
[ "$(printf '%s\n' "$identity_id" | grep -c .)" = 1 ] || fail "the trust report does not name one proven claim"

# --- check: verify, and write nothing ----------------------------------------
expect 0 check check -std=c++20 -Werror "$identity" -c -o check.o -MD -MF check.d -lm -Wl,--as-needed
[ ! -s check.out ] || fail "'cppl check' printed a report"
for written in check.o check.d identity_law.d identity_law.o a.out; do
    [ ! -e "$written" ] || fail "'cppl check' wrote $written"
done
expect 1 check_false check -std=c++20 "$false_law" -o check_false.bin
[ ! -e check_false.bin ] || fail "'cppl check' wrote a program"
grep -q "note: counterexample: the goal is false when x = 0" check_false.err ||
    fail "'cppl check' did not report the counterexample"
# Ordinary C++ is checked by Clang as the build would compile it.
printf 'int main() { return undeclared; }\n' > ordinary_error.cpp
expect 1 check_cpp check ordinary_error.cpp
grep -q "use of undeclared identifier 'undeclared'" check_cpp.err || fail "'cppl check' did not have Clang check C++"
expect 0 check_hello check -std=c++20 "$FIXTURES/hello.cpp"

# --- prove: every obligation's status -----------------------------------------
expect 0 prove prove -std=c++20 "$identity" -o prove.bin
[ ! -e prove.bin ] || fail "'cppl prove' wrote a program"
cat > prove.expected <<EOF
$identity:7:5: PROVEN law proposition 'identity_returns_input' [obligation $identity_id]: definitional-equality
1 obligation: 1 PROVEN, 0 TRUSTED, 0 UNRESOLVED
EOF
same prove prove.expected

# Every unit is verified and reported, the failing one too, and the command
# fails.
expect 1 prove_both prove -std=c++20 "$false_law" "$identity"
cat > prove_both.expected <<EOF
$false_law:8:5: UNRESOLVED law proposition 'add_one_changes_nothing' [obligation $false_id]: reflexivity requires definitionally equal terms, but add_one(#0) reduces to add_wrap(#0, 1) while #0 reduces to #0
$identity:7:5: PROVEN law proposition 'identity_returns_input' [obligation $identity_id]: definitional-equality
2 obligations: 1 PROVEN, 0 TRUSTED, 1 UNRESOLVED
EOF
same prove_both prove_both.expected

# A trusted law is TRUSTED, and what rests on it says so.
expect 0 prove_trusted prove -std=c++20 "$FIXTURES/trust_closure.cpp"
grep -q ": TRUSTED law proposition 'sensor_identity' \[obligation [0-9a-f]\{16\}\]: explicit trusted assumption$" \
    prove_trusted.out || fail "'cppl prove' did not report a trusted law"
grep -q ": PROVEN .*, relative to trusted law sensor_identity" prove_trusted.out ||
    fail "'cppl prove' did not say what a claim rests on"
grep -Eq "^[0-9]+ obligations: [0-9]+ PROVEN, [1-9][0-9]* TRUSTED, 0 UNRESOLVED$" prove_trusted.out ||
    fail "'cppl prove' did not count the trusted laws"

# --- explain: the obligations not proven, taken apart -------------------------
expect 1 explain explain -std=c++20 "$false_law"
cat > explain.expected <<EOF
obligation $false_id: UNRESOLVED
  claim:          law proposition 'add_one_changes_nothing'
  at:             $false_law:8:5
  for all:        x: u32 (#0)
  hypotheses:     none
  goal:           Eq<u32>(def#0(#0), #0)
  to prove:       add_one(x) == x
  why:            reflexivity requires definitionally equal terms, but add_one(#0) reduces to add_wrap(#0, 1) while #0 reduces to #0
  counterexample: the goal is false when x = 0
EOF
same explain explain.expected

# Hypotheses are the premises the goal is stated under, each binder named, and
# the goal is stated again as its author would write it.
expect 1 explain_division explain -std=c++20 "$division"
cat > explain_division.expected <<EOF
obligation $division_id: UNRESOLVED
  claim:          operation has defined behavior 'divided_by_nonnegative'
  at:             $division:7:12
  for all:        x: i32 (#1)
  for all:        y: i32 (#0)
  hypothesis 1:   Eq<u1>(ge:i32(#0, 0:i32), 1:u1)
  goal:           Eq<u1>(eq:i32(#0, 0:i32), 0:u1)
  assuming:       y >= 0
  to prove:       y != 0
  context:        division by zero: the divisor 'y' of 'x / y' ('int') is not shown to be nonzero
  context:        C++ leaves '/' and '%' by zero undefined, so every evaluation owes a nonzero divisor (SPEC.md ARITH-007, DEFINEDBEHAVIOR-002)
  why:            reflexivity requires definitionally equal terms, but eq(#0, 0) reduces to eq(#0, 0) while 0 reduces to 0
  counterexample: the goal is false when x = 0, y = 0
EOF
same explain_division explain_division.expected

# One obligation by its identity, whatever its status.
expect 0 explain_proven explain -std=c++20 --cppl-obligation=$identity_id "$identity"
cat > explain_proven.expected <<EOF
obligation $identity_id: PROVEN
  claim:          law proposition 'identity_returns_input'
  at:             $identity:7:5
  for all:        x: i32 (#0)
  hypotheses:     none
  goal:           Eq<i32>(def#0(#0), #0)
  to prove:       identity(x) == x
  proven by:      definitional-equality
EOF
same explain_proven explain_proven.expected
expect 1 explain_one explain -std=c++20 "--cppl-obligation=$false_id" "$false_law"
same explain_one explain.expected

expect 0 explain_nothing explain -std=c++20 "$identity"
printf 'nothing to explain: 1 obligation was verified, and none is unproven\n' > explain_nothing.expected
same explain_nothing explain_nothing.expected

# --- trust-report: what the results rest on -------------------------------------
# The command prints the report the option of the same name prints beside a
# compile, and as JSON the document `--cppl-emit-trust-report` writes.
closure="$FIXTURES/trust_closure.cpp"
expect 0 trust_option -std=c++20 -fsyntax-only --cppl-trust-report --cppl-emit-trust-report=closure.json "$closure"
expect 0 trust trust-report -std=c++20 -c -o trust.o "$closure"
[ ! -e trust.o ] || fail "'cppl trust-report' wrote an object"
same trust trust_option.out
expect 0 trust_json trust-report -std=c++20 -fsyntax-only --cppl-json "$closure"
same trust_json closure.json
# A claim that rests on a trusted law is never listed as resting on nothing.
grep -q "rests on sensor_identity" trust.out || fail "'cppl trust-report' does not name what a claim rests on"

# What does not verify has no report, in either form, whatever else verified.
for form in "" --cppl-json; do
    expect 1 trust_false trust-report -std=c++20 ${form:+"$form"} "$identity" "$false_law"
    [ ! -s trust_false.out ] || fail "'cppl trust-report $form' reported a compile that does not verify"
    grep -qxF "cppl: error: no trust report: what this command was given does not verify and compile" \
        trust_false.err || fail "'cppl trust-report $form' did not say why there is no report"
done
# Nor has C++ that Clang refuses.
expect 1 trust_cpp trust-report ordinary_error.cpp
[ ! -s trust_cpp.out ] || fail "'cppl trust-report' reported C++ that Clang refuses"

# --- what the commands refuse --------------------------------------------------
refused() {
    local name="$1" message="$2"
    shift 2
    expect 1 "$name" "$@"
    grep -qxF "cppl: error: $message" "$name.err" || {
        cat "$name.err" >&2
        fail "$name: not refused with '$message'"
    }
}
refused unknown_obligation "no obligation '0123456789abcdef' was verified by this command" \
    explain -std=c++20 --cppl-obligation=0123456789abcdef "$identity"
refused malformed_obligation \
    "'--cppl-obligation=' names no obligation: an obligation is named by the 16 hexadecimal digits its diagnostic gives" \
    explain --cppl-obligation=E4F77807CDCF84FD "$identity"
refused obligation_without_explain "'--cppl-obligation' names the obligation 'cppl explain' explains, and this command is 'cppl prove'" \
    prove "--cppl-obligation=$false_id" "$identity"
refused obligation_in_a_build "'--cppl-obligation' names the obligation 'cppl explain' explains, and this command is 'cppl build'" \
    "--cppl-obligation=$false_id" "$identity"
refused check_interface "'cppl check' writes nothing, and '--cppl-emit-interface' names a file to write" \
    check --cppl-emit-interface=identity.cppli "$identity"
refused prove_report "'cppl prove' writes nothing, and '--cppl-emit-trust-report' names a file to write" \
    prove --cppl-emit-trust-report=report.json "$identity"
refused explain_projection "'cppl explain' writes nothing, and '--cppl-emit-projection' names a file to write" \
    explain --cppl-emit-projection=projection.cpp "$identity"
refused check_evidence "'cppl check' writes nothing, and '--cppl-emit-evidence' names a file to write" \
    check --cppl-emit-evidence=identity.evidence "$identity"
refused trust_report_file "'cppl trust-report' writes nothing, and '--cppl-emit-trust-report' names a file to write" \
    trust-report --cppl-emit-trust-report=report.json "$identity"
refused check_preprocess "'cppl check' verifies translation units, and this command compiles none" \
    check -E "$identity"
refused check_nothing "'cppl check' verifies translation units, and this command compiles none" check
for written in identity.cppli report.json projection.cpp identity.evidence; do
    [ ! -e "$written" ] || fail "a refused command wrote $written"
done

# Only the first argument names a command: an input of the same name later
# on the command line is an input, as it is to Clang.
expect 1 word_later -std=c++20 "$identity" check -o word_later.bin
grep -q "check" word_later.err || fail "a later 'check' was not read as an input"

# No report ever calls an unproven obligation PROVEN.
if grep -q "PROVEN" explain.out check_false.err prove_both.err; then
    fail "an unproven obligation was described as proven"
fi

echo "build, check, prove and explain verify through one pipeline and report the kernel's verdicts"
