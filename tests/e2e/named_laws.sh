#!/usr/bin/env bash
# SPEC: LAW-003, PROOFSRC-005, TRUSTED-002, TRUSTED-006, TRUSTED-009
#
# Ordinary laws named as evidence. Every claim built on one lists the trusted law
# it rests on, through however many laws and proofs it reaches it, names the law
# among what its proof uses, and is refused where nothing proves the law.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"

# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/named-laws.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# section <first line> <text>: the lines of the report's section <first line>
# begins, up to the next one.
section() {
    awk -v start="$1" 'index($0, start) == 1 { inside = 1; next } /^[^ ]/ { inside = 0 } inside' "$2"
}

# uses <document> <subject>: what the claim's proof uses, one "kind name" a line.
uses() {
    awk -v subject="$2" '
        /^  "claims": \[$/ { inside = 1; next }
        inside && /^  \]/ { inside = 0 }
        inside && /^      "subject": / { current = $0; sub(/^      "subject": "/, "", current); sub(/",$/, "", current) }
        inside && current == subject && /^      "proof_dependencies": \[$/ { deps = 1; next }
        deps && /^      \]/ { deps = 0 }
        deps && /^          "kind": / { kind = $2; gsub(/[",]/, "", kind) }
        deps && /^          "name": / { name = $2; gsub(/[",]/, "", name); print kind, name }
    ' "$1"
}

in_standard() {
    local standard="$1" work="$run/$1" claim
    mkdir "$work"
    "$CPPL" "-std=$standard" "$FIXTURES/named_laws.cpp" -o "$work/program" --cppl-trust-report \
        "--cppl-emit-trust-report=$work/report.json" "--cppl-emit-evidence=$work/evidence" \
        "--cppl-emit-projection=$work/runtime.cpp" > "$work/report"
    [ "$("$work/program")" = 7 ] || fail "the program does not print 7 ($standard)"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$work/runtime.cpp" -o "$work/erased"
    [ "$("$work/erased")" = 7 ] || fail "the erased program does not print 7 ($standard)"

    section 'Trust-dependent claims:' "$work/report" | sed -nE 's/^  ([a-z].*) \(.*named_laws\.cpp:[0-9]+\).*$/\1/p' \
        > "$work/dependent"
    section 'Assumption-free claims:' "$work/report" | sed -nE 's/^  ([a-z].*) \(.*named_laws\.cpp:[0-9]+\).*$/\1/p' \
        > "$work/free"
    for claim in 'law reads_seven' 'proof seven_here' 'proof seven_at_five of a law instance' \
        'proof anything_at_three' 'proof three_is_seven' 'contract of never_nine'; do
        grep -Fxq "$claim" "$work/dependent" ||
            { cat "$work/report" >&2; fail "'$claim' is not reported as resting on a trusted law ($standard)"; }
    done
    for claim in 'law padding_keeps' 'law after_three' 'proof kept_here' 'proof kept_twice' \
        'proof after_three_applied'; do
        grep -Fxq "$claim" "$work/free" ||
            { cat "$work/report" >&2; fail "'$claim' is not reported as assumption-free ($standard)"; }
    done
    # One line for each dependent claim names the one trusted law there is.
    [ "$(section 'Trust-dependent claims:' "$work/report" | grep -c 'rests on calibrated ')" = \
        "$(wc -l < "$work/dependent" | tr -d ' ')" ] || fail "a claim does not name 'calibrated' ($standard)"

    [ "$(uses "$work/report.json" kept_here)" = 'law padding_keeps' ] ||
        fail "'kept_here' does not name the law it uses ($standard)"
    [ "$(uses "$work/report.json" seven_at_five)" = 'law reads_seven' ] ||
        fail "'seven_at_five' does not name the law it uses ($standard)"
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run in_standard "$standard"
done
cases_end

echo 'laws named as evidence carry what they rest on into every claim built on them'
