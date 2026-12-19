#!/usr/bin/env bash
set -euo pipefail
checker=$1
cd "$2"
work=$3
"$checker" check
"$checker" assign --dry-run | grep -Fx 'no unlabelled normative statements found'
"$checker" extract SPECEXPR-007 > "$work/extract"
grep -F 'Where `P` fails' "$work/extract"
if grep -F '[SPECEXPR-008]' "$work/extract"; then exit 1; fi

mkdir -p "$work/docs" "$work/clang" "$work/tests"
spec="$work/docs/SPEC.md"
grammar="$work/docs/GRAMMAR.md"
check() { "$checker" --repo="$work" --spec="$spec" "$@"; }
reject() {
    if check check > "$work/log" 2>&1; then
        echo "accepted invalid specification ($1)" >&2
        exit 1
    fi
    grep -F "$1" "$work/log"
}

# A family sharing an annex and one with no hard-coded mapping both count.
printf '[BIND-001] First.\n[EXTRA-001] Second.\n' > "$spec"
printf 'BIND-001\n' > "$work/clang/use.cpp"
printf 'EXTRA-001\n' > "$work/tests/example.sh"
check check
check report --all > "$work/report"
grep -E '^BIND-001 +1 +0$' "$work/report"
grep -E '^EXTRA-001 +0 +1$' "$work/report"

bad=$(printf '%s-%s' BIND 999)
printf 'See %s.\n' "$bad" > "$grammar"
reject "orphan citation $bad"
printf 'BIND-001\n' > "$grammar"
printf '\nSee [%s].\n' "$bad" >> "$spec"
reject "orphan citation $bad"
printf '[BIND-001] First.\n[BIND-001] Duplicate.\n' > "$spec"
reject 'duplicate rule id BIND-001'
printf '# Empty\n' > "$spec"
reject 'no rule IDs'
