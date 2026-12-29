#!/usr/bin/env bash
# SPEC: CLASS-044, CLASS-020, EXCEPT-001
# RFC 0076; AGENTS.md 11, 16, 23
#
# A guard: a class that holds references and writes through them where its
# local's lifetime ends.
#
# A class whose every member is a reference to one integer or `bool` is bound
# by its constructor to variables of the block that declares a local of it.
# Its destructor's contract speaks of each variable through the member, and
# the declaring body supposes it wherever the destructor runs: at the end of
# the block, at a `return` once the returned value is taken, at a `break` out
# of a `switch`, and while an exception passes, the local declared last first.
# In every supported standard each contract is proven with nothing unresolved,
# and the program runs as written. The refused twins are in
# `negative/bound_members.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bound-members.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/bound_members.cpp" -o "$run/bound_$standard" \
        --cppl-trust-report > "$run/bound_$standard.report"
    for line in 'Function contracts proven: +25' ' +partial correctness only: +0' 'Call preconditions proven: +4' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/bound_$standard.report"; then
            echo "bound_members ($standard) does not report '$line'" >&2
            cat "$run/bound_$standard.report" >&2
            exit 1
        fi
    done
    for claim in 'Reset::Reset' 'Reset::~Reset' 'Raise::Raise' 'Raise::~Raise' 'Both::Both' 'Both::~Both' at_block_end \
        taken_first while_unwinding call_throws cleared early inner_first outer_last twice through_reference element \
        member_read member_written both in_handler in_branch by_value; do
        grep -q "contract of $claim (" "$run/bound_$standard.report"
    done
    output=$("$run/bound_$standard")
    expected=$(printf '0 1 0 0 0 0 5 0 0\n0 2 5 0 2 1 3 1 0 0 1 7')
    if [ "$output" != "$expected" ]; then
        echo "bound_members ($standard) printed '$output'" >&2
        exit 1
    fi
done
