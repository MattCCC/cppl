#!/usr/bin/env bash
# A `namespace std` written inside an `extern "C++"` block that is itself
# inside another namespace is that namespace's member, not the translation
# unit's std (C++ [dcl.link]), so a string it declares is not modeled as
# std::string and a contract reading it is refused (RFC 0020 §1, SPEC.md
# STDMODEL-007, ERASE-019). Twin of e2e/include_orders.sh.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/include_orders.XXXXXX")" && pwd)

status=0
(cd "$FIXTURES" && "$CPPL" -std=c++20 --cppl-trust-report std_lookalike_in_linkage.cpp -o "$run/program") \
    > "$run/log" 2>&1 || status=$?
if [ "$status" -ne 1 ] || [ -e "$run/program" ]; then
    echo "std_lookalike_in_linkage ended with status $status, not a refusal" >&2
    cat "$run/log" >&2
    exit 1
fi
# SPEC: STDMODEL-007, ERASE-019
expected="std_lookalike_in_linkage.cpp:26:25: error [unsupported-semantics]: proof-only text may instantiate 'size', a member of 'mine::std::basic_string<char>', a specialization of 'mine::std::basic_string', a template declared outside the standard library, where the program run does not, so the program verified would not be the program run (SPEC.md ERASE-019)"
if ! grep -qF -- "$expected" "$run/log" || [ "$(grep -c 'error \[' "$run/log")" -ne 1 ]; then
    echo "std_lookalike_in_linkage was not refused for the stated reason alone" >&2
    cat "$run/log" >&2
    exit 1
fi
echo 'a std lookalike in a nested linkage block is not the standard library'
