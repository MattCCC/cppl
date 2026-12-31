#!/usr/bin/env bash
# A `namespace std` written inside an `extern "C++"` block that is itself
# inside another namespace is that namespace's member, not the translation
# unit's std (C++ [dcl.link]), so a string it declares is not modeled as
# std::string: a contract reading it is refused, and so is a body calling its
# `size`, which is the program's own function and not declared pure (RFC 0020
# §1, SPEC.md STDMODEL-010, ERASE-019). Twin of e2e/include_orders.sh.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/include_orders.XXXXXX")" && pwd)

refuse() {
    local name="$1" expected="$2" status=0
    (cd "$FIXTURES" && "$CPPL" -std=c++20 --cppl-trust-report "$name.cpp" -o "$run/$name") \
        > "$run/$name.log" 2>&1 || status=$?
    if [ "$status" -ne 1 ] || [ -e "$run/$name" ]; then
        echo "$name ended with status $status, not a refusal" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if ! grep -qF -- "$expected" "$run/$name.log" || [ "$(grep -c 'error \[' "$run/$name.log")" -ne 1 ]; then
        echo "$name was not refused for the stated reason alone" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# SPEC: STDMODEL-010, ERASE-019
refuse std_lookalike_in_linkage "std_lookalike_in_linkage.cpp:26:25: error [unsupported-semantics]: proof-only text may instantiate 'size', a member of 'mine::std::basic_string<char>', a specialization of 'mine::std::basic_string', a template declared outside the standard library, where the program run does not, so the program verified would not be the program run (SPEC.md ERASE-019)"

# SPEC: STDMODEL-010
refuse std_lookalike_body "std_lookalike_body.cpp:26:22: error [unsupported-semantics]: verified function 'measured' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'mine::std::basic_string::size'"

# SPEC: STDMODEL-010
# A sequence of the same name is no more the library's, without a linkage block.
refuse std_lookalike_array "std_lookalike_array.cpp:19:22: error [unsupported-semantics]: verified function 'counted' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'mine::std::array::size'"

# SPEC: STDMODEL-010
# Nor is one a system header declares in a `std` nested inside the library's.
refuse std_lookalike_nested "std_lookalike_nested.cpp:11:22: error [unsupported-semantics]: verified function 'counted' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'std::vendor::std::array::size'"

echo 'a std lookalike in a nested linkage block is not the standard library'
