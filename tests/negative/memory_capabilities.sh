#!/usr/bin/env bash
# Memory capabilities a verified call cannot pass on (SPEC.md 12.10
# VERIFIED-013, VERIFIED-037, VERIFIED-038, VERIFIED-043).
#
# A callee's `readable`/`writable` is owed at every call to it, exactly as its
# precondition is. Each program here calls a callee without holding what it
# requires, and each must be refused for that reason rather than proven. The
# accepted calls are in `fixtures/memory_capabilities.cpp`, driven by
# `e2e/memory_capabilities.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/memory_capabilities.XXXXXX")

refuse() {
    local name="$1"
    local diagnostic="$2"
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if ! grep -qF "$diagnostic" "$run/$name.log"; then
        echo "$name did not fail for the stated reason" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# VERIFIED-037. A grant for &x covers one object only and cannot
# establish the value returned by a callee with no such postcondition.
refuse local_address_grants "error [kernel-rejection]: call-site precondition for 'too_many -> fetch_first' is not proven"
grep -Fq "error [kernel-rejection]: return path 'wrong_return path 1' does not satisfy its contract" \
    "$run/local_address_grants.log"
for name in not_initialized not_local unrelated null_value; do
    grep -Fq "error [unsupported-semantics]: verified function '$name'" "$run/local_address_grants.log"
done
grep -Fq "calling 'fetch' requires 'readable(other)'" "$run/local_address_grants.log"

# SPEC: VERIFIED-043, VERIFIED-037
# Non-nullness establishes no capability, at a call as at a dereference.
refuse memory_capability_unstated \
    "calling 'touch' requires 'writable(q)', which is not established: the contract of 'caller' states no such capability"

# SPEC: VERIFIED-038
# `readable` does not entail `writable`.
refuse memory_capability_wrong_kind \
    "calling 'touch' requires 'writable(q)', which is not established: the contract of 'caller' states no such capability"

# SPEC: VERIFIED-043
# A capability for one pointer is not one for another.
refuse memory_capability_other_pointer \
    "calling 'touch' requires 'writable(other)', which is not established: the contract of 'caller' states no such capability"

# SPEC: VERIFIED-038
# The region a callee is handed may not be larger than the one the caller holds.
refuse memory_capability_region_exceeded "call-site precondition for 'caller -> fill' is not proven"
refuse memory_capability_constant_extent "call-site precondition for 'caller -> fill' is not proven"
grep -qF "call-site precondition for 'caller_of_constant -> third' is not proven" \
    "$run/memory_capability_constant_extent.log" ||
    { cat "$run/memory_capability_constant_extent.log" >&2; exit 1; }
refuse memory_capability_empty_region "call-site precondition for 'caller -> touch' is not proven"

# SPEC: VERIFIED-038
# A place a read formed is written again only under `writable`, and one a
# write formed is read again only under `readable`.
refuse memory_capability_write_after_read \
    "writing through 'p' requires 'writable(p)', which was not established"
refuse memory_capability_read_after_write \
    "reading 'p' requires 'readable(p)', which was not established"

# SPEC: VERIFIED-038
# A count may be zero, so an access without a subscript, a member of the first
# object, a copy of it, a reference to it and a call on it each owe that the
# region holds one, whatever another path established.
refuse memory_capability_empty_access "law 'reads element index' is not proven"
for function in writes reads_member passes_const copies passes receives receives_written receives_empty \
    after_branch; do
    grep -qF "law '$function element index' is not proven" "$run/memory_capability_empty_access.log" ||
        { echo "$function reached an object its capability may not hold" >&2
          cat "$run/memory_capability_empty_access.log" >&2; exit 1; }
done

# SPEC: VERIFIED-038
# A place reached again owes the extent of the capability this access needs,
# not the one that formed it.
refuse memory_capability_reused_extent "law 'read_then_write element index' is not proven"
for function in write_then_read first_then_write; do
    grep -qF "law '$function element index' is not proven" "$run/memory_capability_reused_extent.log" ||
        { echo "$function was bounded by the wrong capability" >&2
          cat "$run/memory_capability_reused_extent.log" >&2; exit 1; }
done

# SPEC: VERIFIED-039
# A symbolic index through a pointer may select the element a constant index
# selected: the write reaches it, in either order.
refuse memory_capability_constant_and_symbolic_index "return path 'constant_then_symbolic path 1' does not satisfy its contract"
grep -qF "return path 'symbolic_then_constant path 1' does not satisfy its contract" \
    "$run/memory_capability_constant_and_symbolic_index.log" ||
    { cat "$run/memory_capability_constant_and_symbolic_index.log" >&2; exit 1; }

echo 'no verified call passes on a memory capability its caller does not hold'
