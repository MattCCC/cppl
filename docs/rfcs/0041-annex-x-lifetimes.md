# RFC 0041 — Confined scalar lifetimes

## Scope

Implement CONSTRUCT-075 through CONSTRUCT-077 under EXPR-026 through
EXPR-028, MEM-007 and DEFINEDBEHAVIOR-015 through DEFINEDBEHAVIOR-016.
The existing place and version model (RFC 0014) suffices when all aliases
and lifetime transitions can be enumerated in one straight-line body.

## Correspondence

An automatic pointer initialized by a throwing scalar new-expression
owns one allocation on normal completion. Its initializer supplies the
first version. The throwing edge leaves the function with no result or
owner. Only a built-in dereference of that exact declaration can reach the
place. A matching scalar delete consumes ownership. No live allocation can
cross another allocation, a call or an exit. Allocation and deallocation
have the same conformance requirements as the local owners in TCB-LIB-021.

Global placement construction into an automatic integer replaces the
complete object with an object of the same type. The original name denotes
the replacement under C++ transparent replacement rules. Its initializer
cannot read the expired object. There are no aliases or stored subobjects.
The new version goes through the ordinary write path.

## Limits

No inferred permission from pointer bits, no array forms, no user-defined
destructors or class allocators, no escaping aliases, no proof of successful
allocation. The memory safety profile still requires its own resource
derivation (MEM-047). Native C++ remains unchanged. No kernel changes.
