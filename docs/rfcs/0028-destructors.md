# RFC 0028: Verified destructors and scope-exit destruction

## Status

Accepted. `STATUS.md`: `IMPLEMENTED` (Contracts status, "Destructor contracts and scope-exit destruction"). Implemented for destructors of classes whose members are tracked
places, run on a local a statement of a block declares. Members, array elements
and bases whose verified destructors run code are destroyed in C++ order as part
of the object (`SPEC.md` CLASS-020; "Destruction of members and bases" below).
A virtual destructor runs where an object of its class ends and is checked against
each it overrides. A `delete`, a local declared by a condition, static locals,
temporaries, copies and explicit destructor calls remain refused (`SPEC.md` CLASS-015). The maturity is `docs/STATUS.md`,
"Verified destructors".

## Summary

A verified destructor is verified against its contract like a member function
(RFC 0018): its precondition reads its object, which is alive on entry, and its
postcondition reads a member only as `old(...)`, since the object's lifetime
has ended where the destructor returns (`SPEC.md` CONTRACT-012, CLASS-005). A
local of its class is destroyed where its lifetime ends: at the end of the
block declaring it and at every `return`, `break`, `continue` and forward
`goto` that leaves that block, after a returned value is computed, and several
together in the reverse of the order they were declared (STMT-008). Each
destruction is a call whose implicit object is the local's places: it owes the
precondition at the values the members hold there, hands it each member as a
read, so a member left indeterminate owes an assignment
(DEFINEDBEHAVIOR-010), and supposes the postcondition. No term, rule or axiom
is added.

## Motivation

The verified subset (RFC 0022) refused CONSTRUCT-141, and since a destructor
was found to run unmodeled at a scope exit (`TRUST.md` 36.4), a class that
provides one could not be used in a verified body at all. A destructor that
releases what its object holds is ordinary C++, and its precondition, that the
object is in a state where releasing it is valid, is a property a caller
should be held to at every exit.

## Goals

- Verify a destructor against its contract, with its postcondition stating
  only what held on entry.
- Run the destructor of every local of its class on every path where C++ runs
  it, in the order C++ runs them, owing its precondition there.
- Refuse every destruction whose meaning the model does not follow, by name.

## Non-goals

- Dispatched destruction through a virtual destructor, which a `delete` runs.
- Destruction of temporaries and static locals.
- Destructors run by `delete`.

## Proposed syntax

None. `verified` before a destructor, after any specifiers, is read as it is
before any member function, with the clauses after the parameter list
(`GRAMMAR.md` 38, `SPEC.md` WORD-017):

```cpp
struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
        ensures (old(held) == 0u)
    {
    }
};
```

A destructor defined outside its class inherits the contract its declaration
in the class states, and `verified` on that definition is refused as on any
member function's (CONTRACT-005).

## Static semantics

The destructor is lowered with one reference parameter per scalar place of its
object, as a member function's object is, and verified as a member function
is. Its postcondition may read a member only inside `old(...)`.

A local is scheduled for its destructor when its class provides one the unit
marks verified and a statement of a block declares it. Each transition the body
lowering makes to what follows, the end of a block or a jump, runs, before the
transition, the destructor of every local alive on that path whose block the
target is outside, the latest declared first. Where a block's statement list
stands in the chain of what follows the target, its locals are still in scope;
every other is out of scope there. A `return` binds its value before any
destruction. Each destruction is a call: the caller passes each member's value
read with its definedness flag, owes the precondition and supposes the
postcondition, and marks the local destroyed so no later transition runs its
destructor again.

### Destruction of members and bases

The destruction of an object is a sequence of steps (`SPEC.md` CLASS-020): the body
of its destructor, its members in reverse declaration order, the elements of an array
from the last to the first, its direct nonvirtual bases in reverse declaration order
and, for the complete object, its virtual bases once each in reverse order of
initialization. A step that runs the verified destructor of a member, element or base
is a call that owes its precondition in the state the earlier steps left. After a
step the storage it ended is never handed to another. The contract of a verified
destructor includes its own implicit steps, so its postcondition holds after them.

The sequence is planned before any step is lowered, so one step that cannot be
modeled refuses the destruction of the whole object: a deleted or unverified
destructor, one with unsafe code that may write, a library class, union or template
specialization whose destruction has effects, an array of more than 256 elements, and
a provided destructor of an intermediate base of a class with virtual bases.

### Parameters passed by value

C++ lets an implementation destroy a parameter where its function returns or where the
full-expression calling it ends ([expr.call]). Only the function writes the parameter, so
its members hold at the second point what they hold at the first, and a verified
destructor writes nothing but its own object. The function therefore owes the
destructor's precondition where it ends, as for a local of its outermost block: the
parameter is scheduled for its destruction at entry, before every local, and a return, a
fall past the last statement and an exception each run it last. The caller initializes
the parameter and owes nothing for its end.

What the caller does owe is that the function runs. Where another argument of the call
ends by an exception after the parameter was initialized, the parameter is destroyed in
the state the argument gave it, which no contract describes; since the order of the
initializations is open, every other argument must be shown not to end by one. Only a
call of a verified function may initialize such a parameter, and its argument is an
implicit copy of an object the caller tracks or a braced list. A parameter of a standard
library class needs none of this where its destruction runs none of the program's code
(`clang/src/library_destruction.cpp`).

## Runtime semantics

Unchanged. The destructor runs where C++ runs it, as written.

## C++ interoperability

A verified destructor is the destructor the program declares, with the same
signature, mangling, inline status and implicit `noexcept`. A local of its
class in unverified code is ordinary C++; in a verified body a local of a class
whose destructor is not verified stays refused.

## Safety

A destructor is declared not to throw, so one that may throw or calls a
function that may is refused. Unwinding would run the destructor of every
local alive where an exception leaves its scope, where nothing shows its
precondition holds or that its members hold values, so a `throw` while one is
alive, and a call then to a function not shown not to end by an exception, are
refused. A virtual destructor may run in place of a base's only where a `delete`
dispatches, which is refused. A local whose lifetime ends with its
statement rather than its block, a temporary and a static local are refused, since
their destructions are not at a block transition.

## Trust impact

The schedule, the chain of statement lists that decides which locals a
transition ends and their order are correspondence code in the Clang bridge
(`TRUST.md` TCB-OBJ-012); the analysis of which calls may end by an exception
is in elaboration. Neither adds a rule or an axiom.

## Erasure

The contracts leave and nothing takes their place: each destructor keeps its
signature and body, in its class or out of line (`e2e_destructors`).

## Diagnostics

Each refusal names what it refuses, with the rule it cites: `verified
destructor 'T::~T' is not verified by this implementation: ...`,
`... runs the destructor of its member 'm' after its body ...`, `local 'x' is
declared where its lifetime does not end with a block ...`, `a throw while
local 'x' is alive ...`, `it calls 'f' at line N while local 'x' is alive ...`
and `the postcondition of destructor 'T::~T' reads member 'this->m', whose
lifetime has ended ...`. A destruction whose precondition fails is reported as
`call-site precondition for 'f -> T::~T' is not proven` at the exit that runs
it, and a member read there without a value as `the destructor run where its
object's lifetime ends reads member 'x.m' ...`.

## Alternatives considered

Requiring a destructor's precondition to be `true` would make destructions
trivially safe but leave the most useful contract unstatable. Running
destructions at the end of the function only would miss the jumps out of an
inner block. Modeling unwinding would need handlers, which the subset refuses.

## Drawbacks

A call made while a local with a verified destructor is alive must be shown not
to end by an exception, so a call to an unverified or library function there
is refused, which is conservative.

## Testing strategy

`e2e_destructors` drives every accepted exit in C++17, 20 and 23 with its
runtime output and erasure, with a refused twin in `negative_refused_twins`;
`negative_destructors` pins each refusal and each exit leaving the
precondition unmet with its diagnostic; `e2e_safety_subset` the construct
CONSTRUCT-141 with its refused twin; the `destructor-*` mutation entries each
check.

## Compatibility

Programs that were refused may now verify. `verified` on a destructor, refused
by the recognizer before, is read as on any member function.

## Unresolved questions

How a destructor run during unwinding composes with handlers.
