# RFC 0025: Verified virtual functions and dispatched calls

## Status

Accepted. `STATUS.md`: `PARTIAL` (Contracts status, "Virtual-function contracts and overrides"). Implemented in a world closed at the translation unit. Virtual functions
that may write their object, measures on virtual functions and recursion closed by a
dispatched call were left out at first and are implemented by comparing effects and
measures (`SPEC.md` CLASS-021; "Effects and termination" below). A call on an object
whose dynamic type is shown, and a verified virtual destructor, are implemented too. A
memory capability in the contract of a virtual function and `pure` on one remain
refused (`SPEC.md` CLASS-018, CLASS-015). The maturity is `docs/STATUS.md`,
"Virtual function contracts".

## Summary

A verified virtual function is a verified member function (RFC 0018) whose
contract also binds every function that overrides it. Each override, however
its declaration says it is one, is checked substitutable for each verified
function it overrides by two kernel obligations: the base's precondition implies
the override's, and under the base's precondition the override's postcondition
implies the base's (`SPEC.md` CONTRACT-014, CLASS-017). A call dispatched on
the object's dynamic type is then verified from the contract of the function it
names (CLASS-006): it owes that precondition, supposes that postcondition, and
its claim rests on the contract of every override it may run (CLASS-016). The
set of overrides is Clang's resolution of the whole unit, and a call is admitted
only where that set is every function the call may run: the function or its
class is `final`, or the class has internal linkage. No term, rule or axiom is
added.

## Motivation

`STATUS.md` listed virtual-function contracts as specified and not built, and
the verified subset (RFC 0022) refused CONSTRUCT-059, 146 and 147. Interfaces
with an abstract base and closed sets of implementations are ordinary C++ in
parser and accounting code; refusing them pushed such code out of the verified
fragment entirely.

## Goals

- Verify a virtual function, with or without a body, against its contract.
- Check every override against every verified function it overrides, `override`,
  `final` and implicit overrides alike.
- Verify a call through a base reference, a base pointer under `readable(p)`,
  and on the implicit object, from the static type's contract.
- Refuse, rather than assume, every call that may run an override the unit
  does not see or does not check.

## Non-goals

- Memory capabilities in the contract of a virtual function.
- Open class hierarchies across translation units (TUBOUND-001).
- Bases with data members, virtual bases and multiple inheritance (CLASS-015).

## Proposed syntax

No new syntax. `virtual`, `override`, `final` and the pure-specifier are C++'s:

```cpp
namespace {
struct Shape {
    virtual ~Shape() = default;
    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};
struct Square final : Shape {
    verified unsigned sides() const override
        ensures (result == 4u)
    {
        return 4u;
    }
};
verified unsigned through(const Shape& shape)
    ensures (result >= 3u)
{
    return shape.sides();
}
} // namespace
```

`virtual` precedes `verified`, as every C++ declaration specifier does that is
not part of the contract syntax.

## Static semantics

For an override `O` of a verified function `B`, with `B`'s parameter `j` at
`O`'s position `r + j` where `r` counts `O`'s implicit-object places, the
obligation layer owes, for each precondition `P_O,k` of `O`,

```text
forall params(O). P_B(sigma params) ==> P_O,k(params)
```

and

```text
forall params(O). P_B(sigma params) ==>
    forall post(written positions). forall result.
        Q_O(params', result) ==> Q_B(sigma params', result)
```

where `params'` is each written position's post-state value and each other
position's entry value. Both are ordinary kernel obligations, attached to the
override's contract, so an override that fails either is not established and
every claim resting on it fails with it. A pure virtual function with no
definition owes only its own substitution against what it overrides; its
contract is a statement, never a claim, and the trust report neither counts
nor lists it. A dispatched call relies on the callee's contract and on each
override's, so totality and the trust closure follow all of them; a target
not established in the unit refuses the caller.

### Effects and termination

The members an override may write are compared with those the overridden function
may write, place by place, through the embedding of the base subobject into the
derived object. An override may write fewer and never more; a write to a member the
base does not have is one more. Written parameters are compared by position, and
their reference and constness modes agree.

A measure may be stated on a virtual function, pure virtual ones included. It owes
definedness and membership in its domain under the function's own precondition. An
override of such a function states a measure with the same number of components and
owes, under the base's precondition,

```text
measure_O(params) <= measure_B(sigma params)
```

in the lexicographic order of exact integers. The requirement passes to every direct
and transitive override. A recursive call dispatched on a dynamic type is admitted
when each override in the cycle states a measure, and owes strict descent against the
measure of the function it names. Since every override's measure is at most that one,
the call descends whichever override runs. The contract of a pure virtual function
without a definition is a specification and is never reported as terminating.

## Runtime semantics

Unchanged: the call dispatches through the virtual table as C++ says.

## C++ interoperability

The override set is read from Clang: `clang_getOverriddenCursors` for every
virtual member function the unit declares, local classes included. A class
template, a partial specialization or a class with a dependent base, outside a
system header, that derives from a dependent base or the callee's class and
declares a member of the callee's name may override in a specialization the
unit does not show, so a call it could reach is refused. A qualified call
`b.Base::f()` runs the function it names and is verified as the statically
bound call it is; one naming a pure virtual function with no definition is
refused. Across translation units a recorded contract of a virtual function is
used only by a call that is statically bound or made through a final class or
function, since no other dispatched call through a class of external linkage
is admitted.

## Safety

Refused, each with its diagnostic (`negative_virtual_functions`): an override
requiring more or guaranteeing less; an override not verified, implicit and
local ones included; a call through a class of external linkage that is not
final; a call a template specialization may reach; a qualified call to a pure
virtual function; a call that may run an override with unsafe code that may
write its object (`TRUST.md` TCB-UNSAFE-004); a call through a pointer without
`readable`; an override that may write a place the overridden function may not; a
virtual function whose contract states a memory capability; an override without the
measure its base requires, or with one not shown to be at most the base's; recursion
closed by a dispatched call some override of which has no measure.

## Trust impact

No kernel rule, axiom or logical assumption. The correspondence TCB grows by
the override set and the closed-world judgement in the Clang bridge, the trust
in system-header templates not overriding a program's virtual functions, and
the construction of the substitution obligations (`TRUST.md` TCB-VIRTUAL-004,
TCB-DISPATCH-001 to TCB-DISPATCH-003).

## Erasure

`verified` and the clauses erase as on any member function. Classes keep their
virtual tables and each override its slot; `override`, `final` and the
pure-specifier stay (`fixtures/equivalence/virtual_functions.cpp`, identical
assembly and symbols at `-O0` and `-O2` in C++17, 20 and 23).

## Diagnostics

```text
error [kernel-rejection]: override 'Derived::f' requires more than 'Base::f', which it overrides: its precondition is not shown to follow from the overridden function's
error [kernel-rejection]: override 'Square::sides' does not guarantee the postcondition of 'Polygon::sides', which it overrides
error [unsupported-semantics]: 'Square::sides' overrides verified function 'Shape::sides' and is not verified
```

## Alternatives considered

- **Assuming every override substitutable.** Unsound: an override in another
  unit, or unverified here, may return anything.
- **Checking only the overrides the unit defines, for any class.** Unsound for a
  class another unit may extend; refused instead (TUBOUND-001).
- **Enumerating dynamic types by a whole-program pass.** Needs a link-time
  verifier this implementation does not have.

## Drawbacks

A class of external linkage needs `final` for a call through a reference or a
pointer to it to verify.

## Testing strategy

`e2e_virtual_functions`, `negative_virtual_functions`, the virtual rows of
`e2e_safety_subset`, `negative_verified_methods`, the `virtual_functions`
fixture of `e2e_erasure_equivalence`, the twins of `negative_refused_twins`,
and the mutation entries `virtual-*`, `override-*` and `dispatch-*`.

## Compatibility

A program that verified before still verifies: virtual functions and calls to
them were refused. A verification interface written before records no virtual
function.

## Unresolved questions

- Comparing effects so that a virtual function may write its object.
- Termination across overrides.
- Open hierarchies across units, through an interface that records the
  overrides each unit checked.
