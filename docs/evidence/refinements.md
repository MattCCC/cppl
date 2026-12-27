# Refinements and aggregate values

[Implementation status](../STATUS.md#refinement-status)

## Families and indices

For a fixed carrier, the checker represents membership by applying the
refinement predicate to the indices and the value. In the Rocq model
(`CoreDependentRefinements.v`), `apply_predicate_family_typed` preserves
well-formedness under the value binder. `specialize_family_semantics`
relates the specialized predicate to evaluation with the original indices
in scope. `elimination_supplies_predicate` recovers the predicate from a
refined value. The [native kernel tests](kernel.md#executable-foundation-judgments)
exercise specialization under a fresh binder. [Guarded return tests](automation.md#smt-assisted-integer-reasoning)
check the membership obligation at a nested indexed return and reject
an invalid crossing (DEP-001 through DEP-009, REFINEOBL-004).

Indexed record refinements use the resolved alias declaration even when
Clang reports the record as the type declaration. An index-independent
record can be passed by const value and returned at a symbolic index.
The verifier rejects an index read from a parameter with a `mutable`
member, including a nested member. In `forall (Index<n> n)` the index
uses the enclosing declaration and the body sees the new binder. The
same scoping applies to `exists`. Tests exercise forwarded aliases,
record arguments and results, erasure and interface matching across
translation units (`e2e_dependent_signatures`, `negative_dependent_signatures`,
REFINE-015, DEP-002, DEP-006, DEP-007, TUBOUND-004).

An index declared with a qualified type, as in
`type Index(std::size_t n) = std::size_t where (self < n);`, is symbolic over
earlier quantifier binders, Law parameters and verified parameters alike: only
the names the index list declares make a carrier depend on an index, never the
type names it spells. An index may have no name, as a C++ parameter may:
`type Low(unsigned) = unsigned where (self < 5u);` is applied as `Low<3u>`, and
with `using Count = unsigned;` so is `type Few(Count) = Count where (self < 6u);`.
An index is one argument of an application, however many commas its type holds.
An omitted trailing index in a constant application uses its declaration's
default. For example, given `type Low(unsigned k = 5u) = unsigned where (self < k);`,
`Low<>` and `Low<5u>` have identical typed indices. In proof-only text
the bridge checks the resolved alias and every default operand, including
unselected arms. It accepts integral literals and built-in operations
on them and earlier integral parameters, subject to the ordinary index
checks. A call or an ordinary C++ template with a default does not
qualify (REFINE-066, REFINE-067, DEP-009, ERASE-019).

In `CoreDependentRefinements.v`, `complete_indices_explicit` proves that
completion preserves the written prefix and produces a well-typed list
which completes unchanged when supplied explicitly. `completed_family_typed`
then applies the same specialization theorem as for written indices.
The model starts with canonical terms and a partial function for each
default. Clang resolution, the structural check and the translation of
values to those terms remain correspondence obligations of the bridge.
`e2e_refinement_defaults` compares the complete certificates and erased
programs, allowing only the number of spaces on blanked lines to differ.
`negative_refinement_defaults` checks missing indices, narrowing, wrong
bounds, shadowing and template calls in defaults.

A base type that names an index has a carrier per index. The implementation
states a family's predicate over one carrier, so such a family is refused at the
index the base type names, with or without a symbolic application
(`conformance_grammar_productions`, `unit_projection_test`, REFINE-016, DEP-006,
DEP-007).

In `e2e_dependent_applications`, a guarded call in a collection index
owes its explicit preconditions and the domains of its by-value arguments.
The obligations apply even when a value is ignored by the callee and the
collection is empty. A conditional owes them only in the selected arm.
The result of a normal verified call flows through the caller's dependent
result type. The test checks both an exported bound and a false use of
that bound. In contract clauses, a quantified collection can also use
an earlier characterized function at fixed clause arguments
(SPECEXPR-006). The test exercises a measured loop, a call at another
call's result, repeated applications, a precondition owed by the caller
and a contract admitting more than one result. A value depending on a
quantifier-local variable cannot be bound outside that quantifier.

For collection bounds, `collection_bound_calls.cpp` uses nonconstant
arguments in nested and overloaded `pure` definitions, including a static
member, an unguarded verified overload, an explicit narrowing conversion
and a conditional. Their lowered expressions
must consist of supported scalar index operations on unrefined by-value
inputs. `negative_integer_domains_adversarial` checks that an unused
argument still owes definedness and that an argument safe at one call
cannot justify a partial definition (DEP-009, ARITH-011). The bridge
limits expansion to 4,096 steps counting applications, copied argument
nodes and checks of computed arguments. The ordinary depth and membership
limits still apply.

`negative_integer_domains_adversarial` rejects a selected `constexpr`
call whose guard would be lost by folding. It checks direct type
arguments, collection bounds, nested calls, template specializations,
defaults, indirect calls and refined parameters including a dependent
parameter. `collection_bound_calls.cpp` also checks an unselected call
inside a helper, a plain template and a distinct overload with no guard.
Where a guard is possible, an indirect call without a resolved definition
cannot justify folding (PURE-008). The path check uses the constant
interpreter's limits of 512 steps and 64 levels.

Constant indices substituted through an alias can use scalar braced
initializers and compound updates. The bridge computes at the promoted
type and converts back to storage after each update. An `if` initializer
runs before the condition and a loop condition variable is fresh on
each iteration. A `continue` still runs the `for` increment. The
substitution evaluator refuses an unresolved promotion or an
unrepresentable signed conversion. `e2e_refinement_index_resolution`
checks the bounds against C++ constant evaluation and runs the erased
program.

For symbolic bounds, the prover can split on a conditional in a membership
fact, including a conjunct of a postcondition or a branch of a pure definition.
Both branches must prove the goal. The kernel checks the evidence exposing
the bound and the split. `fixtures/conditional_indices.cpp` exercises this
under binders, from verified calls and across layered refinements. It also
checks a user predicate `capped(self) == self` and an unsigned bit mask
`(self & 1u) == 0u`. Arithmetic and bitvector reasoning use the supported
machine operations and proof budgets. An inconclusive search leaves the
crossing unproven (`negative/dependent_signatures.sh`, `negative/bit_bounds.sh`).

## Declarations and predicates

A refinement declaration lowers to the alias it means and adds no runtime
representation. Membership is an obligation at every modeled flow into the type - a
local declaration, an assignment or update, a verified call's argument, a return -
closed under the path conditions where the value enters, so a branch fact discharges
it. Subtyping is the implication between predicates and carries no runtime check in
either direction (`SPEC.md` 17.4).

A refinement predicate is a specification expression (`GRAMMAR.md` 14, `SPEC.md`
REFINE-001), so it may be formal: `Eq`, an implication, a biconditional or a
quantifier restricts a refinement as an ordinary C++ condition does, and a value
enters it only where the predicate is proven. Automation can construct
an existential refinement result by supplying the witness and proving
the whole predicate, including any bound on that witness.
A formal predicate is not validated at run time. A capability
(`readable`, `writable`) in a predicate is refused by name, as storage permission
and not a property of a value; and in C++14 an implication or a quantifier, which
the projection states as a lambda, is not resolved and fails closed
(`e2e_formal_refinements`, `negative_formal_refinements`).

## Runtime validation

The scoped cases in `e2e_runtime_validation` use the same refinement name
in different namespaces, including a reopened namespace and an inline
namespace. Their predicates disagree and their displayed coordinates
coincide. A caller of both functions retains both runtime dependencies.
`negative_runtime_validation` checks shadowing by an ordinary alias, an
indexed declaration, an unrelated predicate and a mismatched operand.
`unit_abi_snapshot_test` isolates validator lookup with the same spelling
and signature in two namespaces. `unit_projection_test` corrupts the
callee, arguments' boundary, owner and refinement independently.

Runtime-checked refinement construction is `IMPLEMENTED` (`SPEC.md` 28,
RUNTIMECHECK-001 to RUNTIMECHECK-021, WORD-013, RFC 0021). An unknown runtime
value comes to satisfy a refinement in one of two ways, kept apart. An ordinary
C++ condition selects a path, and a crossing on it is proven from the path's
facts: that is static proof, `PROVEN`, with no site and no runtime code of
C++L's (RUNTIMECHECK-010) -- in every crossing form a verified body has, a
local, a member, an element, an element pushed into a refined `vector` local, a
refined result, a verified callee's refined parameter, a call's post-state, and
through a checked helper returning `bool` whose contract relates its result to
the predicate (RUNTIMECHECK-006; a verified call a condition makes has its
postcondition supposed where it is made). A validation expression,
`validate<R>(e)`, asks the program to test the value against `R`'s predicate:
it lowers to a validator the refinement's declaration lowers to beside its
alias, erasure keeps it, and what its success establishes is `RUNTIME-CHECKED`
at that site (RUNTIMECHECK-011 to RUNTIMECHECK-021). Every crossing owes its
predicate under its whole path, validations passed included, and one the kernel
does not accept is refused, never made a site (RUNTIMECHECK-013): the failure
path, a check or validation too late, too weak or of another value, one a
write, call or unsafe block made stale, a disjunction's route, and a validation
outside a verified body, in a contract or loop clause, in an unsafe block, of an
unknown, indexed or layered refinement or of a predicate that is formal or only
partially defined (`negative_runtime_validation`). The trust report lists each
site with its location, refinement, predicate and function, and every claim
resting on one -- in its own body, through verified calls to a fixed point, or
through an imported contract -- names it. Such a claim stays `PROVEN` and is not
reported as resting on an assumption; that the executable performs each
validation as its lowering states is correspondence TCB (`TRUST.md`
TCB-RUNTIMECHK-006). A verification interface records sites as a category of
their own (format 3), part of the record's result identity, since verification
semantics `cppl-verification-3`. `e2e_runtime_validation` pins the whole site
and claim lists, that no path-fact crossing is a site, the program's output on
valid, invalid and extreme input, the validator and each call of it in the
runtime text, identical assembly against the program erased by hand at `-O0`
and `-O2` in three standards, and three units carrying a site across two
interfaces. Validating an indexed refinement, or one whose base type is itself
a refinement, is refused, not supported (RFC 0021, unresolved questions). Both the text report and the JSON document list every site (Unsafe
and trusted boundary status).

## Parameters, members and arrays

Scalar reference parameters (`T&`, `const T&`, `T&&`), local references to modeled
parameters, and verified void functions now use storage versions and post-state
contracts (SPEC.md 12.9). Direct writes and verified calls invalidate possible
aliases, including const references. Callee postconditions can establish facts
about new versions; refined actual storage still owes membership. Repeated actual
arguments share state. Branches and loop invariants use the same version model.
This remains `PROTOTYPE`, not production-complete refinement flow.

Refined data members are implemented over the generic place model. A member is a
place of its own, reached by a path of projections out of the object it belongs
to, so `s`, `s.x` and `s.x.y` are three places and `s.x` and `s.y` are never one.
Construction and every later write cross into the member's own declared type
through the one write path, and the obligation is owed where the value enters
the member rather than deferred to a read (`SPEC.md` 17.6, Annex I
REFINEOBL-007). A write through a reference to a member is a write to that
place, and distinct members do not disturb one another.

Semantic validity is recursive (`SPEC.md` 17.2.1): a record is valid when its
refinement-bearing subobjects are, stated over the projections that name them.
A verified parameter therefore supplies the validity of its refined subobjects
as an entry premise exactly as a refined scalar parameter does (`SPEC.md`
17.2.2), and no proof of the historical construction path is required to use it.
`S{-5}` in a verified body is rejected by the construction obligation, and a
record built outside a verified body is still refused at that boundary, because
ordinary C++ establishes its members without proof. Permanent regression tests
pin both directions, and the erasure test shows a refined member lowering to a
plain member with identical generated code.

A refinement a record or array type states of the whole, `type Ordered = Pair
where (self.a <= self.b)`, is owed of every logical version of an object the
bridge tracks member by member (`SPEC.md` Annex I.6, I.9, REFINEOBL-002,
REFINEOBL-007, REFINE-055): a local, a by-value parameter, the variable a
structured binding declares and a member function's implicit object, whether
the refinement is the object's own type or that of a member or element at any
depth. It is owed where the initialization completes and after each update of
any of its members: an assignment, a compound update, an increment, a call
writing a member or the whole object, a whole assignment, a constructor's
mem-initializer or default member initializers of the member, and an unsafe
block, which the end of its statement bounds. Each is owed even where a later
write in the same statement restores the refinement, and a call writing the
object owes it of what it leaves before anything later in the same expression
writes the object again. A member function's contract states that each such
member of its object holds the refinement, over the leaves the object is held
as: supposed at entry, except by a constructor, and owed at every return. A
predicate that reads the member other than through its members is refused. A
local declared without an initializer, or a member a constructor leaves
default-initialized, whose type states such a refinement is refused by name,
and so is an override whose object has such a member. A value carried through a
loop owes the refinement where it is written; as for a refined scalar, only the
invariant is supposed after the loop, so an invariant restates the refinement
where the code after the loop needs it. Regressions: `e2e_refined_objects`,
`negative_refined_objects` (`docs/TRUST.md` TCB-AGGREGATE-006). Outstanding: an
obligation states each version of every leaf of the object it reads under a
quantifier and a premise of its own, so an object of many leaves, such as a
refined record holding an array of 32 refined records, written several times,
yields a goal nested deeper than the kernel's `max_term_depth`; the kernel
refuses it and the claim is unresolved, true or not (`docs/KERNEL.md`).

Refined array elements use the same place model, at constant and at symbolic
indices alike. General casts, lambdas other than those a verified body creates
and calls (see [lambdas](cpp.md#lambda-expressions)), virtual functions that may write their object, destructors
other than verified ones run at a local's scope exit, alias-return lifetimes,
`old` over storage a pointer designates, and dependent object flows remain
unimplemented.

## Aggregate initialization and updates

A record is decomposed from its resolved type rather than from the cursors of
its definition, so an instantiated class template is decomposed like any other
record and a refined member of `Box<int>` is the refined storage the template
declared (`SPEC.md` 17.6, 42 TEMPLATE-001). Reading, writing, sibling
preservation, nesting and indexed refinements behave in a specialization exactly
as in an ordinary record, and matched pairs pin that the predicate, the index
argument and the component order are each really read.

Asking the type is also what makes a base subobject visible. A record with a
base is not decomposed by its own members -- the base carries state no member
names -- so the member is refused by name instead of read out of a
decomposition that left part of the object out, unless the record holds its
bases' members as its own (see [base subobjects](contracts.md#base-subobjects)). A union is refused as before.
An object whose class has private members is copied, passed by value and handed on
by reference as any other: each private member is followed, and only the functions
of its class name it (`fixtures/private_members.cpp` and its refused twin in
`negative_refused_twins`). Value-initializing a class with a private member stays
refused.

A refinement erases to its base type, so it is that type as a template argument:
`Box<Positive>` and `Box<int>` are one specialization with one member type, and
no predicate travels with the argument. Formal identity is semantic rather than
spelling-only (`SPEC.md` 43), so such a program fails to prove rather than
quietly reading a predicate that is not there. The one place such a spelling is
read is the element type of a `vector` local, where it states a content
invariant of that local's storage and nothing of the type (`SPEC.md`
STDMODEL-020); a parameter, a result, a span or a `std::array` whose element type
is written as a refinement is refused rather than read as the base type.

A member that is itself an aggregate is the places its own members are, not one
value: an aggregate local is tracked as one version per scalar leaf, reached by
a path of field and element steps. `o.i.v` and `h.items[0]` are places exactly
as `o.a` is, so a write reaches the leaf written and leaves a sibling at depth
alone, and a refined leaf owes its predicate where the value enters it. Nesting
is bounded at eight levels and 256 leaves per declaration, and construction must
stay fully visible at every level: a union member is refused by name, and
default initialization leaves each scalar indeterminate (see [locals](control-flow.md#locals-and-assignments)).
An aggregate initializer that leaves trailing members out
(`std::array<unsigned, 10> counts{};`, `unsigned a[4] = {4u};`, `Stack s{};`)
value-initializes them, as C++ does: each scalar left out starts at zero, or at
its default member initializer where that is a constant of its type, owing its
member's refinement of it, and an aggregate left out is the same rule member by
member. A list naming its members (`Pair p{.b = 2u};`, `Quad q{.p = {.a = x},
.c = 2u};`) initializes each member it names and value-initializes every other
one, in declaration order, and a scalar member given a braced list (`unsigned
a[3] = {{1u}, x};`) takes its one element. A list that leaves out a nested
member's braces (`Seg s{x, 2u};` for `struct Seg { Point a; unsigned c; };`,
`unsigned g[2][2] = {x, 2u, 3u};`, `std::array<Point, 2> ps{x, 2u, 3u};`, a
mem-initializer `cells{x, 2u}`) is matched by position as C++ matches it
([dcl.init.aggr]): an element that is neither a braced list nor a value of a
class begins the nested member's own members, which take as many of the
elements that follow as they are, and every member no element reaches is
value-initialized as above; braces left out of a member whose class declares a
constructor or has a base are refused by name (`e2e_brace_elision`,
`negative_brace_elision`). Where C++ does something else it is refused by
name: a default member initializer that is not such a constant, a
bit-field's default member initializer and a class declaring a constructor;
and so is a designator C++ does
not have, which Clang accepts: members named out of their declaration order or
twice, a member of a member, an element of an array, and a list mixing named
and positional elements. A bit-field left out starts at zero, and an unnamed
bit-field, which is not a member, takes no initializer (`TRUST.md` TCB-OBJ-010,
TCB-AGGREGATE-005, `e2e_member_storage`, `negative_member_storage`,
`e2e_bit_fields`, `e2e_braced_values`, `negative_braced_values`).

A braced list is also a value where it is returned or assigned whole
(`return {x, x + 1u};`, `return Quad{{x}, 3u};`, `p = {p.b, p.a};`, `q.p =
Pair{x, 0u};`), and a scalar's braced list is its one element or, empty, its
zero (`unsigned y{};`, `y = {x++};`, `return {x};`). Its members are taken as
a local's aggregate initializer's are, its elements evaluated in the order
written with their effects, each member bound at its declared type so a refined
member owes its predicate where the value enters it and a bit-field owes that it
holds the value; an assignment forms every member before it writes any.

A braced list is also a value where a call takes it for a parameter of record
type taken by value or by `const` reference (`sum({x, x})`, `total({.a = x,
.c = 2u})`, `outer({{x, x}, 1u})`, `sum(Pair{x, 2u})`), in a call evaluated
wherever its statement is: the object the parameter is initialized with is
formed as a local's initializer would be, its elements evaluated in order
before the call with their effects, a member left out taking its default
member initializer or zero, and a refined member owing its predicate where
the element enters it. A list an rvalue reference binds, a temporary the
callee may write, is refused by name, as is a list in an operand C++ evaluates
only on some paths and a list of a record or an array anywhere else
(`clang/src/effect_calls.cpp`, `clang/src/effect_steps.cpp`,
`e2e_braced_arguments`, `negative_braced_arguments`, `e2e_braced_values`,
`negative_braced_values`).

A member of a by-value aggregate *parameter* the body writes is tracked as a
place, starting from the value the parameter arrived with; a member it never
writes is read as that value's projection. This is the same for an ordinary
record and for a specialization.

## Whole records and structured bindings

A struct also flows whole (`TRUST.md` TCB-AGGREGATE-001, TCB-AGGREGATE-002). A
struct a body tracks member by member -- a local, a by-value parameter, the
implicit object (`*this`) or a member of any of them, nested records and arrays
included -- may be returned, passed by value, handed to a reference parameter,
copied into a local (`Config d = c;`, `Config d = make(7u);`) and assigned
whole (`d = c;`, `d = std::move(e);`). A value flowing out is assembled from
the leaves the body tracks and bound where it is evaluated as a fresh value
whose leaf projections are those leaves; a value flowing in is taken member by
member, each leaf bound at its declared type, so a refined member owes its
predicate there. A copy or a move is read as the value it copies only where
C++ defines it memberwise: a copy or move constructor or assignment operator
that the class, or the class of any member, provides is refused by name, and a
defaulted one is accepted. A struct handed to a reference the callee may write,
or to any reference when the callee may run unsafe code, leaves one post-state
value of which only the callee's `ensures` is known, and each of its leaves is
rebound to its own member of that value; every leaf must be tracked there, or
the call is refused. Copy and move assignment are verified constructs of the
subset (CONSTRUCT-144, CONSTRUCT-145). A reference local to a struct or an array
is another name for the object it designates. For an array element selected
at a term the reference keeps the index at binding, even if the variable used
as the index changes. Binding to a pointee requires a capability. A reference
bound to a temporary keeps that object alive (`TRUST.md` TCB-AGGREGATE-007,
`e2e_selected_references`, `negative_selected_references`, `e2e_object_references`,
`negative_object_references`). A verified constructor may give a member its
value through such a reference, as `Twice::Twice` does there. Binding the
reference gives the member no value: a constructor that writes through it on one
path only is refused, and so is a read of a member left without a value, through
any name of the object (`negative_constructor_adversarial`). A reference to an element the array does not have,
`pairs[2]` of two, is refused, since naming it is undefined even if nothing is read through it.
A condition can select a struct value for initialization, assignment or
return. Only the chosen arm is evaluated (`selected_objects.cpp` and its
refused twin). A reference local cannot bind to a struct selected by a
condition, a base subobject or a struct at a refinement the struct is not
declared with. Other refusals include a struct-typed global, a constructor other than a copy, a
move or a [verified constructor](contracts.md#construction-and-unwinding) initializing a local, a
class with a [base](contracts.md#base-subobjects) whose members it does not hold as its own,
a union, an unmodeled member or a user-provided
destructor, except a local whose [destructor](contracts.md#destruction) is verified,
assigning a struct while an element of it is
selected at a term; `a.operator=(b)` spelled as a member call; and a `pure`
function whose body assembles a struct value, which is not a definition a
contract may unfold. `e2e_struct_values` runs each accepted flow and
`negative_struct_values` refuses each false claim through one.

A structured binding (CONSTRUCT-112, `TRUST.md` TCB-AGGREGATE-004) of a class
of the program's own or of a built-in array is modeled as C++ defines it: `auto
[a, b] = e;` declares an aggregate local of its own, copied from `e` as any
copy is, and `auto& [a, b] = e;`, `const auto& [a, b] = e;` and `auto&& [a, b]
= e;` of an object name the object `e` designates, which must be a local, a
parameter, or a member or element of one at a fixed place. Each name is then a
reference to the member or element its position selects, so every read, write,
loop and call through it reaches exactly that place of the copy or of the
original; a reference bound to a temporary names a new object, as a copy does,
and an object a verified constructor builds (`auto [a, b] = T(x);`) holds what
the constructor's postcondition states, as a constructed local does.
The write scans that decide which places a loop carries and which parameter
members a body follows resolve a name to its member too. A name bound to a
bit-field (`TRUST.md` TCB-AGGREGATE-005) designates the bit-field itself, of
the object or of the copy: a read through it is the bit-field's storage widened
to its declared type and promoted by its width, as a read of the member is; a
write through it is a store into the bit-field that owes that the width holds
the value, unsigned or signed; and a `const` reference given the name binds a
temporary holding its value (`e2e_bit_field_bindings`,
`negative_bit_field_bindings`). A standard pair, tuple or array gives
the names its components in order. Other library classes and programs
specializing `std::tuple_size` are refused, since `get` need not designate
those components. Also refused are a class with a base, a name bound to a bit-field
the model does not cover (a refined one, one wider than its type); a name bound to a
member that is an object of its own;
a decomposition with static or
thread storage, or of an object reached through a pointer or the implicit
object; a range-based for whose loop variable is a structured binding; and an
expression naming a binding with a side effect inside it other than its own
outermost one, which the walk ordering such effects would not see beside the
name (`e2e_structured_bindings`, `negative_structured_bindings`).

A type with a member this implementation does not model -- a floating-point
value on a target whose floats are not modeled (`SPEC.md` FLOAT-004), a union,
a base subobject whose members its class does not hold as its own -- is never
tracked as places, at any depth.
Its representation leaves that member out of its components, so the components
no longer stand at the positions an access numbers members by, and tracking the
object anyway once put the place of `s.b` where an access to `s.a` resolved: a
claim false at run time was proven (`negative/member_numbering_gap.cpp`). Such
an object's modeled members are still read by name, as projections of the value
it arrived with, until unsafe code runs, which may hold its address
(`fixtures/untracked_members.cpp`, `negative/unsafe_reach/places.cpp`).

## Refinement crossings

A value crossing from one refinement into another owes the target's predicate
like any other crossing, and the implication is proved rather than read off the
names: a stronger refinement enters a weaker one, the converse is refused with
the failing goal named, and two spellings of one predicate cross while two
arithmetically related predicates cross only because the kernel relates them.
Verification identity is what a refinement means, not how it is spelled.

A call that takes a pointer to non-const may write through it, so what the
caller knew about the pointee does not survive the call. A pointer is passed by
value, so the parameter keeps its own version while the storage it designates
goes stale; that distinction is what separates this from the by-reference case,
and missing it once let a contract promising a positive result verify while
returning zero. A pointee reached only through a pointer to const survives,
because writing through one is not something the callee may do.

## Reference parameters and returns

An object a parameter designates by reference is caller storage whose places
any write that may alias them gives a new version, so a member read after such a
write is of a value nothing states, and the object's post-state is what it holds
at return (VERIFIED-030, VERIFIED-031). A modeled record or array can
be followed member by member even when it carries a refinement. A write
through a reference must establish that refinement on the updated object
(REFINE-055, REFINE-060). As for the implicit object, a member is written
in place, a member call on it and a call handed it take each member's effect,
and a normal return hands back the value its members assemble (`TRUST.md`
TCB-AGGREGATE-003, `e2e_member_storage`). Any other is tracked as one place,
which is read and never written. Before this, the member was
read as the value it arrived with even after a write through another reference,
and a contract false at run time was proven (`negative/methods_reference_object_stale.cpp`,
`negative_verified_storage`).

A return whose value is a call states the post-state of each reference
parameter in the scope the call's result is in (`SPEC.md` VERIFIED-031). The
post-state was once stated before the call's result was in scope, so it named
the binder standing at its position then: `ensures (r == 5u)` was proven of a
function that never wrote `r` and returned a call whose result was 5, a
contract false at run time (`negative/post_state_after_returned_call.cpp`,
`fixtures/post_state_calls.cpp`, `negative_verified_storage`).

A refinement does not cross a translation unit on a declaration's word
either. An ordinary function's refined return is refused as evidence at the
boundary, including through a header, so the only way a refined value enters is
where its predicate was proved: in the unit itself, or in another unit whose
verification interface records the verified function's contract (TUBOUND-004).

The same membership checks cover partial-correctness bodies containing loops and
their callers, including unused refined locals. Corrupt or unresolved refinement
metadata fails closed.

A verified refined return can now supply the postcondition without a repeated
`ensures`. Ordinary refined-return declarations and unverified refined storage
are diagnosed explicitly. Refined fields and aggregates follow the construction
and update rules described above.
