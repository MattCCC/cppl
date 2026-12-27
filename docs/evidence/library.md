# Standard library models

[Implementation status](../STATUS.md#standard-library-verification-status)

## Library identification and operation coverage

`e2e_standard_library` checks the claims and their model dependencies,
runs the programs, then compiles and runs their erased projections with
Clang. `negative_standard_library` checks false claims, missing preconditions,
unsupported operations and conflicting header configurations.

The scalar models use the exact integer values for `std::cmp_*` and
`std::in_range<T>`, and the operand's native width for `bit_width`,
`bit_floor`, `has_single_bit`, `popcount` and the leading and trailing bit
counts. The six floating comparison predicates, including `isunordered`,
operate on two values of the same modeled format (TCB-LIB-015).

For libc++, the driver reads the unit's own header macros and binds
each dependent contract to a major release from 16 through 22 and
stable ABI 1. The dependency survives export and import. The tests
exercise the installed release and reject an unsupported release,
a different ABI and ambiguous headers (TCB-LIB-022).

The four sequence rows cover the verified subset in STDMODEL-010 through
STDMODEL-027 (RFC 0020). This includes dynamic-extent spans from C++20,
vectors with the standard allocator excluding `vector<bool>`, and
`basic_string<char>` with standard traits and allocator. Iterators, fixed
span extents and operations outside the subset remain unsupported here.
The separate memory safety profile has its own status under STDOBL-044.

The fixed product model for `std::array` covers the scalar element domain
of STDMODEL-010 and STDMODEL-011, subject to the 256-element expansion
limit. Reads and writes use the corresponding element place. A clause on
an array member selects its entry or exit value and owes the index bound
even when only one projection exists (`e2e_containers`, `negative_containers`).

Each type is recognized by its resolved identity, a template of the
translation unit's `std` seen through inline namespaces and through the `extern
"C++"` blocks a header such as libstdc++'s `<cmath>` first declares it in,
whatever order the headers are included in; a namespace named `std` nested in
another is not the library (`e2e_include_orders`, `negative_include_orders`). A
`vector`, `string` or `span` is an abstract value whose one observation is its
length; `size()`, `length()` and `empty()` read it in a body and in a contract
alike. Its elements are places of the storage it owns or views, and every
subscript owes `i < size()`, proved by the kernel, where the
element place is formed. A `std::array` has `N` element places. At zero extent
the local holds an empty product. It can be copied and compared. Its
initializer is evaluated and every subscript is refused (`e2e_containers`,
`negative_containers`, `negative_sequence_boundaries`).
Construction (default, a list, a count, a fill, a string literal, a copy, a
move), `push_back`, `pop_back`, `clear`, `reserve`, `append`, `+=` and
assignment are trusted library summaries over the length, supposed at the call
as a callee's postcondition is; `pop_back` owes a non-empty vector. A
refinement written as a template argument is its base type in the C++ type, so
`std::vector<Positive>` is `std::vector<unsigned>`; written as the element type
of a `vector` local it is a content invariant of that local's storage
(`SPEC.md` STDMODEL-020). A value entering an element of such a local owes the
predicate, a copy or move into it owes it of every source element, and a read
supplies it only for a local whose writes were all modeled. A refined container
is never handed to a call that may write it: not by mutable reference, not
through a writable span or data pointer.

## Storage generations and invalidation

Every operation that may reallocate, shrink, replace or move from a
container's storage gives it a new storage generation (an element write does
not, and the end of the owner's lifetime is not a generation but the end of
every view, which the scope rules for spans enforce): an element place formed
before is not matched again, and a span local or element reference formed
before is refused where it is used after, naming the operation. A loop that may
do this gives the container a fresh generation at its head. A span parameter
needs `readable(s)` or `writable(s)`; a verified call owes it, and refuses a
span or `data()` of a container it also passes by mutable reference, and an
element it also passes by mutable reference beside a writable span or `data()`
of the same container. `data()` is modeled only as such a capability argument,
over the length; a capability over zero elements says nothing of its pointer,
and `writable` of `const` elements is refused where it is stated.

The `container_results.cpp` and `container_views.cpp` cases in
`e2e_containers` and `negative_containers` cover string fills, verified
calls initializing owners, their effect on existing views and conversions
to a span of const elements. A result supplies no element refinement, and
two references that might name the same owner cannot be assigned to each
other. The tests check trust reports and execute the erased programs.
`unit_abi_snapshot_test` and `e2e_cross_feature` cover the case where
Clang instantiates a storage constructor's exception specification in only
one unit.

The model follows `std::pair` and `std::tuple` component by component
(STDMODEL-001, CONSTRUCT-112). It covers construction, conversion, copying,
return, reference arguments, structured bindings and reads and writes by
`std::get` or pair member. Equality and inequality of two values of the
same pair, tuple or array type compare their components, down to integers,
Booleans and supported scoped enumerations. Reference components,
`std::tie`, unmodeled comparisons and a `get` directly on a freshly made
pair are refused (`e2e_library_values`, `negative_library_members`).

## Sum types and model dependencies

The models of `std::optional`, `std::variant` and `std::expected` implement
STDMODEL-003 through STDMODEL-005 for scalar payloads (integers, modeled
floating values, `bool` and enumerations), supported structs, arrays and
nested values copied memberwise and destroyed without user code.
The summaries rely on TCB-LIB-012 and TCB-LIB-013. A value is
one place whose projection 0 is its state, the signature the case providers
split on. `has_value()`, the contextual conversion to `bool`, `index()` and
`std::holds_alternative<T>` observe the state in a body and in a contract. `*o`,
`o.value()`, `o->m`, `*e`, `e.value()`, `e.error()`, `std::get<i>` and `std::get<T>`
read a payload through a trusted summary that owes its state where the path
reads it, which the kernel proves or the function is refused; a struct payload
is stated member by member. A contract clause, a loop invariant and a
refinement predicate read a payload as its projection, owing its state where
the clause evaluates the read, under the operands that select it. `value_or` and `error_or` give the payload or the value
given in its place. `==` and `!=` compare one with `std::nullopt`, a payload,
`std::unexpected(e)` or another value of its type. Scalar comparisons
include integers, `bool`, supported enumerations without user comparisons
and floating values. The two zeros compare equal and a NaN compares
unequal to itself. For like sum types, equality can descend through
standard products, arrays and sums of built-in scalars, comparing only
active payloads. Each compared sum has at most eight payloads.
`valueless_by_exception()` is read too.
Construction
from a payload, a braced list of a struct payload's members, `std::nullopt`,
`std::unexpected(e)`, nothing, a copy or a move, assignment of the same, construction in
place (`std::in_place`, `std::in_place_index`, `std::in_place_type`, `std::unexpect`,
`std::make_optional`, and `emplace` with one argument for each member of an aggregate),
`swap` of two values, and `reset()` are trusted summaries giving the place a new version
through the one write of tracked storage, so a stale payload fact, a write
through a reference, a write in a loop and a write in a callee are all seen. A moved-from
value keeps its state and its payload. A payload itself is written by `*o = e`, `++*o`,
`o->m = e` and `std::get<i>(v) = e`, which owe that it is held and keep the state and the
other members. `std::expected<void, E>` is modeled. A
variant's alternative is chosen by index even for repeated types.
Type-based selection requires exactly one match, including cv-qualifiers.
The sum operation suites cover `emplace<I>` followed by a write through
`get<I>`, a postcondition on the new state, and a read at a stale index.
A payload of an optional or an expected given another integer type is converted as an
initialization converts it, owing what that conversion owes. Refused: an ambiguous type,
any other payload conversion, comparing user-defined struct payloads, writing a payload inside
a payload (`**o = 5`), writing one member where the member or the whole states a refinement,
`swap` where the program declares its own for a payload, monadic operations, a pointer
payload, a payload copied by code of the
program's and a reference into a payload. A floating `value_or` or
`error_or` in a clause can feed a comparison or classification.
The fallback expression must be defined even when the payload is held.
An optional, variant or expected member of a record is one place. A
method can reset an optional member. A caller then needs evidence that
it holds a value again before reading its payload. The same guard is
required for an expected member, including through a reference. A
constructor needing an unverified member constructor, a binding to the
sum member itself, nested braces for a struct payload and a default
member initializer calling an unmodeled function are refused
(`e2e_library_values`, `negative_refused_twins`, `negative_sum_type_operations`,
`negative_library_members`). A payload type written with a refinement
that would disappear in the specialization is refused at the boundary
(`negative_refined_payloads`). Each claim that reads or establishes a
payload is listed under `Library-model-dependent claims`. Observing
only the state does not require the payload model.

Every claim resting on a function that uses a container, directly or through a
call, is listed under `Library-model-dependent claims` and never counted
assumption-free. Across translation units the list is complete: a verification
interface (format version 2 onwards) records with each contract the models its proof
used, in its declaration, its body and its callees, and every unit that
imports it carries them on, so a claim proven through an imported contract
names each of them with the record it arrived through (`TRUST.md`
TCB-LIB-010). An interface of the earlier format, which could not say, is
refused, and so is one naming a model this compiler does not have. A range-based `for` over a modeled container is verified (`e2e_range_for`); iterators named in the body, `at`, `front`, `insert`, `resize`,
`emplace_back`, `subspan`, `std::string_view`, static-extent spans, custom
allocators, `std::vector<bool>`, element types other than integers, modeled floating types and `bool`,
and refined element types anywhere but a `vector` local (parameters, results,
spans and `std::array`) are refused. A `std::array` a reference designates, or
one a member of the implicit object holds, is its `N` element places, each
caller storage, read and written at a term within its extent. A clause reads the
element of a reference parameter or a member of the implicit object in the
state the clause describes. A member subscript can be constant or a single
symbolic index, including in `old`. Nested symbolic receiver paths are refused. A contract
reads no element of a `vector`, `string` or `span`, so `ensures (v[result] ==
key)` is refused by name: the model keeps of one only its length, and stating
its contents would take library summaries of what each operation does to them,
which are not part of this subset (RFC 0020 §2). An element or a dereference read in an `if` or loop condition, or in
an arm of a `?:`, `&&` or `||` that is returned, declares one local or is
assigned, or that stands inside such a statement's value, a call statement or
a returned value as an operand or a call's argument, is formed where it is
evaluated, and owes its bound or capability only on the routes that evaluate
it (`e2e/conditions.sh`). A container handed to a verified call by value is copied into the
parameter, and the caller's is unchanged. A signed index is bounded as the
size-type value C++ converts it to, and dividing by a length owes it non-zero,
through the machine-arithmetic rules (`SPEC.md` ARITH-008, ARITH-009). A signed
index of a built-in subscript, which C++ does not convert, owes `0 <= i && i <
n`: it was once owed `i < n` alone, which a negative index satisfies, and a
contract false at run time was proven (`TRUST.md` 36.4, `negative_negative_indices`). The same
claims verify against libc++ and libstdc++, and the erased program is the same
code as its hand-erased twin (`tests/e2e/containers.sh`).

## Local smart pointers

Local `std::unique_ptr`, `std::shared_ptr` and `std::weak_ptr` handles
can be empty or track scalars created by `make_unique` and `make_shared`.
The model tracks moves, copies where available, reset, assignment, swap,
discarded `release()`, shared writes, strong counts, expiration and
`lock()`. Dereference requires a live owner. The handles must stay in
the function's outer block. Escaping borrows, raw adoption, aliasing
constructors, custom deleters and concurrent ownership are refused.
The model assumes conforming allocation on normal return and makes
no leak-freedom claim (TCB-LIB-021, STDOBL-024 through STDOBL-026).

The following families remain refused by name at the use, reached or
not (`negative_unmodeled_library`, `negative_fail_closed_adversarial`):
`std::deque`, `std::list`, `std::forward_list`, the ordered and hashed
associative containers, the container adaptors, `std::mdspan`,
`std::string_view`, `std::function`, `std::move_only_function`,
`std::reference_wrapper`, `std::filesystem`, `std::chrono` and `std::pmr`.
Unsupported algorithms and ranges are also refused.

`std::count`, `std::equal`, `std::is_sorted`, `std::lexicographical_compare`
and their ranges overloads read whole named local or by-value `std::array`
objects of up to 64 scalar elements. Iterator pairs must name the same
object. Three-iterator `equal` requires a sufficiently long second range.
The C++23 ranges models also cover `contains`, `starts_with` and
`ends_with` when available. Ordering excludes floating elements.
User comparisons, projections and stored iterators remain unsupported
(STDOBL-043, TCB-LIB-015).

## Comparison functions

`std::clamp(v, lo, hi)`, without a
comparison, over one standard integer type other than `bool` and the
character types of a stated encoding, is a trusted summary of the value
[alg.clamp] states (`TRUST.md` TCB-LIB-015). It is recognized by its resolved
identity in the translation unit's `std`, as the sequences are; its
precondition `!(hi < lo)` is owed where each call is evaluated, so a call in a
contract clause is refused; and every claim resting on it is reported as
resting on the std::clamp model, never assumption-free (`e2e_clamped_values`,
`negative_clamped_values`).

`std::min` and `std::max` of two values or of a braced list of at most 16, and
`std::midpoint` of two integers (C++20), are modeled the same way over the same
integer types, and each claim names the model it rests on. They owe nothing
where they are called. `std::min` and `std::max` of at most four values may also
stand in the contract and the loop clauses of a verified function; `std::midpoint`
may not. A Law, a proof, a refinement type and a trusted memory assumption may
not call any of the four, because their reports do not name a library model
(`e2e_library_values`, with refused twins in `negative_refused_twins`). Still
refused for all four are a reference bound to the result and the overload
taking a comparison. The midpoint model excludes pointers.

In a body, a direct `std::swap(x, y)` exchanges two named integer
objects. A direct `std::exchange(x, y)` stores the value of `y` in
`x` and returns the previous value of `x`. The replacement can also
be an integer literal. The arguments must have the same nonvolatile
standard signed or unsigned integer type. The verifier checks the
entry values before applying the library model and reports each
dependency, including in an importing unit.

A body can also use `std::gcd` on two values of the same standard signed
or unsigned integer type when Clang can evaluate both operands or the
second operand is a constant zero. The bridge checks the resolved library
declaration. Each remainder, the final zero and the representability of
both magnitudes must prove at the call site. A clause cannot call this
model (`e2e_standard_library`, `negative_standard_library`, TCB-LIB-015).

Floating min, max and clamp require ordered values, and clamp requires
ordered bounds. The numeric models include `std::isnan`, `std::isinf`,
`std::isfinite` and `std::abs`. Integer magnitude must fit its result
type. Clang supplies the values of supported `std::numeric_limits`
constants, `INFINITY` and `NAN` (`e2e_numeric_functions`,
`negative_numeric_functions`, TCB-LIB-015).
