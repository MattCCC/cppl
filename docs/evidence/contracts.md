# Contracts, classes and lifetime

[Implementation status](../STATUS.md#contracts-status)

## Invariants and cross-unit contracts

The [contract table](../STATUS.md#contracts-status) covers the verified C++ subset. CLASS-015 and CLASS-016
require refusal where object identity, lifetime or dispatch cannot be
established. The restrictions on each form are listed below.

`invariant (I)` on a verified function appends `I` to both ordinary
contract predicates (CONTRACT-016). The same statement can be written
with explicit conjunctions in another unit. `e2e_contract_boundaries`
checks both spellings, templates, quantified binders, receiver updates,
exceptional exit and erasure in the supported language modes.
`negative_contract_boundaries` checks missing entry evidence, failed
preservation, undefined exit expressions and conflicting declarations.

The weakest-precondition engine folds assignments, guards, call results
and fresh versions backwards over each typed path prefix. All paths are
required, with loop cutpoints for induction and separate checks for
termination. The result is a set of obligations for the kernel. See
`e2e_verified_paths`, `e2e_verified_loops`, `negative_verified_calls`
and the `wp-result-substitution` mutation.

For the admitted bodies, preconditions enter at the parameters' initial
versions. Each return owes the postcondition at its own versions. Loops
owe their invariant on entry and every back edge, including a `continue`.
A call must establish the callee's preconditions before its post-state
can contribute facts. For a method these include the receiver's current
members. `e2e_verified_calls` exercises all four together, including
a quantified postcondition after a receiver write. Equalities in guards
can suggest arguments to `forall`. Every guard and every elimination
still requires evidence checked by the kernel (TCB-PRODUCER-001).
`negative_verified_calls` rejects a missing guard, a stronger call
requirement and a claim about a stale field. `unit_automation_compositions_test`
checks that no argument captures an eliminated variable. The limits on
dispatch, construction, destruction and cross-unit reuse are listed separately.

Both units also identify the canonical C++ signature (TUBOUND-004).
The statement digest includes the adjusted parameter and result types,
exception specification, calling convention, receiver and direct layout
observations. Aliases, parameter names and top-level qualification of
by-value arguments can differ. `negative_cross_tu` pairs those declarations
with incompatible same-width results, C-linkage parameters, exception
specifications and reordered fields in C++17, C++20, C++23 and C++26.
`unit_abi_snapshot_test` compares the same observations across five
targets. An unidentified concrete external definition is refused before
it can escape the erasure comparison. The interface still relies on the
producer and the provenance conditions below.

A verified function declared in one translation unit and defined in another is
verified where it is defined, and used where it is only declared through a
verification interface (`SPEC.md` Annex L.2.1, TUBOUND-002 to TUBOUND-014, RFC
0017). `cppl --cppl-emit-interface=<file>` writes one for a unit that verified
and produced its object: every contract it proved for a function with external
linkage, by Clang's USR, with a canonical identity of what the contract states,
whether it is total, and, each category apart, the trusted laws,
standard-library models, unsafe blocks, runtime validation sites and contracts
of other units its proof rests on, with a verification-result identity covering
all of it. Interface format 6 preserves the owning function and probe offset
of each validation across units and carries external definitions for link
comparison. The reader refuses versions 1 to 5.
`--cppl-import-interface=<file>`, repeatable, makes a
unit's contracts available to another. The consumer never reads a proposition
from the file: it states the contract from its own declaration and uses a record
only when the statement identities agree, so a stronger postcondition, a weaker
precondition, another overload, another specialization or another request to
terminate is refused, and so is a pure function the contract reaches, at any
depth, defined otherwise or guarded by other preconditions; a declaration's
measure crosses only as the request to
terminate, so another measure proving the same total contract is the same
contract there. A record is named by those resting on it through an identity of
its result by meaning, which rewording its name or description does not change.
An interface written by another compiler release, under another verification
semantics, identified by a declared version and by a digest the build computes
from the verifier's semantic sources, or under another kernel, core, Clang,
language mode or target, one naming a library model this compiler does not have
or a model under another name, or one whose unit's files changed in content since it
was written, is refused whole, while one from another build of the same release
and sources, one whose sources were only touched, and a copy at another path
are used; so is a malformed, truncated or integrity-failing one, two interfaces
recording different verification-result identities for one function, and a
record whose own dependencies are not imported with the identities they were
proven with. A claim resting on an
imported contract is PROVEN relative to that record and reported with it and
with everything its proof rested on, transitively, every category complete and
mutation-checked at each step (`TRUST.md` TCB-XTU-011); it is never listed as
assumption-free, however little its records rest on. Totality crosses as recorded, and a cycle of verified contracts
that crosses a unit is refused wherever it lies. Nothing here re-checks another
unit's proof: the interface and its provenance are artifact and reuse TCB
(`TRUST.md` 31.1), the integrity digest is unauthenticated, and a deliberately
edited interface whose digest is recomputed is not detected. The object
linked is bound to the interface imported (`SPEC.md` Annex L.2.2, BIND-001 to
BIND-008, RFC 0032 CLI-030): each interface names, by SHA-256, the object its
compile wrote, and each record that object and the native symbol defining its
function there, written only for a function the object defines once as code;
each names the records its unit's claims rest on. A compile relying on
imported records reports that reliance as conditional, in text and JSON. A
link cppl drives with `--cppl-import-interface` checks, before the native link
runs, that each interface is bound by digest to an object it names, that each
record is defined by that object and by no other input, and that every record
a linked unit relies on is held; a rebuilt, replaced, swapped or missing object,
a missing binding, an undefined or interposed symbol, a tampered interface, a
response file and an unreadable input each refuse the link, in three standards
(`e2e_link_binding`, `negative_link_binding`; `TRUST.md` 31.2, TCB-BIND-001 to
TCB-BIND-005). Records are bound in ELF, Mach-O and COFF objects alike, each
format's weak definitions read as weak, and an inline function or an
instantiation of a template has no record, while an explicit specialization
has one (`negative_link_binding_formats`, on any host). A
library build cppl drives with `--cppl-emit-interface` and the units'
interfaces (`--emit-static-lib`, `-shared`) writes the library's interface:
the library and every object it was built from, by SHA-256, each record bound
to its object, an archive read back member by member, a shared library's
records of functions it does not export marked so and used only through the
library's own records, and only the records relied on outside the library
named; a link against the library checks it as it checks an object, an
archive member by member. Another library, one rebuilt after binding, a
missing binding, an undefined or interposed symbol, a tampered interface, a
foreign, absent or duplicated archive member, a member not defining its
record's symbol, an unexported record bound to an archive or used for a call,
and a library build whose units are not
the objects bound, were verified under different configurations or from
different content of one source each refuse, in three standards, on ELF hosts
(`e2e_library_binding`, `negative_library_binding`, `unit_archive_test`);
elsewhere those tests are skipped. A single command with imported
interfaces can compile sources to objects and validate those objects with
the other link inputs before invoking the linker. The result appears in
the text and JSON reports (`e2e_one_step_link`, `negative_one_step_link`).
Frameworks, XCFrameworks and DLL import libraries are unsupported for
validated links. `cppl-lsp` imports the interfaces a
document's `compile_commands.json` entry names, read and checked by the same
code as the CLI's, and names the imported contract beside the verdict of every
claim resting on one (`lsp_interfaces_test`).

A function's header declaration and its definition may both be marked
`verified` and state its contract, as a definition whose body states loop
clauses must be; the two must state the same contract, compared by meaning, or
the function is refused (`SPEC.md` TU-003).

An attribute by which Clang assumes a fact nothing proves is refused on every
declaration of a verified function and on a closure a verified body calls:
`noreturn`, `const`, `pure`, `nonnull`, `returns_nonnull`, `malloc`,
`assume_aligned`, `alloc_align` and `alloc_size`. `cleanup` on a local of a verified
body is refused too (`SPEC.md` DECLCOVER-021, `negative_verified_functions`). An
attribute that asserts nothing, such as `nodiscard` or `noinline`, is kept.

A call relying on a default argument of a verified or pure function is
verified with the default evaluated where the call stands, exactly as if the
caller had written it there (`SPEC.md` R.16, CONTRACTCOMP-002, EDGECASE-038,
`TRUST.md` 13): the callee's contract is
instantiated at the default's value, its precondition and each refined
parameter's predicate are owed for that value at the call, a call the default
makes owes its own precondition there, a recursive call relying on one descends
by its value, and a contract clause relying on one states the clause at it. The
default is no part of the contract. The declarations a verified function's
clauses are read back from restate its parameter list without the defaults,
every comment, attribute and name kept, and elaboration reads a clause only from
one whose parameters are the function's own; the program and the analysis text
keep the function's declaration as written. A default is evaluated only by a
call relying on it, so one that violates the precondition or the refinement is
refused at the verified call relying on it, never at the declaration, and an
unverified caller relying on it is as unverified as one writing the value out.
Across units a caller relies on its own declaration's default: a contract's
identity in a verification interface depends on no default, so a declaration
stating one matches a definition stating none. Refused, each by name: a default
the bridge cannot evaluate at the call, such as one reading a mutable global, naming the
parameter and the function whose default it is; a default calling a function
that is not pure, naming that function and the default; a reference parameter's
default, which binds storage the call does not name; a default whose end
depends on lookup Clang has not done when the declarations are written, a comma
after a `<` it leaves open as in `first<1, 2>()`, until it is parenthesized; and
a ghost initializer relying on a default with an effect or a call that is not
pure (`e2e_default_arguments`, `negative_default_arguments`,
`unit_default_arguments_test`, `default_arguments` in `e2e_erasure_equivalence`).

## Nonvirtual members

A non-virtual member function is verified with its implicit object
(`SPEC.md` CLASS-008 to CLASS-015, `docs/rfcs/0018-verified-member-functions.md`).
The object is a receiver place, and its modeled scalar members, members of
members and elements of member arrays are places projected from it; this
implementation lowers them to reference parameters before the written ones, so
a member function is the same verified callable a function is and no part of
the verifier is specific to it. A `const` member function binds the places
`const` except through a `mutable` member, and a `const` reference, pointer or
implicit object whose object holds one at any depth, in a base, a member or an
element, is taken to write it (`SPEC.md` CLASS-009, `e2e_const_access_paths`,
`negative_const_access_paths`); a ref-qualifier constrains only which
objects the call may be made on, so `std::move(o).f()` is a call on `o`. The
places relate to every other access path by the common alias model, with no
type-based argument: a write to a member keeps a sibling scalar member's facts,
and a write through a reference or pointer, a call's write and an unsafe block
take away what they may reach. A call gives a post-call version to each place
the callee may write and to each it only reads that may be one it writes, of
which only the callee's `ensures` is known; a place no write of the call can
reach keeps its version. A refined member is charged its predicate where each
value enters it -- an assignment, a write through a reference that may be it, a
call's effect -- and not again at the return; a version no route charged, such
as one an unsafe block left, is charged where the function returns
(`SPEC.md` REFINE-060 to REFINE-062, `TRUST.md` TCB-OBJ-009). This applies to a
refined reference parameter of any function alike. The object a pointer
parameter designates is a receiver, reached under `readable(p)`, and
`writable(p)` for a call that may write. Recursion, loops, ghost state and case
splits work in a member function as in a function; a static member function is
a function, and a `static pure` one is a definition a contract may use. So
is a `verified pure` member reading its implicit object, which it hands back
unchanged, and one taking its object as an explicit parameter; a clause applies
one on the implicit object or on a parameter passed by value, and a call on a
reference parameter in a clause is refused by name.
`fixtures/verified_methods.cpp` pins each accepted form with the refused half
of its matched pair beside it (`negative_verified_methods`), and
`fixtures/equivalence/methods.cpp` pins that a class with verified member
functions compiles to the same code and the same symbols as the class written
without them.

The ordinary decl-specifiers C++ admits among a return type -- `static`,
`inline`, `constexpr` and the rest -- may follow `verified`, before or after
the type, `verified static unsigned f()` or `verified unsigned static f()`;
they do not decide whether `verified` is a specifier (WORD-015), they stay on
the declaration as written, and `result` has the type without them. A C++L
modifier after one of them is refused by name: `pure` follows `verified`
directly (`GRAMMAR.md` 6, 7) and `unsafe` is never combined with it
(UNSAFE-002). For a non-template definition with a deduced result
(`auto` or `decltype(auto)`), the probe must agree with the type Clang
deduces, including its width. A void function has no `result`. An
unnameable type and deduction of a verified template's return type are
refused (`deduced_results.cpp`, `negative_deduced_results`,
`negative_refused_declarations`). An explicit trailing return type
after qualifiers gives `result` that type. A static member function named through an object,
`o.f(x)`, is the call its class names: C++ evaluates the object and discards
it, so the object must be one whose evaluation does nothing -- a variable that
is not thread-local, a parameter, a member of one named with `.`, the implicit
object, or a temporary `T{}` of a class with no member, base, constructor or
destructor -- and any other, such as a call's result, an element or a
conditional, is refused by name rather than dropped (CLASS-012, CLASS-015;
before, the object was dropped whatever it was, so a write its evaluation made
was lost). In C++23 a static `operator()` or `operator[]` written on such an
object, `Twice{}(x)` or `next[i]`, is that call too, its arguments the ones
after the object (CONSTRUCT-056, CONSTRUCT-061); a variadic one and a static
lambda's are refused by name. A member function with an explicit object
parameter of the class's own type, `this C& self`, `this const C& self` or
`this C self`, is a function whose first parameter is its object: `o.f(x)`
hands `o` to that parameter as any argument is handed to its parameter, and its
contract reads the object through the parameter's name (CLASS-003); an object
written as a temporary or a cast, `C{v}.f()`, is refused as such an argument
is. A deduced explicit object such as `this auto& self` is checked at
instantiation when Clang can resolve the object and the probes pass the
erasure checks. `fixtures/member_specifiers.cpp` (in every supported standard) and `fixtures/
member_forms_cxx23.cpp` (C++23) are proven by `e2e_member_forms`, which runs
the program and its erased text against each other, and `negative_member_forms`
and `negative_operator_calls` refuse each false claim and each unmodeled form
(`TRUST.md` TCB-OBJ-014, TCB-OPERATOR-001).

## Virtual functions

A virtual function is verified against its own contract like any member
function, and each of its overrides, whether it says `override`, `final` or
nothing, is checked against the contract of every function it overrides by two
kernel obligations: under the base's precondition the override's precondition
holds, and under the base's precondition the override's postcondition implies
the base's, at every state the call may leave (`SPEC.md` CONTRACT-014, CLASS-016
to CLASS-018, `docs/rfcs/0025-virtual-functions.md`). A pure virtual function
with no definition states a contract its overrides are checked against and is
no claim of its own. A call dispatched through a base, by reference, by pointer
under `readable(p)` or on the object a member function runs on, owes the static
type's precondition and supposes its postcondition, and its path relies on the
contract of every override the call may run, so the trust closure and the
totality of the caller follow each of them. The override set is Clang's
resolution of the whole translation unit, local classes included (`TRUST.md`
TCB-DISPATCH-001). The world is closed only where the unit sees every override:
a dispatched call is refused unless the function or its class is `final`, the
class has internal linkage, or the call shows the dynamic type of its object -- a
variable, a parameter passed by value or a member holds it, or a constructor or a
destructor of its class runs on it -- and refused when a class template may override it in
a specialization, when an override is not verified, or when one has unsafe code
that may write its object; a call naming its target by qualification is the
statically bound call it is. A virtual function may write its object and have
`mutable` members: each override may write only what the function it overrides
may, place by place, so a write to a member the base does not have is refused. It
may state a measure, a pure virtual one included; each override then states one
with as many components that is at most the base's, the requirement to terminate
passes to every transitive override, and recursion a dispatched call closes is
verified when each override in the cycle has a measure, descending against the one
of the function named; an override that states none is refused (CONTRACT-015,
CLASS-021, TERMINATION-007; `e2e_termination_definedness`). An override that writes a
base member the overridden body never writes, though it may, is accepted, and a caller
supposes nothing of that member. Effects and measures across overrides are
`IMPLEMENTED` for closed dispatch (CLASS-021). The `sequenced_calls` tests
exercise a compound update through two levels of overrides with mixed
natural and machine measures. They reject a result computed from the value
before dispatch. Every storage capability an override requires must
match a grant on the mapped base parameter, including kind, null guard
and extent. The supported counts are matching parameters or equal
typed integer literals. Unestablished inclusions and `pure` on virtual
functions stay refused (CLASS-018). `fixtures/virtual_functions.cpp` and
`negative_virtual_functions` pin each accepted form and each refusal, and
`fixtures/equivalence/virtual_functions.cpp` pins that the program keeps its
virtual tables, symbols and code.

## Construction and unwinding

Every component of a constructor's `decreases` clause observes its entry
state. A measure that reads an uninitialized member is refused, including
an inherited member in a delegating constructor. A destructor can measure
the member while it is alive on entry (`e2e_constructors`,
`negative_constructors`, CONTRACT-011, CLASS-019, TERMINATION-008).

A constructor the program provides and marks `verified` is verified against its
contract. Its precondition reads only its parameters, and its postcondition
describes the object it constructs (`SPEC.md` CONTRACT-011, CLASS-004,
REFINEOBL-007, COVERAGE-055, `docs/rfcs/0027-constructors.md`). One defined
outside its class is verified against the contract its declaration in the
class states, and `verified` on the out-of-line definition is refused as on any
member function's (CONTRACT-005). Its members are initialized in the order C++ runs
them, whatever order the mem-initializers are written in: each data member in
declaration order from its mem-initializer, else from its default member
initializer, else by the default initialization C++ selects. A default
constructor for a base, member or element owes its precondition even if no
initializer names it. A scalar without a value stays uninitialized. A
member of class or array type a braced list initializes, `m{a, b}`, takes each
of its members from the list as a local of its type does, one the list leaves
out from its default member initializer, else the zero of its type.
Each member starts indeterminate, with the flag of a default-initialized local
(DEFINEDBEHAVIOR-010), so a mem-initializer reading a member declared after it
owes an assignment nothing made, and a refined member owes its predicate where
it is initialized. What a construction initializes is its summary to callers:
the members a mem-initializer or a default member initializer gives a value,
and those its body may write. The constructor owes each of them assigned on
every path by which it returns, a refined member it leaves out is charged its
predicate there and fails, and its postcondition may read no other member. A
construction in a verified body, `T t(a);`, `T t{a};`, `T t = T(a);` or `T t;`,
is a call whose implicit object is `t`: the caller owes the precondition and
supposes the postcondition, each member of the summary is assigned afterwards,
and every other one holds an indeterminate value a read owes a write before. A
constructor defined in another unit initializes nothing a caller may suppose.

A constructor may delegate to a verified constructor of its class, and may
initialize a direct base that is nonvirtual by a braced list,
by value-initialization or by a verified constructor of the base, each defined in
the unit (`SPEC.md` CLASS-019). The constructor called is a call on the matching
places of the object; what it leaves uninitialized the caller still owes. The
arguments are scalar expressions without side effects over the constructor's own
parameters, without reading the object, and at most 32 constructors delegate in a
chain. An argument may also read a constant of static storage and call functions that
write no storage and run on no object, each owing its precondition there and stating what
its contract states; a default argument such a call relies on is evaluated as if written
there and may do the same. One that reads the object, writes, or reads a global that is
no constant, whose value any code may change (CONCUR-002), is refused
(`e2e_constructor_argument_calls`, `negative_constructors`).

A constructor may throw, hold a `try` statement and call what may throw. An
exception leaving its body destroys the members and bases it constructed, or the
whole object where it delegated, each destructor owed its precondition there; the
postcondition is owed on normal returns only (CLASS-004, EXCEPT-001,
`fixtures/constructor_exceptions.cpp`). A member of class type may take the whole value
of another object or of a call, and a reference parameter keeps its value through the
writes of the members, since it designates no part of the object under construction
(`fixtures/constructor_parameters.cpp`).

Each mem-initializer runs as a full-expression. Its effects and supported
temporaries occur before the next initializer. Access to an unconstructed
member is checked even through a call. On exceptional exit only completed
subobjects are destroyed, in reverse order (`implicit_construction.cpp`,
`initializer_effects.cpp`, `initializer_exceptions.cpp` and their twins).
A final class can initialize a direct virtual base by a braced list or
a verified constructor. Virtual bases initialize before the nonvirtual
bases. Unwinding identifies each completed virtual base by declaration
(`fixtures/contract_boundaries.cpp`). Explicit virtual initialization in
an extensible class, unresolved construction order, effectful base
construction with indirect virtual bases, inherited, copy and move
constructors, unverified delegation,
delegation alongside other initializers, untracked members and unsupported
array initializers are refused. The model also refuses a member
call on the object under construction, or a use of `this` as a value, in an abstract
class, where it may reach a pure virtual function (CLASS-015).
A temporary a verified constructor makes, `T(a)` or `T{a}`, may be passed
by value or by reference to const, returned, assigned, thrown, tested in a condition, read
member by member and called on, and an argument may be converted to one. It holds what the
constructor's contract states, and a member the constructor left without a value may not be
read (`fixtures/constructed_temporaries.cpp` and its refused twin, `negative_constructor_adversarial`).
Temporaries requiring a program-defined destructor remain unsupported.
`fixtures/constructors.cpp` (`e2e_constructors`, in every
supported standard) and `negative_constructors` pin each accepted form and each
refusal, and `fixtures/equivalence/constructors.cpp` pins that every
constructor keeps its mem-initializers, its signature and its symbol.

## Destruction

A destructor the program provides and marks `verified` is verified against its
contract: its precondition reads its object, alive on entry, and its
postcondition reads a member only as `old(...)`, the value it held on entry,
since the object's lifetime has ended where the destructor returns (`SPEC.md`
CONTRACT-012, CLASS-005, COVERAGE-056). A local of its class is destroyed where
its lifetime ends: at the end of the block that declares it and at each
`return`, `break`, `continue` and forward `goto` that leaves that block, after
a returned value is computed, and several together in the reverse of the order
they were declared (STMT-008); a label before its declaration opens no scope
of its own, so a labelled declaration's local is the block's ([stmt.label]).
Such a local is initialized by a braced list,
written `Lock lock{0u};` or, from C++17, `Lock lock = Lock{0u};`, which forms
no temporary (C++ [dcl.init]); before C++17 the second copies a temporary that
is then destroyed, and stays refused. Each destruction is a call: it owes the
destructor's precondition at the values the object's members hold there, hands
it each member as a read, so a member left indeterminate until then owes an
assignment (DEFINEDBEHAVIOR-010), and supposes its postcondition.

Members, array elements and bases whose verified destructors run code are destroyed
with the object, in C++ order: the object's own destructor, its members from the
last declared, its nonvirtual bases from the last declared and, for the complete
object, each virtual base once (`SPEC.md` CLASS-020). Each is a call that owes its
precondition, and a destructor's contract describes the state after its own members
and bases are destroyed. The object is refused whole where one step cannot be
modeled: a destructor that is deleted, not verified or whose unsafe code
may write, the destruction of a library class, a union or a template specialization
that has effects, more than 256 elements of an array, and a provided destructor of
an intermediate base whose complete-object contract includes effectful
virtual cleanup. Where skipped virtual cleanup runs no program code,
an intermediate destructor can run on its unique receiver leaves.

A virtual destructor runs, like any other, where an object of its class ends, and a base
may have one, defaulted or verified. A verified one is checked against each verified
destructor it overrides, through those C++ generates; one that is not verified is
refused where it is declared, and so is a class whose generated destructor overrides a
verified one and runs another beside it (CLASS-017). Nothing in verified code destroys an
object by dispatch. A `delete` is refused (`fixtures/polymorphic_bases.cpp`,
`negative_virtual_functions`).

A parameter passed by value whose class, or a member or base of it, has such a
destructor is the function's own object, alive from entry: the function owes the
destructor's precondition wherever it ends, at each return, past its last statement and
where an exception leaves it, at the values the parameter's members hold there, private
ones included (CLASS-020). A call initializes the parameter by an implicit copy or move
of an object the caller tracks, or from a braced list, and owes nothing for its end.
Another argument of the call that may end by an exception is refused by name, as is a
callee that is not verified. The elements, members and bases a braced list initializes
before one that may end by an exception are held to the same rule: such an exception
would run their destructors where nothing shows the precondition (`Pair p{Guard{1u},
Guard{h(x)}}`). A parameter of a standard library class is admitted, unread,
where its destruction runs none of the program's code: the containers and adaptors with
`std::allocator`, `std::unique_ptr` with `std::default_delete` of a type that shows what
its `delete` runs, and the exception classes, over such types. Refused: a standard
wrapper of a class with a destructor of the program's, `std::shared_ptr` and every other
class that erases what it owns, and a program's allocator or deleter
(`e2e_passed_objects`, `negative_struct_values`).

Refused by
name: a destructor that may throw, or that calls a function which is neither declared not to
throw nor a verified one shown not to, unless a handler catches the exception,
since a destructor is declared not to throw (DEFINEDBEHAVIOR-026); a local of such a class declared by an
init-statement or a condition, of static storage, a temporary, a local copied from
another, a whole object reached through a reference parameter, and an explicit
destructor call. An exception leaving such a local's scope, by a `throw` or by
a call or other site of an expression statement, a declaration, a `return`, an
unsafe block or the condition of an `if`, a loop or a `switch`,
not shown not to end by one, runs its destructor as Annex K.2 states: each
place the statement may have written before the exception holds a value no
fact describes, and each destructor then runs, the latest declared first,
owing its precondition there (`e2e_exceptional_flow`,
`negative_exceptional_flow`, in every supported standard). A function is shown not to end by an
exception only where every site of its body is, as Clang declares it: a
standard-library operation not declared not to throw, such as `push_back`, is
one that may, whatever summary models its value (EXCEPTCONCUR-002;
`e2e_exceptional_flow`, `negative_exceptional_flow`). `verified` on a destructor defined
outside its class is refused (CONTRACT-005). A local of a class whose destructor is not
verified stays refused (CLASS-015). `fixtures/destructors.cpp`
(`e2e_destructors`, in every supported standard) and `negative_destructors` pin
each accepted form and each refusal.

## Base subobjects

A class whose bases each hold only data, none of them a base subobject of it twice,
with no two members, its bases' included,
of one name, holds every base's members as its own: each virtual base's once
and first, in the order the most-derived class initializes them, then each
other base's in the order Clang lays the bases out, checked against the
offsets Clang reports, then its own; so does each base of a base. A member of
a base is the same declaration, one component, wherever it is reached
(`SPEC.md` CLASS-015, CONSTRUCT-148, CONSTRUCT-150, CONSTRUCT-151,
COVERAGE-053, COVERAGE-054). The members of the nonvirtual bases of a polymorphic
class are held the same way, matched by declaration, and a base's member function
may be called on a derived object, on the places of its base subobject, unqualified
from a member function included. A base member is read and written through a
derived object, in a body and in a contract, by the derived class's member
functions and constructors too, whose implicit object holds the base's members
as places of its own; a derived object converts to a reference to any of its
bases, implicitly at an argument or by a cast to the reference, as the value
those members hold; and the shared base of a diamond is one subobject, so a
write along one path is read along the other. A call handed a base may write
its members and no others of the object, and a copy of a derived object into an
object of a base's class, by initialization, assignment, argument or return,
takes that base's members (`fixtures/base_objects.cpp`,
`e2e_base_objects`, `negative_base_objects`). An aggregate initializer gives
each base its own braced element, in the order the bases are declared, and
value-initializes a base it leaves out; a class with a virtual base, which is
no aggregate, is value-initialized by `T x{}` and by `T()`, and copied. A
downcast, a cast of
a base to a reference to a class deriving from it, is defined only where the
object's dynamic type is that class or derives from it (DEFINEDBEHAVIOR-017):
it is modeled where the object it converts, beneath its conversions to bases,
is of the class cast to or of one deriving from it, whose dynamic type then is
too, and designates that object or its subobject of that class; a
`dynamic_cast` to a reference to a base is the conversion to the base
(CONSTRUCT-065, CONSTRUCT-149). A final polymorphic class can hold virtual
bases. A field selected through a base pointer conversion or a static
downcast back to the original parameter class retains its place and owes
the pointer's capability. Direct `typeid` equality comparisons of known
by-value objects include views through polymorphic bases. The tests
`e2e_contract_boundaries` and `negative_contract_boundaries` check both
the identity of the selected field and the dynamic class.
Refusals include a non-final polymorphic class with a
virtual base, a base that is a template specialization, one that is a base subobject twice, virtually and
otherwise included, two members of one name, an aggregate's base initialized without its
own braces, escaping base pointer conversions, a
derived object handed as its base to unsafe code, which may write past that
base; one this body follows as one value, because a member of it is refined as
an object, handed as its base to a call that may write it; a copy of a base
whose destructor the program provides, made for a by-value parameter; a
downcast of an object whose dynamic
type is not known to be the class cast to -- one reached through a reference
or `this` that is of the base's class, one of a pointer of unknown origin, and one of a
most-derived object of the base, whose behavior is undefined, refused wherever
it is written -- and a dynamic reference cast that can throw. The
[RTTI checks](cpp.md#runtime-type-information) cover pointer casts compared
with null when the operand's origin is established. General `std::type_info`
values are unsupported.
`fixtures/base_conversion.cpp`, `fixtures/multiple_inheritance.cpp` and
`fixtures/downcasts.cpp` (`e2e_base_conversion`, `e2e_multiple_inheritance`,
`e2e_downcasts`, in every supported standard) and `negative_base_conversion`,
`negative_multiple_inheritance` and `negative_downcasts` pin each accepted form
and each refusal.

## Member templates

Member function templates, members of class
templates, volatile member functions, member functions of a union or of a class
with a base whose members it does not hold as its own, calls through pointers to
member and `this` as a value are refused by name (CLASS-015), and so are
members whose storage may overlap another place or change unseen: reference
members, members of anonymous unions and structs, and volatile members. A
bit-field of the implicit object is a place of its own of its width; one not
modeled (see [Memory model status](../STATUS.md#memory-model-status)) is refused where it
is named. These
receivers are refused as limitations of
this implementation, not of `SPEC.md`: a call through a
pointer that is not a parameter, which no contract names a capability for; a call on an
element of a `std::array` a pointer designates, selected at a term; and a call that may
write part of an object a pointer designates whose type states a refinement of the whole. A
member array of the implicit object, `std::array` or built in, is one place per
element and is subscripted at a term against the extent its type states, as a
local array is; one whose `std::array` element type is written as a refinement
refuses the member function (STDMODEL-020). A member access whose element
place sits in another member than a write's is apart from it, wherever either
selects an element at a term (`e2e_member_storage`, `negative_member_storage`). A
contract is stated on the declaration in the class, and an out-of-line
definition inherits it. A clause cannot call a member function, which is not a
definition the formal core unfolds. A postcondition states the post-state, and
`old(...)` relates it to the members as the call found them, so a mutating
member function states in `ensures` every member its callers rely on
afterwards. An out-of-line definition cannot
restate the contract, so one whose body needs loop clauses is refused; such a
body is defined in the class. For the same reason a claim that a path cannot
occur (`contradiction e;`) is refused in an out-of-line definition, which is not
marked `verified`; the body calls a verified function that makes the claim
instead (`negative/integration_out_of_line_claim.cpp`,
`fixtures/integration/ledger.cpp`). A member of container type is not tracked
storage, so a member function of a class holding one is refused naming the
member; the container is passed as a parameter instead
(`negative/cross_feature_container_member.cpp`). No disjointness of an object and
a reference argument is assumed, from their types or otherwise, so after a call
that may write through a reference argument only the callee's `ensures` is known
of the object. The accounting of refined places (`TRUST.md` TCB-OBJ-009) is
checked across the slices: the effect of another unit's contract on a refined
member is charged at the call, and a refined member or reference parameter is
charged at the return after a loop, after an unsafe write that a `break` or a
`return` inside the loop leaves with, and after a `push_back` through a
reference argument that may reach the object; each such route has a refused
twin that could leave a value outside the refinement, and counting the unsafe
block's or the loop head's version valid is mutation-checked
(`e2e_cross_feature`, `negative_cross_feature`). A member function defined in another translation
unit crosses through a verification interface as a function does: the unit
defining it records the contract its class declares, with the implicit object's
places among the parameters, and a caller uses it only when its own declaration
states the same contract, qualifiers and `mutable` members included
(`fixtures/methods_cross_tu/`, `e2e_verified_methods`, `negative_verified_methods`).

## Exceptions

A `throw` on a verified path transfers control to a handler or out of the
function (EXCEPT-001, EXCEPTCONCUR-001). Every normal return, including
one in a handler, owes the postcondition. A loop path that continues still
owes the invariant. The verifier checks the definedness of the thrown value.
For a conditional, a short-circuit expression or a comma expression it
tracks the order and effects of the operands that run. It checks an
independent arithmetic operand that C++ may evaluate before the throw even
on the throwing path. It rejects interfering operands with unspecified
order and temporary cleanup it cannot model. `throw_expressions.cpp` and
`negative/throws_in_expression.cpp` exercise initializers, assignments,
arguments, returns, control conditions and rethrows. A call that returns
the thrown value passes its writes to the handler. If the call itself throws,
the handler receives no facts from its normal postcondition.

A standard exception can be thrown without
modeling its payload. Building its message can itself throw, for example
`std::bad_alloc`. Handlers must cover the possible routes even when the
intended exception is more specific (`thrown_objects.cpp` and its twin).
A caller continues on its callee's normal return and, inside a `try` block, on
each route into a handler. Handlers are modeled (Annex K.3, EXCEPTCONCUR-007 to
EXCEPTCONCUR-009, `TRUST.md` TCB-EXCEPT-005): an exception thrown where a `try`
block is open, by a `throw`, a rethrow in a handler or a statement that may end
by one, destroys the locals the block declared and enters the first handler
whose type catches it, with what was written before the exception; where the
types decide neither way, as for a call's exception, the handler and those
after it are each a route. The condition of an `if`, a loop or a `switch` and an
unsafe block that may throw enter a handler the same way
(`fixtures/exception_conditions.cpp`, `negative_refused_twins`). A handler's parameter holds the thrown value where
the handler names the type thrown, and a `return`, `break` or `continue` in a
handler goes where it would outside the `try` statement. Refused in a verified
body: a rethrow outside a handler, a class object caught by value, a handler's
parameter read through a reference or of a type other than an unrefined
integer or `bool`, more than 64 routes into the handlers of one `try`
statement, an exception object whose construction or destruction is
not modeled, a body
none of whose paths returns normally and that evaluates nothing owing an
obligation, whose contract would be claimed with nothing proven of it, and a
`pure` body that throws, which is never unfolded as a definition. A body
none of whose paths returns normally, but that evaluates something owing an
obligation, is verified, and its contract holds vacuously: `ensures` is owed
on no path (`SPEC.md` CLASS-002). The trust report lists each such contract
under `Contracts holding vacuously`, with "ensures holds vacuously: no path of
its body returns normally", and the JSON report marks it `"vacuous": true`.
It lists only a body that has no returning path at all. A body with a
returning path that cannot be reached is not listed, because nothing proves
that the path cannot be reached; a `contradiction` written on that path
proves it, and the body is then listed. Annex X CONSTRUCT-101 to CONSTRUCT-103 are verified in the
subset matrix. Driven by `e2e_exceptions`, `negative_exceptions`, `e2e_exception_handlers`,
`negative_exception_handlers` and `e2e_safety_subset`. Unwinding out of a verified body through the
destructors of its locals is modeled (EXCEPTCONCUR-004, `e2e_exceptional_flow`).

The verifier checks whether an exception can escape independently of
the normal postcondition (EXCEPT-002, EXCEPTCONCUR-002, EXCEPTCONCUR-005,
EXCEPTCONCUR-006). Callers use the non-throwing declaration resolved by
Clang, including computed `noexcept` in C++17 and later, or a fixed-point
analysis of verified bodies in the unit. A matching typed handler can
catch an explicit scalar throw. The operand, the handler's own body and
any rethrow have separate checks. A `catch (...)` can also handle an
exception of unknown type. A possible escape from a verified `noexcept`
body is refused, including from implicit member construction
(`negative_noexcept_bodies`, `negative_constructors`, `noexcept_member.cpp`).
Function-try-blocks include constructors and destructors. Their handlers
run after cleanup and rethrow on reaching the end. A destructor handler
can return explicitly. A constructor handler cannot complete construction
(`function_try_blocks.cpp`, `special_member_try_blocks.cpp` and twins).
