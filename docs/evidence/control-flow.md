# Verified control flow

[Implementation status](../STATUS.md#contracts-status)

## Return paths and contracts

A precondition is supposed, never granted: `expects (P) ensures (Q)` states
`P ==> Q`, and the premise reaches a proof only through implication
introduction. `assume` names that premise and is an error where the goal
supposes none. `rewrite` then uses an equality to transform the goal, so a
conditional Law whose conclusion needs its premise to be _used_ is provable.

Verified functions support pure return expressions, `if`/`else`, nested blocks,
integer parameters and results, and any number of `expects` and of `ensures`
comparisons, each kind conjoined in source order (`SPEC.md` 11.5,
CONTRACT-024): the body supposes each `expects` in turn, a verified caller
proves each separately, and the postcondition `Q` is the conjunction of the
`ensures` clauses. Comparisons are `==`, `!=`,
`<`, `<=`, `>`, `>=`, with logical negation. The generated single-return
goal is `forall parameters. P1 ==> ... ==> Pn ==> Q[R/result]`. A Law's
`expects` clauses likewise conjoin into its premise. Automatic evidence first tries
definitional equality. If needed, it introduces binders, uses an identical
hypothesis or rewrites once per available equality in either direction, newest first, then offers
reflexivity; the kernel
checks every step. Written `refl` retains its
definitional-equality semantics. `result` is erased specification syntax.
`old(e)` in a postcondition, `e` read in the function's entry state (`SPEC.md`
11.4, VERIFIED-031, JUDGMENT-006), is `IMPLEMENTED` for every state this
implementation models as written across a verified call: a reference
parameter, the members of an object a reference parameter designates, and the
implicit object's members. A by-value parameter's entry value is the value it
was passed. A postcondition reading one, of a function that may write a
parameter, is stated over the parameters' entry values as well, outermost; a
return path instantiates them at the values the function was entered with, a
call at the values its arguments held before it, and an override check both
functions at the same ones (`TRUST.md` 13, "Entry values, as implemented"). No
kernel rule, axiom or assumption is added. An entry value is any specification
expression over the entry state, under a quantifier, of `@Z` and through a
recursive call, a call in a loop, a dispatched call and a caller in another unit
among them, and its operations owe definedness in the entry state. The formal
form takes precedence over any C++ entity named `old` there (WORD-001,
WORD-007), so it is never read as a call: read as one, a contract stating that a
body leaves its reference parameter unchanged was PROVEN while the body changed
it, and is now refused by the kernel (`TRUST.md` 36.3). Only `::old(...)` or
`x.old(...)` names something else. Refused by name: `result` or a nested `old`
inside the form, a variable of static storage, storage a pointer designates
(which no postcondition holds a capability to read), and a constructor's
member, which holds no value on its entry (CONTRACT-011). A destructor's
postcondition reads a member only as `old(...)`, since the member's lifetime
has ended where it returns (CONTRACT-012). A local nothing assigned is handed
by reference only to a parameter its callee assigns for its caller before any
other use, and there `old(...)` of the parameter is the value handed, which
nothing constrains, so a precondition on it is not shown and no claim of the
caller rests on it (`TRUST.md` TCB-EFFECT-007).
Outside a postcondition `old` stays an ordinary name: in code that runs, in a
precondition and in a Law (`e2e_entry_values`, `negative_entry_values`, a
refused twin, `conformance_contextual_identifiers`).
Verified calls instantiate their callee's contract at the resolved arguments.
Each precondition must be kernel-proven before its postcondition is available.
Caller reasoning uses abstract call results and proven summaries; kernel-checked
evidence connects that reasoning to the executable return term. Nested calls,
overloads, and forward declarations are supported within a translation unit,
including headers; recursion is verified only with a measure, as described
below. Ordinary runtime calls remain unchanged. See `SPEC.md`
12.5–12.8. Each return path additionally supposes its branch conditions. Calls in
guards prove their preconditions before that guard can be used. The kernel
combines the checked paths into the complete function theorem.

Contract and loop measures come last (CONTRACT-003). The recognizer checks
this order before it publishes a verified declaration or loop. An entry
precondition, a checked call result, a branch fact or a loop invariant can
equate a local version with a conditional value. Automation proves both
arms after substitution and transports the evidence back to that version.
An overwritten value needs fresh evidence. `e2e_verified_calls` checks
these paths, including a measured loop with `continue` and propagation of
partial correctness across a call. `negative_verified_calls` checks false
summaries, stale versions, failed preservation and invalid clause order.

## Locals and assignments

A body may also declare locals and assign to them. Each write is a logical
version of the declaration Clang resolved, a read denotes the version current
where it stands, and what follows a branch is verified once per arm under that
arm's versions. A call bound to a local is proven where the body makes it, under
the conditions in force there, on every path that reaches it. `+=`, `-=`, `*=`,
`/=`, `%=`, increment and decrement are the assignments they abbreviate, for
locals, members and elements, of a container or of an array built in or
`std::array`, whose type is not promoted before arithmetic; an array element
was once asked about the array's type, and refused. A scalar local -- an
integer, `bool` or scoped enumeration, refined or not -- may be declared without
an initializer (`DEFINEDBEHAVIOR-010`, `STORAGE-004`). Beside it the path
tracks whether it has been assigned, false at the declaration and true from the
first write, and every read where the path does not know it is true owes that
it is, as a definedness condition of the read the kernel proves: a read that
short-circuiting skips, or that stands on a path whose conditions contradict
each other, owes nothing that can fail, and one that stands where nothing
assigned the local owes what cannot be proven. A loop that may assign the local
carries the flag, so after the loop and at the head the invariant is what is
known of it; an invariant states it by reading the local only where it was
assigned, as in `found ==> where < n`, because a read in a specification states
its own definedness (`SPECEXPR-002`). Passing the local by reference and
reading through a reference bound to it are reads; binding the reference is
not. A write through a pointer or an unsafe block that may reach the local
leaves whether it was assigned unknown. No value enters a refined local at its
declaration, so each write owes the predicate (`REFINEOBL-002`, `REFINE-010`).
A struct, an array or a `std::array` declared without an initializer is
default-initialized as C++ does it: each scalar member and element gets a flag
of its own, a member with a constant default member initializer starts at that
constant, and every other one is indeterminate until a write assigns it. A read
through a variable index owes the flag of whichever element the index selects
(`i == 0 ? f0 : i == 1 ? f1 : ...`), and a write through one sets each
element's flag to whether it was the one selected or was already assigned, so a
loop filling an array states its progress by reading the elements it filled
(`k > 0u ==> a[0] == a[0]`). Copying a struct reads every member, as its
member-wise copy does, and so does a range-based `for` that copies each
element; one that binds a reference does not. A local of a class whose
constructor is verified starts with the flags its construction leaves: each
member the constructor initializes assigned, every other one false (see
[construction](contracts.md#construction-and-unwinding)). A class whose constructor is not verified, or that
declares one it does not provide, a default member initializer that is not a
constant of its member's type, and a bit-field's default member initializer,
which libclang does not expose, are refused where they are default-initialized. A
local `static const` or `static constexpr`, of an integer, floating, `bool` or
enumeration type, whose initializer C++ checks to be a constant expression --
declared `constexpr`, or a literal, a negated literal or an enumerator, the
check a namespace-scope constant passes -- is a constant C++ initializes before
anything reads it, so nothing runs where it is declared and each read is its
value, as a namespace-scope constant's is (`SPEC.md` CONSTRUCT-106,
`e2e_static_storage`). Every other variable of static or thread storage that is
not such a constant -- a `static` local, one `const` with any other
initializer, a namespace-scope variable
read, written or incremented -- keeps its value from one call to the next and
may be changed by any code with access to it, another thread's included, so
with no thread model no value read from it is stable: each is refused by name,
citing `SPEC.md` E.19 or E.20 and CONCUR-002 (`negative_static_storage`). A
`thread_local` local of an integer, floating, `bool` or enumeration type, with no
initializer or one that passes the same check, in a body that makes no call,
has no lambda, `new`, `delete` or `throw`, uses no value or local of class
type and declares no class or local array except fixed arrays of nonvolatile
integers without declaration attributes, and named only to read, assign or
update it, is this thread's own instance, which nothing else
reaches while the body runs: where it is declared it holds an arbitrary value
of its type, since what an earlier call left is not followed (`SPEC.md` E.20,
CONSTRUCT-107); every other thread-local local is refused by name, and so is a
`pure` function that declares one (`SPEC.md` PURE-002). Other
uninitialized declarations,
reference, pointer and `volatile` declarations,
assignment to a parameter, self-initialization, and initializer conversions
other than integral ones are rejected. Every value is modeled where it is written, read or not. Each read repeats its
local's value, so bodies whose stated terms exceed a fixed size are rejected
too. Locals add no kernel rule and no runtime change.

## Loops and range iteration

`while`, `do`/`while` and `for` loops with a block body, a `for` without a
condition included, may state `invariant (...)` and `decreases (...)` clauses
(`SPEC.md` 24). Each local the loop writes is carried: at the head it is a
fresh value of which only the invariants and the condition are known. Every
invariant is proven on entry, before the body first runs for a `do` loop, and
at the end of every iteration path, including `continue` and the `for` step;
what follows the loop, and any `break`, is verified from what those paths
suppose. A carried value of a refinement, of `@N` or of a collection type owes
its membership on entry and on every continuing path, and has it at the head
(`SPEC.md` LOOP-008). Calls in the condition and body prove their preconditions
where the loop makes them. A measure is an unsigned machine value, a value of
`@N` or a lexicographic list of them, and every path that continues to another
iteration owes a strictly smaller one, compared component by component by exact
value, each component defined and in its domain at both readings (`SPEC.md`
22.3, 22.5, LOOP-006, TERMINATION-008). A `while` or `for` condition that
declares a variable (`while (unsigned v = n--)`) declares it anew at each
iteration's head, as a local is declared, its initializer's effects included,
and the condition tests it there, so the iteration sees it and the head that
leaves the loop runs the initializer too (C++ [stmt.while], [stmt.for]). An
invariant or a measure naming it is refused by name, since both are read at
the head before it is declared (`e2e_loop_variables`,
`negative_loop_variables`).

A range-based `for` is verified over a `std::vector` or `std::string` the body
names, a `std::span` local or by-value parameter, an array local or `std::array`
local, and a built-in array a parameter designates, when its elements are
integers, floating values, enumerations or Booleans (`SPEC.md` LOOP-001, LOOP-004, STMT-005,
STDMODEL-019, `e2e_range_for`, `negative_range_for`, `range_for` in
`e2e_erasure_equivalence`). It is the one loop lowering above, iterated by a
position the body names nowhere: 0 before the loop, compared with the range's
length at every head, one more at each iteration's end. Each iteration forms
the element at the position as a subscript would, owing its bound and, over a
span parameter, its capability; a loop variable by value is initialized from
it, owing a refinement its type names, and one by reference or `const`
reference is bound to the element place, so a write through it is a write to
that element, owing the element type's refinement. Invariants hold at the head,
before the loop variable is initialized, and one naming it is refused. Without
a written `decreases`, the loop is given the measure of the positions left,
`length - position`, which the kernel checks as any loop measure, so such a
loop is total when that descent is proven; a written measure is checked in its
place. The position is named by no clause, so an invariant cannot speak of how
far the loop has come: a claim about a prefix needs an index loop. An iteration
that may have replaced the range's storage, by a mutator, a call handed it by
mutable reference or an unsafe block reaching it, and goes on to another
iteration is refused naming the operation, since C++ leaves that undefined; one
that leaves by `break` or `return` is verified. For an array of records or
arrays the loop can copy each element or bind it by reference. A range may
be a reference to a row, a member array or an array inside a pointee
(`e2e_range_elements`, `negative_range_elements`). Iterator pairs,
user-defined ranges, temporaries and structured bindings in the loop
head remain outside this model.

## Selection and jumps

A `switch` is verified with C++'s semantics (C++ [stmt.switch]). Its condition,
a call in it with its effects included, is evaluated once and bound to one
value, which each case value Clang evaluated is compared with in the order the
labels appear; the first that equals it, or else `default:`, or else what
follows the switch, is where control enters the body, which then runs to its
end through every later label, so fall-through is a path like any other. A
`break` leaves the innermost loop or switch enclosing it, and a `continue` in a
switch continues the loop around it. A condition variable is a local the
condition initializes, lowered as a declaration is, so a side effect inside its
initializer is a step before the dispatch, and `[[fallthrough]];` is an empty
statement. An init-statement of a `switch` or of a range-based `for` is one
libclang does not expose at all (not as a child, nor at its position), so the
analysis text writes it as the statement C++ defines it to be, before the
`switch` or the loop and in a block with it, where its objects end
(`PROTOTYPE`; `e2e_head_initializers`, `negative_head_initializers`). Refused by
name: a `case` or `default` label anywhere but directly in its switch's body
(Duff's device), a statement before the first label, a GNU case range, an
init-statement of a `switch` whose body is no block, and one of a range-based
`for` over a body the analysis does not delimit, such as a `do`. A
comma operator as a statement, `a = 1, b = 2;`, or as a `for` increment,
`++i, --j`, runs its operands in order as statements of their own
(`e2e/switch_statements.sh`, `negative/switch_statements.sh`).

`goto` is `IMPLEMENTED` (SPEC.md C.11, COVERAGE-040, EDGECASE-089,
CONSTRUCT-099): a jump to a label later in a statement list that encloses it,
out of any loops and switches between them, continues at the label under the
versions current at the `goto`, and what follows the label is lowered on each
route into it, so only what every predecessor establishes is used after the
join. A label may name any statement, an expression statement included, and
may follow a `return`, where only the jump reaches it. Refused by name: a
label before the `goto`, which forms a loop with no invariant, a label inside
another statement, a jump past a declaration into its scope, and a computed
`goto` (`clang/src/jumps.cpp`, `e2e_goto_statements`,
`negative_goto_statements`). No kernel rule and no runtime change.

## Effects and evaluation order

Side effects inside an expression are `IMPLEMENTED` (SPEC.md EXPR-002,
EXPR-020, COVERAGE-019): an assignment, a compound assignment, `++` and `--`
whose value is read, and a comma inside another expression, in a declaration's
initializer, a returned value, an assignment's operands, a call statement's
arguments, an `if` condition, a `while`, `for` or `do` condition, whose writes
the loop carries, and a `switch` condition, before any comparison. Each effect
is lowered as a write of its own
before the statement that holds it, in the order C++ evaluates it, and the
statement reads the value it yields: the object it wrote, or for `x++` the
value before. Every obligation stands where it did: the write's conversion and
refinement, the read's initialization, the operation's definedness and the
element's bound. A write is lowered early only where every other access to its
storage in the full-expression is inside the effect or on the other side of a
comma, in a different initializer of a braced list or, from C++17, on the
other side of an assignment, whose right operand
C++17 sequences before its left (`a[i] = i++`, `x = x++` and `x += x++` are
verified from C++17 and refused in C++14, read from the unit's `-std=`, and a
mode not named is taken to be earlier); anything else, every unsequenced
modification included, is refused. Also refused by name: an effect in an operand C++
evaluates only on some paths (`&&`, `||`, `?:`), a result used as an object
(`(x = 1) = 2`, a reference bound to it), a write through a pointer, an effect
of a type other than an integer, `bool` or an enumeration, a write of storage a
call, a pointer, a view or a reference parameter in the same expression may
reach, and an effect in a `throw`. A braced list evaluates its elements in
order, so an element before a later element's effect is read where it stands,
before that effect; an object element there, an element the list is built
from elsewhere than its recorded value, and a parenthesized aggregate
initialization are refused
(`clang/src/nested_effects.cpp`, `e2e_nested_effects`,
`negative_nested_effects`). No kernel rule and no runtime change.

A call inside a full-expression that writes what it is handed, through a
reference parameter or as its object, writes that storage where it returns,
after its arguments: each such place is a write the sequencing check above
holds to the same rule, so a read of it beside the call, in another operand
of `+` or beside a comma holding the call, is refused. Two calls that may
reach the same storage need a known order. A comma or successive braced
initializers give that order. From C++17 the right operand of an assignment
also precedes the left. A call that may write unnamed storage through a
pointer, a view or unsafe code still blocks early evaluation. From
C++17 `a[i]` evaluates `a` before `i` (C++ [expr.sub]): a subscript of a
built-in array or a modeled sequence whose index is such a call
(`values[next_index(i)]`, read, assigned or updated) lowers the call as a
step of its own, with what it wrote, and the subscript selects the element
at the value it returned, owing its bound there. A read there is the
symbolic-index read: any value of the element type, so a refined element
type states what it is, and a constant index keeps its per-element tracking.
An object naming what the call writes is refused by name, and in C++14, where
the object and the index are unsequenced, the subscript is refused
(`clang/src/nested_effects.cpp`, `e2e_indexed_calls`, `negative_indexed_calls`).

For `a[i] = replace(i)`, the subscript owes its bound at the value of `i`
left by the call. For `x += replace(x)`, the addition reads the new `x`.
The bridge binds the result once, invalidates possible aliases and checks
whole-object refinements before continuing. This also covers a discarded
comma operand, the last scalar initializer in braces and assignment to an
engaged payload. The C++14 verifier refuses assignments that need the newer
order. See `TRUST.md` TCB-EFFECT-006, `e2e_sequenced_calls` and
`negative_sequenced_calls` (EXPR-019, VERIFIED-032, VERIFIED-040, STORAGE-010).

An `if` may have an init-statement and a condition variable (C++ [stmt.if]):
the init-statement runs first, in a scope around the whole statement, so what
it declares is visible in the condition and both branches; a condition
variable is a local the condition reads, and a side effect inside its
initializer is a step before the test, as in a declaration. libclang lists the
init-statement where the condition otherwise stands, so which part is which is
read from the tokens of the head: the parts written inside its parentheses,
split at the `;` that ends the init-statement, and the branches after them.
`if constexpr` runs
only the branch its constant condition selects, as Clang evaluates it, which in
a template specialization is the only one instantiated. `if consteval` is
refused by name: which branch runs depends on whether the evaluation is a
constant one (`e2e/if_statements.sh`, `negative/if_statements.sh`).

## Conditional expressions and calls

Binding a conditional to a local splits the route on its condition, so each arm
is proved under what its own path supposes rather than as one opaque `select`
term. An arm that is itself a conditional splits again, and a refinement
crossing may be discharged arm by arm. This adds proof power and no fact: a
single failing arm still rejects the binding, and a guarded arm supposes only
what its condition states.

Which conditional a route splits on follows what the bound value denotes, not
how it is written. A read denotes the value its version was given, so resolution
follows reads transitively to any depth: a conditional reached through any
number of intervening locals splits as a directly written one does, and a
conditional whose arm reads an earlier conditional local resolves through it.
Resolution is bounded without a fixed hop limit, because a version's value reads
only versions established before it, and it does not cross a version boundary.
Where a condition decides a local, the first path beneath it records the
selection the local denotes there and what the function returns with the local
left open (`DecidedLocal` in
`compiler/obligations/include/cppl/obligations/contracts.hpp`). The composition
of the path proofs uses that value as the motive, so it does not matter in which
order the locals are read, whether two of them denote equal selections, or
whether the returned value reads the local on every path, on one, or on none
(`assemble` in `compiler/automation/src/composition.cpp`; automation proposes,
and the kernel's conditional elimination is what accepts it). A local that a
later conditional reads is not split where it is declared: the route follows it
into the arm that reads it, and elsewhere the path states its conditional whole.
`e2e_conditional_locals` and `negative_conditional_locals` pin both, with the
calls and refinement crossings that a local nobody reads still owes.

`&&`, `||` and `!` are modeled in a verified condition. They are not lowered as
values — a proposition is not a value, and outside a condition they stay refused
— but elaborated into the routes they select between, recursively, so nesting
works to any depth. This models C++ short-circuit evaluation exactly rather than
approximating it: an operand appears only on the routes where C++ evaluates it.
The route where `A && B` fails is the union of `!A` and `A && !B`, never one
route supposing both sides false, and the route where `A || B` holds is likewise
a union that establishes neither side alone. `e2e_refinement_flow` pins the
proven crossings together with the guards showing the added power creates no
fact; `negative_verified_paths` pins the false-route behavior.

A verified call of `bool` result is modeled as a condition (`SPEC.md` 12.7,
EXPR-007): `if`, `else if`, `!f(x)`, `f(x) && g(x)`, `f(x) || g(x)`, the
conditional operator, a condition variable `if (bool b = f(x))`, a local holding
the result and tested later, and the conditions of `while`, `do` and `for`
loops. The caller owes the callee's precondition and supposes its postcondition
of the result the condition tests, on the routes where C++ evaluates the call
and nowhere else. A postcondition `result == (x > 0u)` is C++'s equality of the
two promoted to `int`, which the kernel's arithmetic reads with the comparison
as an unknown zero or one; the automation therefore takes cases on a comparison
a premise states as a value, and restates the premise with the value each case
gives it, by conditional elimination and equality elimination, both kernel
rules, within a bounded budget (`boolean_case_split` in
`compiler/automation/src/boolean_cases.cpp`). The same split closes a loop's
exit from a postcondition stated as an equivalence, `result <==> (x < n)`. No
fact is added: each case supposes only what the kernel derives for it
(`e2e_bool_call_conditions`, `negative_bool_call_conditions`,
`unit_arithmetic_test`).

A `bool` used as an integer, which C++ promotes or converts to 0 or 1
(`SPEC.md` EXPR-007), is proven to be 1 where it holds and 0 where it fails:
a comparison written in place, `(x != 0u) + 7u`, a local holding one, a
negated one, two added or subtracted, a local a branch sets, a parameter, a
verified call's result and a loop adding one each iteration. The same split
applies to a goal that computes a comparison as a value: where a premise
decides the comparison, the goal is restated with its value and the proof
carried back by equality elimination; where none does, cases are taken on it
first. A claim giving the `bool` another value is refused
(`e2e_bool_integers`, `negative_bool_integers`, `unit_arithmetic_test`).

An `if` whose whole condition, or the operand of its `!`, is a call of the
program's own functions that writes what it is handed by mutable reference or
its object, `if (!align(a, b, range))`, evaluates the call as a call statement
is: once, before either branch, which both continue from what it wrote (`SPEC.md`
EXPR-002, VERIFIED-019). Such a call is still refused by name as an operand of
`&&` or `||`, beside another call in one comparison, inside an arithmetic
expression, under a conversion that changes its value, as the condition of a
loop or of `?:`, and where it may write through a pointer or through unsafe
code (`e2e_condition_calls`, `negative_condition_calls`,
`negative_conditions_adversarial`).

Nested effectful expressions without represented C++ sequencing are rejected.
Route splitting and proof composition derive branch structure separately and
must agree, so a body whose splits cannot be kept in step with the `select`
nesting of its lowered value is refused rather than proven. These are
implementation gaps, not completed capability.

## Ghost state

A verified body may declare ghost state (GHOST-001). A ghost can record a
scalar, enumeration, array, modeled object or optional for later use in a
proof. A declaration without an initializer follows C++ initialization
rules. An uninitialized scalar supplies no value. Loop clauses, evidence and
another ghost's initializer may read an initialized ghost. Initializers,
including implicit member initializers and temporary cleanup, must have no
observable effect.
that runs may use it: a returned value, a branch, an index, an argument, an
initializer, a write, a loop bound or a lambda capture naming a ghost is refused
where it stands, reached or not (GHOST-002). The whole declaration then leaves
the program (ERASE-011), which compiles to the same code as the program written
without it (`fixtures/equivalence/ghost_state.cpp`). A ghost is declared only
directly in a block of a verified body, outside every unsafe block.
Pointers, references, volatile and static ghosts, containers, views,
objects with program-defined destruction, globals and members are refused
(`ghost_objects.cpp`, `negative_ghost_state`). Where the
unit uses `ghost` for anything else, a declaration led by it is ordinary C++,
with a warning only in a verified body (`WORD-018`). In any unit
with C++L syntax, a name beginning with `__cppl_`, the prefix of every
declaration C++L generates, is refused, since the body lowering reads a
declaration so named as generated.

## Termination and totality

A verified function may state `decreases (...)` over its parameters, one
measure or a lexicographic list, to ask that it terminate (TERMINATION-004).
Recursion is verified only that way: functions that call each other, directly
or through one another, form a recursion group; every member states a measure
of one length, every call within the group owes a callee measure strictly
smaller than the caller's, and each member's conditions suppose the others'
contracts as the induction hypothesis those descents justify. The group is
established only when every member's conditions and descents are proven, and a
recursive function without a measure is refused (TERMINATION-007). A measure, and the
count of a capability, may divide, shift or apply a verified pure function that states
a precondition, and owes that each is defined (TERMINATION-008;
`e2e_termination_definedness`, `negative_termination_definedness`). The measure of
a function template is checked at each specialization, at its own arguments, so
one specialization that does not descend is refused beside another that does
(`e2e_termination`, `negative_termination`). A measure that states a proposition,
such as a quantifier, is refused.

A contract is **total** when every loop its paths enter states a measure, it
passes through no unsafe block, and every contract it calls is total, its
recursion group's included; otherwise it is **partial correctness**: what
holds if the function returns (`SPEC.md` 23). The trust report counts both,
names each partial-correctness contract, and counts loop measures and recursive
call measures proven apart from invariants. The compiler also warns at each
partial-correctness contract it proves, on the command line and in the editor,
naming the function and every reason its termination is not established: each
loop that states no `decreases`, with where it stands, each unsafe block, and
each callee whose own contract is partial. The warning, category
`partial-correctness`, reads the same totality decision the report counts and
names exactly the contracts the report lists; it changes no verdict, report or
exit status, `-Werror` does not make it an error, as it makes none of C++L's
warnings one, and `-w` silences it (`e2e/partial_correctness.sh`). A function
that states `decreases` and is not total is refused, for the first loop, unsafe
block or callee that stops it (TERMINATION-006), and is not warned about too. A function with a loop, or calling one, is never
admitted as a core definition, and neither is a recursive one, so no Law or
specification can unfold it and nontermination cannot reach the kernel. Measures
erase with the rest of the contract; no counter or runtime check is added
(`fixtures/equivalence/termination.cpp`). Loops and recursion add no kernel
rule; the loop and recursion rules are correspondence trust (`TRUST.md` 12.1).

Proof-producing nontermination must never be accepted as proof evidence. The
checker is the one described for loops and verified functions above: every
continuing loop path and every call within a recursion group owes a strictly
smaller measure, unsigned or of `@N`, lexicographically for a list, as an obligation the
kernel decides; recursion needs a measure in every function of it; and a
contract is total only when every loop and callee it depends on terminates.
Where a descent is not proven, the diagnostic names the measure before and
after. Where a contract is proven but its termination is not established, a
warning names why. That the descents are enough rests on the order they state
being well founded: `formal/rocq/Derived.v` proves that the descent obligation
means the lexicographic order of the measure's values, and that this order on
nonnegative values admits no infinite descent (`holds_plex`, `descent_wf`,
`no_infinite_descent`; `KERNEL.md` 17). It also proves the induction a
recursion group's establishment stands for, over any relation of calls each of
which descends: a contract that holds of an invocation whenever it holds of
every call the invocation makes holds of every invocation, and no chain of
calls goes on forever (`descent_of_obligation`, `group_induction`,
`group_terminates`). Relating those calls and that contract to a program needs
an execution semantics of VIR the model does not have, so that every
continuing path and every call in a group owes a descent, and that the
conditions proven are the induction's step, rest on reading the obligation
layer. Nontermination is isolated because a function with a loop or recursion
is never a core definition, so the kernel unfolds nothing that could diverge.
Structural recursion without a written measure is not inferred.
`compiler/obligations/src/contracts_termination.cpp` checks recursion
groups under TERMINATION-007. The definition context in
`kernel/include/cppl/kernel/context.hpp` admits only calls to earlier
definitions (`KERNEL.md` §6, TERMINATION-002).

Measures over `@N` and mixed unsigned and natural tuples are `IMPLEMENTED`
(TERMINATION-005, TERMINATION-007, TERMINATION-008). The comparison uses
exact values. Every component owes definedness and membership at both
readings, even when an earlier component already decreases. The
`sequenced_calls` tests check a measure above the machine maximum, reject
a trailing component that leaves `@N` after a call and check membership at
entry to a nonrecursive function. The `termination` and
`termination_definedness` tests cover mutual recursion, equality and
mixed widths. Measures across closed virtual dispatch are covered under
[Contracts status](../STATUS.md#contracts-status) (CLASS-021). A measure of `@Z` is refused.
