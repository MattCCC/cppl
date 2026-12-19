# C++L Status

**Project status:** C++L 1.2.0, "Production-Ready Mathematical Foundation", is in development and extends V1 (1.0.0); its release criteria are open ([ROADMAP.md](ROADMAP.md#120---production-ready-mathematical-foundation), [record](#120-release-criteria)). The gates of V1 are recorded under [V1 closure](#v1-closure)\
**Stability:** The specification and grammar can change until release. Kernel development continues.\
**Production ready:** No: the maintainer's review of the kernel and further testing of proofs come first (README, "Status"); V1 claims only the verified subset of RFC 0022 on Linux x86_64  
**Language specification frozen:** No, C++L 1.2.0 is unreleased.\
**Proof system frozen:** No - active kernel development with semantic versioning\
**ABI guarantees:** No

C++L is currently being designed as a source-compatible C++ superset with first-class Laws, machine-checked proofs, dependent/refinement types, proof erasure, and ordinary native C++ output through Clang/LLVM.

This document exists to distinguish:

```text
what C++L intends to provide
```

from:

```text
what the current implementation actually provides
```

The README, specification, design documents, examples, and roadmap describe the intended language unless this file explicitly marks a capability as implemented.

---

# Status meanings

C++L uses the following status categories.

| Status        | Meaning                                                                                                                  |
| ------------- | ------------------------------------------------------------------------------------------------------------------------ |
| `SPECIFIED`   | Semantics or architecture have been documented, but no conforming implementation exists yet.                             |
| `PROTOTYPE`   | Experimental implementation exists, but semantics or implementation may change substantially.                            |
| `PARTIAL`     | Implementation exists, but important required behavior is still missing.                                                 |
| `IMPLEMENTED` | Intended behavior is implemented and covered by relevant tests.                                                          |
| `VERIFIED`    | Implementation exists and additionally satisfies the project's required formal or equivalence checks for that component. |
| `BLOCKED`     | Work cannot safely proceed until another semantic or architectural issue is resolved.                                    |
| `NOT STARTED` | No implementation work exists yet.                                                                                       |

`IMPLEMENTED` does not automatically mean production-stable.

`VERIFIED` must not be used casually. It means the relevant verification requirement has itself been satisfied.

---

# What the current implementation does

The pipeline works end to end. Concretely:

```text
cppl -std=c++17|c++20|c++23 main.cpp -o main
```

compiles ordinary supported C++ with no source changes, and for a unit that
declares Laws it:

1. preprocesses with Clang and recognizes `law`, `proof`, `pure`, and `verified`
   contextually;
2. projects the unit into an analysis text and a runtime text in one pass;
3. resolves the C++ semantics of the analysis text through libclang;
4. elaborates the resolved semantics into typed VIR;
5. lowers VIR into core definitions and a universally quantified goal - an
   equality, or an implication from the Law's precondition to it - and lowers
   each written proof into a kernel proof term; verified functions generate
   postcondition obligations by substituting their elaborated return term, plus
   precondition obligations for verified calls and separate obligations for each
   return path through supported `if` statements;
6. submits the author's evidence, or its own when none was written, to the
   trusted kernel;
7. reports `PROVEN` only on kernel acceptance, and fails the build otherwise;
8. checks that erasure blanked all proof-only text and nothing else, and lowered
   each runtime-bearing declaration to exactly the C++ it means, and hands the
   text it checked to Clang as the runtime program.

The verified fragment is deliberately small: a Law states a modeled proposition
over built-in integer expressions, optionally under one `expects`
precondition, universally quantified over its parameters, over
functions declared `pure` with a checked definition. Alongside a single
return expression, a standalone helper can compute a scalar through local
versions, assignments and branches over by-value parameters. Every operand,
even the initializer of an unused local, must be total. The kernel checks
definitional equality after unfolding. Propositional equality requires
evidence, including each transport from a normalized conditional expression
back to the written goal. The same rules preserve unsigned wraparound and
reject signed overflow (EQ-001 through EQ-007, PURE-005, ARITH-011,
`e2e_verified_pure_applications`, `negative_verified_locals`,
`negative_verified_paths`, `unit_pure_definitions_test`).
A proof declaration claims a Law at arguments of its choosing or states a modeled
proposition directly, including explicit `Eq<T>(a, b)`,
and its body is a sequence of `refl`, `exact`, `apply`, `assume` and `rewrite`
statements;
`exact` and `apply` may instantiate the evidence they name at terms, as in
`exact q(41u);`. A proof discharges the Law itself when what it claims is the
Law's own proposition; otherwise it proves one instance, which other proofs may
use. Direct propositions have their own written-proof obligations and are counted
separately from Laws. Explicit `Eq<T>` currently supports modeled integer and
Boolean types as a complete Law, proof, precondition, postcondition, or `assume`
proposition. Clang resolves its type and arguments; an unmodeled conversion is
refused.
Evidence used by `exact`, `apply`, `let` and `assume` need not be written as the goal
is: it is accepted when the two become one proposition once `pure` functions are
unfolded, inside implications, conjunctions, disjunctions and quantifiers as well as
in an equality (`e2e_converted_propositions`). The kernel checks the conversion.

A proposition written in `assume` or `let` keeps its own binders distinct
from quantifiers already opened on the goal. The compiler lifts the free
references only, including in an induction arm. A converted case premise
has to be justified by the original hypothesis and can be named once.
When inferring a rewrite argument beneath a quantifier, the compiler
checks that the argument can leave that binder without capture. Rewriting
then uses equality elimination with the original goal as its source
(PROOF-008, PROOF-010, PROOF-011, `e2e_converted_propositions`,
`negative_proof_cases`, `negative_quantified_propositions`).

An application of a Law in a proposition states its claim and owes its
requirements even under negation, a connective or a quantifier. In an
evidence position, `exact`, `apply` and `rewrite` may name an ordinary Law
only once its proof is established. Ambiguous names, self-reference and
cycles fail. A trusted Law used as evidence remains a reported premise.
Proof statements and impossible-path claims resolve evidence in the
enclosing formal scopes, including unnamed and inline namespaces. A
qualified proof reference can identify a declaration in another namespace.
It cannot select an assumed premise or a Law. Reopened scopes share their
proof names. The scope tests cover nested references, earlier hidden
declarations, equal names, ambiguity and erasure (`e2e_written_proof`,
`negative_named_laws`, SCOPE-001 to SCOPE-003, TRUSTED-009).
The same tests cover the active C++ standard's keyword set in proof
names and local evidence bindings, including the change to `concept` in
C++20. A contextual command followed by `::` belongs to a qualified name
(WORD-006, WORD-014).
A proof or Law in a named non-template class can refer to earlier Laws
there and to its object. Lookup stays within the class. An unnamed class,
a primary class template and a trusted member Law are refused
(`e2e_applied_laws`, `e2e_named_laws`, `negative_named_laws`, `e2e_class_laws`).

A proposition may also state explicit universal quantification,
`forall (T x, ...) { P }`, and implication, `P -> Q`, in any of those same
places. The binders are ordinary C++ parameters Clang resolves, and they name the
innermost variables: a binder that shadows a parameter denotes the binder. A
statement written under such a binder means what it would anywhere else, so
`assume` and `rewrite` reach a goal however deeply it quantifies. An unnamed binder cannot be spelled as an argument.
`apply` can infer arguments by matching the conclusion against the goal.
An argument occurring only in a premise still needs an explicit value. `forall` and `exists` are formal only in that complete form,
and an `->` outside all brackets is implication, so a program that spells its own
`forall` or dereferences inside an expression keeps its own meaning. A
parenthesized operand of a proposition's `&&` or `||` is a proposition of its
own, so `(x == 0u -> r == 0u) && (x > 0u -> r == 1u)` is a conjunction of
implications, while a parenthesized pointer member access, `(p->m)`, stays C++
(GRAMMAR.md 29); `(a -> b)` with a name on each side is member access, and Clang's
refusal of it on a `bool` names the spelling of an implication. A loop invariant
states a condition, or an implication, an equivalence, a conjunction or a
disjunction of them (`invariant (i <= n && (found -> i < n))`), each lowered as a
contract clause's connective is (`e2e_conditions`, `negative_conditions`).
Quantifiers and formal equality in a loop invariant are `IMPLEMENTED`
(LOOP-009). Entry, head and preservation state the same proposition at the
versions current there (`fixtures/scoped_formal_invariants.cpp`). A memory
capability in an invariant, and formal forms nested
inside an ordinary C++ expression are refused; the refusal names the form.
`!` before a formal equality, a quantifier, an implication or a connective of
them negates it, in a law, a proof, a contract and a loop invariant
(`IMPLEMENTED`, `e2e_negated_propositions`). Such a negated proposition can be
proven, used as a premise and owed by a caller: from `x <= y` and
`!Eq<unsigned>(x, y)` follows `x < y`. A memory capability under `!` is refused
(MEM-028). See `SPEC.md` 8, 8.1-8.2 and 9. `forall` and
`->` lower onto the quantifier and implication the kernel already had, and added no
kernel rule.
`exists (T x) { P }` reaches the kernel as its own proposition, checked by
existential introduction and elimination, the kernel's rules 16 and 17
(RFC 0023, `SPEC.md` EXISTS-001 to EXISTS-005). Introduction needs a witness:
automation tries terms solved from the body's equations, the body's and the
premises' closed terms, variables in scope and a few literals, and the kernel
checks the one it names. Failing to find one leaves the obligation `UNRESOLVED`.
An existential premise is opened by elimination, whose premise the kernel
states with the goal lifted past the witness, so nothing concluded can depend
on it. `exact` uses a proof or an assumed premise that states the existential.
A refined binder's membership is conjoined with the body. No source statement
names or opens a witness (EXISTS-003), and the quantifier erases completely
(EXISTS-002; `e2e_existential`, `negative_existential`,
`kernel_existential_test`). Existential quantification is `IMPLEMENTED`.

Both quantifiers admit complete records of modeled integer, Boolean and
nested record fields. The range includes the declared refinements of the
record and of each projected field. An existing record or a projection
can witness an existential. The core has no term that constructs an
arbitrary record from scalar witnesses. An unsolved introduction stays
`UNRESOLVED` (EXISTS-003, `e2e_quantified_propositions`,
`negative_quantified_propositions`, `negative_existential`).

A binder of a refinement type, and a Law's or proof's parameter of one, ranges
over that refinement's values only (FORALL-001): `forall (Small s) { P }` is the
kernel's `forall u32. s < 10 -> P`, each refined binder's membership stated after
its group of binders, and an unrefined binder states none. Instantiating such
evidence at a term therefore leaves the term's membership to be proven before
the conclusion is used (REFINE-003): `apply h(n);` leaves it as the next goal,
and `exact h(n)` or `contradiction h(10u)` at a term not shown to be a member is
refused. The predicate is stated by the membership a refined function parameter
already uses, so a refinement of a refinement and an indexed refinement range
over every predicate that applies. `Eq<R>(a, b)` at a refinement type, or at a
type with a refined component, owes that both operands are values of `R`
(`SPEC.md` DEP-007). `rewrite`, `let`, `contradiction`, an omitted case and a
claim in a verified body, `contradiction p(x);`, may name evidence over a
refined parameter: each premise before the conclusion, the membership included,
is proven in the scope of the use, and the arguments are proven defined
(`SPEC.md` PROOF-016). Where a premise is not proven the statement is refused.
These checks are covered by `fixtures/refined_evidence_consumers.cpp`
and `negative_quantified_propositions`.

Explicit application preserves the premises before a quantifier. Given
`h` proving `P -> forall (unsigned i) { Q(i) }`, `exact h(3u);` can establish
`P -> Q(3u)`. To establish `Q(3u)`, `apply h(3u);` leaves `P` as a subgoal.
The same rule applies through successive implications and quantifiers.
A `let` binding may discharge a prefix with evidence in scope and retain
the remaining implication or a compound conclusion. The kernel checks the
introductions, eliminations and argument definedness. The compiler looks
through up to 32 premises per explicit argument. Tests cover a missing
premise, a wrong enum type with the same representation, an undefined
argument, a runtime claim and erasure in all three modes
(`e2e_applied_proofs`, `negative_proof_let`, PROOF-016, PROOFSRC-005).
A parameter of a Law or proof, and a `const` by-value parameter or the trailing result
type of a verified function, template specializations and member functions included, may
be refined by an index over the parameters before it: the body supposes the membership
of each parameter, a caller owes it for the arguments it passes, and the index is proven
defined (`SPEC.md` DEP-002, DEP-006). In a verified function the index reads only
`const` by-value parameters, never the object of a member function. A parameter beside
it may have a default argument, whose value owes the membership at each call that relies
on it; families of equal spelling are told apart by the scope that declares each; and an
index names what stands before its binder, so a name a later parameter hides is the one
it hides. Tests cover these rules (`e2e_dependent_signatures`,
`e2e_dependent_signature_scopes`, `negative_dependent_signatures`).
Until this was so, a binder ranged over the whole base type, so a quantified
premise was stronger than written and a trusted law over a refined parameter
was assumed of every base value; both proved false claims (`TRUST.md` 36.3).
Evidence: `e2e_refined_quantifiers` and its refused twin,
`negative_quantified_propositions`, `unit_quantified_propositions_test`.
Conjunction is `IMPLEMENTED` for supported predicates. Nested `&&`
works in Laws, direct proofs, preconditions, postconditions and `assume`, under
quantifiers and implications. Introduction proves both sides; elimination exposes
either side of a checked premise. Written `refl`, `exact`, `apply`, and `rewrite`
compose with conjunctive goals, and arithmetic automation uses explicit evidence
for conjunctive facts. This adds two kernel rules (core/kernel 0.4.0), no
assumptions or axioms. Formal propositions now also compose as `&&` operands;
logical equivalence `<->` lowers to both implications, using those same rules.
`apply` can select either conjunct, including either direction of an
equivalence. It infers omitted arguments from the selected conclusion and
retains every intervening premise in order. `exact` requires the entire
proposition up to conversion. Disjunction is `IMPLEMENTED` using the two
kernel rules of core/kernel 0.5.0. Introduction needs one side and elimination
requires both cases. Neither projection nor excluded middle is available
(`e2e_disjunction`, PROOFSRC-003, PROOFSRC-004).
In a verified `if` or loop condition, `&&`, `||`
and `!` are elaborated into the routes they select between (SPEC.md 12.7). A loop
invariant states `&&` and `||` as a contract does, the conjunction and the
disjunction of its operands, each specified on its own and nested to any depth
(EXPR-016, SPECEXPR-002; `e2e/conditions.sh`, `negative/conditions.sh`).
A connective restates its first operand's truth where it restates that
operand, and owes the operand's definedness once beside it, so a chain of
`&&`, `||`, `->` or `?:` whose operands owe definedness states each operand's
requirement once. Each once restated its first operand whole, requirement and
all, in both what it states and what it requires, so a postcondition of
eighteen guarded disjuncts doubled at every level and aborted the compiler
with `std::bad_alloc`; those chains, `&&` and `||` alternating, and `?:` arms
now verify in moments in every standard, and a late operand undefined where
it is reached is still refused (`e2e_specification_chains`,
`negative_specification_chains`). A connective that would state more than
`kMaxSpecificationNodes` (2^20) nodes is refused by name before it is built;
nested equivalences, which restate both operands, still double, and a loop
invariant of twenty-three is refused there. Proof search also bounds the
size of the propositions it explores. A smaller invariant of nested
equivalences can still exhaust that search and remain unproven.
As a value in a specification's term, beneath `!` or compared with a result,
`&&` and `||` owe their second operand's definedness where the first selects
it, as the `?:` C++ evaluates; they once owed it unguarded, so a postcondition
naming a subtraction's overflow by sums it forms only where they fit, beside
`__builtin_sub_overflow` and a struct's default member values, was refused
(`e2e_term_short_circuits`). One whose second operand is reached where it is
undefined is refused in every standard (`negative_term_short_circuits`).
Automation takes cases on a disjunction inside a conjunctive premise, such as
a callee's `r <= a && r <= b && (r == a || r == b)`; on the order a disjunctive
goal's first side states, machine order being total, so `b0 > 0 || (a == a0 &&
b == 0)` holds where `b0 <= 0` gives the rest, while `x == 0 || x != 0` is
still not built; on a selection in a disjunctive goal; and, where nothing else
closes a goal, on a selection a premise states something about, such as the
route fact of a Boolean local holding `c ? true : d`. Where nothing else closes
a goal, it also uses an implication in scope whose premise it proves rather
than finds as stated, such as a callee's `(s == 0 && e != button) -> r == 0`
called with `e` the timeout. Such a local read in a
later condition is split where that condition stands, as the composed
contract nests it. Each case is a kernel rule checked on its own; none adds
an assumption. A value a body computes with `&&` or `||`, in a declaration, an
assignment or a call's argument, is the `?:` C++ evaluates, `a ? b : false` and
`a ? true : b`, so an operation in the second operand owes its conditions only
where it is evaluated (VERIFIED-021, EXPR-015); a returned `?:`, `&&` or `||`
is a return of its own on each route its condition selects. In a pure
function's definition and in a contract's term, such as `result == (a && b)`
or `(a || b) ? 1 : 0`, they are the same conditional values, each operand
owing its conditions without the other's guard, so a definition dividing under
a first operand that guards the divisor is refused rather than admitted.
Everything else is reported as unsupported and produces no obligation. See
`docs/ARCHITECTURE.md` 95 for the implemented structure and `TRUST.md` 4 for what
must be trusted.

A precondition is supposed, never granted: `expects (P) ensures (Q)` states
`P -> Q`, and the premise reaches a proof only through implication
introduction. `assume` names that premise and is an error where the goal
supposes none. `rewrite` then uses an equality to transform the goal, so a
conditional Law whose conclusion needs its premise to be _used_ is provable.

Verified functions support pure return expressions, `if`/`else`, nested blocks,
integer parameters and results, one `ensures` comparison, and any number of
`expects` comparisons, which conjoin (`SPEC.md` 11.5): the body supposes each in
turn, and a verified caller proves each separately. Comparisons are `==`, `!=`,
`<`, `<=`, `>`, `>=`, with logical negation. The generated single-return
goal is `forall parameters. P1 -> ... -> Pn -> Q[R/result]`. A Law still
accepts at most one `expects` clause. Automatic evidence first tries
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

Unsigned `+`, `-` and `*` are the ring of integers modulo `2^width`: every
commutative-ring identity is definitional, comparisons are normalized only as
the machine type allows, and order consequences (`i < n` gives `i + 1 <= n`)
are proven by a linear-arithmetic rule whose certificates the kernel checks
against a constraint system it states itself, wrapping included. When
definitional equality and premise rewriting do not close a goal, automation
tries linear arithmetic over the premises, then rewriting with premise
equalities and with equalities between variables that arithmetic establishes.
A contradictory path is proven from its contradiction. See `SPEC.md` 7.1.1, 7.5
and 29.2.

Signed `+`, `-`, `*` and unary `-`, `/` and `%`, and integral conversions are
verified with their exact C++ semantics (`SPEC.md` 29, RFC 0019). Each
operation C++ defines only under a condition owes it on every path that
evaluates the operation: the exact result is representable, the divisor is not
zero, the operands are not the least value and `-1`, a value converted to a
signed type fits it (in every C++ mode). The obligation supposes the path's
guards, the `?:`, `&&` and `||` outcomes that select the operation, and only
the postconditions of calls C++ sequences before it, never the operation's own
result; afterwards the path supposes what was proven. Promotions and the usual
arithmetic conversions are the ones Clang recorded, and each operation is
performed in the common type they select, so two `unsigned char` values add as
a signed `int`; explicit integral casts are the conversions they name.
`char8_t`, `char16_t` and `char32_t` are the unsigned integers C++ makes them,
at the width Clang gives them, and `wchar_t` has the width and signedness the
Clang driver reports for the target. A bit-field holds the values of its width
and promotes by it, as Clang records, and a store into one owes that the value
fits, signed or unsigned, since C++ leaves the value of one that does not to the
implementation (C++20 [expr.ass], [dcl.init]; DECLCOVER-011). A specification's
C++ condition holds only where its operations are
defined, and a `pure` function, a total definition, refuses them. A `verified
pure` function whose contract states preconditions is a definition guarded by
them (`SPEC.md` PURE-008): a contract clause, a law, a proof's proposition, a
refinement's predicate or a loop invariant applying it owes them at its
arguments, under the outcomes of the `?:` that select it, as part of what it
states, and nothing supposes them; a verified body calling it owes them as any
call's precondition, a ghost's initializer included, so a verified pure body
may apply one. A pure function that is not verified applying one, a measure
applying one and a proof instantiated at a term applying one are refused by
name, and so is a validation of a refinement whose predicate applies one
(`e2e_verified_pure_applications`, `negative_verified_pure_applications`).
A clause may also apply a verified pure function whose body the core does not
unfold, such as one running a loop, where its contract characterizes it
(`SPEC.md` SPECEXPR-006): the application is a value of which only the
normal-return contract is known, equal arguments give one value, and its
preconditions are owed where it is evaluated; any other application, and one
under a quantifier, is refused with the reason
(`e2e_characterized_applications`, `negative_characterized_applications`).
Quotient and remainder by a constant are exact in linear arithmetic.
For unknown divisors the linear constraints bound the remainder. The
automation uses checked integer lemmas to bound the quotient and reconstruct
the dividend. A product of unknowns is
related to its factors by lemmas the automation proves and the kernel checks
(`compiler/automation/src/nonlinear.cpp`): where what the path established --
a precondition, a guard, a refinement, an invariant -- bounds each factor by
constants, a product of two to four factors lies between the least and the
greatest products of the bounds, the four McCormick inequalities relate it to
its factors, a square of either sign is not negative, and a common factor that
is not negative keeps the order of the other two. A signed product is shown
representable where each operand's proven range lies in a type narrow enough
that the kernel decides the product fits from the types alone. A quotient
guard can also establish representability where neither type alone suffices.
Examples of widening include two values promoted from 8- or 16-bit types, except two
`unsigned short` values, or two `int` values each converted to `long long`
before they are multiplied (`fixtures/integration/ledger.cpp`,
`Ledger::line_amount`; `fixtures/nonlinear_arithmetic.cpp`). Shifts, bitwise
operators and conversions to or from `bool` are verified as the
machine-arithmetic section below states.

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
assigned, as in `found -> where < n`, because a read in a specification states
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
(`k > 0u -> a[0] == a[0]`). Copying a struct reads every member, as its
member-wise copy does, and so does a range-based `for` that copies each
element; one that binds a reference does not. A local of a class whose
constructor is verified starts with the flags its construction leaves: each
member the constructor initializes assigned, every other one false (see
constructors below). A class whose constructor is not verified, or that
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
type and declares no class or local array, and named only to read, assign or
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
statement. An init-statement of a `switch` is one
libclang does not expose at all (not as a child, nor at its position), so the
analysis text writes it as the statement C++ defines it to be, before the
`switch` and in a block with it, where its objects end
(`PROTOTYPE`; `e2e_head_initializers`, `negative_head_initializers`). Refused by
name: a `case` or `default` label anywhere but directly in its switch's body
(Duff's device), a statement before the first label, a GNU case range, an
init-statement of a switch whose body is no block, and any init-statement of a
range-based `for`. A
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

Refinement types are `IMPLEMENTED`. `type R = T where (P);` and its indexed form
declare a verification-level type over an ordinary C++ base type, lower to the
alias the program keeps, and make membership an obligation at every site a value
enters the type. Refined parameters supply their predicate to the body and refined
results are proven on every return. The boundary is stated under
[Refinement status](#refinement-status).

`contradiction e;` is `IMPLEMENTED` (`GRAMMAR.md` 5.6, CASE-011, CASE-013).
The compiler instantiates the named evidence and checks its premises.
It first seeks a linear certificate refuting the established equality
together with the arithmetic facts in scope. If that search finds none,
it asks for a proof that the equality implies `False` under the original
premises. This lets the proof use both branches of a disjunction. The
kernel checks the closed proof and its application to the named evidence.
Neither search sees the enclosing goal. Only a derivation of `False`
allows falsity elimination to close that goal, including an equality of
two records. A failed search leaves the claim unproven (CASE-015).

`e2e_contradiction` and `negative_contradictions` exercise a statement, an
omitted enum state and a runtime branch under alternatives. They also
distinguish odd and even multipliers in a modular equality.
`unit_contradiction_test` checks that an invalid proof from automation
cannot discharge a reachable omission even when the goal is reflexive.

`formal/rocq/Derived.v` states the direct linear case as a derived rule. The checker's
verdict on it does not depend on the goal, and what it is accepted for is that
the context cannot occur (`chk_contradiction`, `contradiction_goal_free`,
`contradiction_sound`; `KERNEL.md` 17). Three rows of
`tests/kernel/check_edges.tsv` and `kernel_derived_rules_test` check the same of
the C++ kernel, and a mutation that drops the named evidence from the refuted
facts is caught (`contradiction-names-its-evidence`).

Omitting a case is `IMPLEMENTED`. Writing `omit label by contradiction e;` inside a
`cases` statement accounts for a case without an arm (`GRAMMAR.md` 5.7,
`SPEC.md` `CASE-004`) and is the only way a case goes uncovered. An absent arm
with no omission stays non-exhaustive, and the engine never searches the
surrounding context to decide that a missing arm was meant (`CASE-005`), so an
accidental omission and a proved impossibility stay distinguishable. The
evidence is checked under the omitted case's own discriminator premise, residual
cases included. Each omission is an obligation of its own (`CASE-012`,
`CASE-016`): origin `OmittedCase`, an identity that includes that origin, a goal
stated apart from the proof it is written in, and evidence the kernel checks
against that goal. The trust report counts them as `Omitted cases proven`, apart
from the laws they occur in.

Claiming a runtime path impossible is `IMPLEMENTED`. A `contradiction e;` written as
a statement of a verified body claims that no execution reaches it (`GRAMMAR.md`
5.6, `SPEC.md` `VERIFIED-023`, `VERIFIED-045`). The claim is checked where it
stands: the named proof, instantiated at arguments read at the versions current
there, and every fact of the path - preconditions, branch conditions, loop
invariants, callee postconditions - are refuted into `False` by the same
mechanism a proof uses. The path ends at the claim, so what follows it owes
nothing. Each claim is an obligation of its own (`CASE-012`, `CASE-016`): origin
`ImpossiblePath`, an identity that includes that origin, the path's facts closed
over `False` as its goal, and evidence built only once the proof it names has
been admitted. It is never proven any other way, and one resting on a callee's
postcondition waits for that callee to be proven. The trust report counts them
as `Impossible paths proven`. A function with a claim has partial-correctness
conditions, since a path ending in one returns no value. C++ comes first
(`WORD-011`): where the translation unit gives `contradiction` any other
meaning, the statement stays ordinary C++ and a warning says so. In a function
that is not verified it is refused. The statement erases to an empty statement,
so an unbraced `if` whose body it was keeps one (`ERASE-016`). The evidence is a
proof declaration; a law without a written proof cannot be named, exactly as in
a proof body, and neither can a trusted law, which a proof body may name
(`TRUSTED-006`). A claim naming a proof that rests on a trusted law rests on it
too, and so do its function's contract and every caller's.

Proof-side `cases` is `IMPLEMENTED` as a representation-independent engine:
subject analysis, arm matching, binders and scope, nesting, exhaustiveness,
evidence construction, dependency checking, diagnostics and erasure are shared
by every representation and produce evidence for existing kernel rules. What
states a value has comes from a decomposition provider for its resolved C++
type.

Six representation families are `IMPLEMENTED`:

| Representation      | States                                                                                       |
| ------------------- | -------------------------------------------------------------------------------------------- |
| enumerations        | one case per distinct enumerator value, residual `unnamed`                                   |
| `std::variant`      | `alternative<i>` per index, residual `valueless`                                             |
| `std::optional`     | `some(value)`, residual `none`                                                               |
| `std::expected`     | `value(payload)`, residual `error(reason)`                                                   |
| pointers            | `null`, residual `non_null`                                                                  |
| products            | one `components(...)` arm: records, `std::pair`, `std::tuple`, `std::array`, built-in arrays |

Tagged sums share one mechanism and products share another, so these are two
provider implementations rather than six. Nesting composes generically in both
directions. `std::expected` is gated on the C++23 library. Representations with
no provider are still refused at the provider boundary by name, and arm syntax
does not make a class a sum. A statement is read with at most 64 arms, omissions
included, and arms nest at most 32 deep. See `SPEC.md` 20.1 and 20.4 for the
boundary, and `TRUST.md` 19 for what each provider does and does not state.
Each split elaborates to conditional elimination at a boolean discriminator;
`formal/rocq/Derived.v` proves that it is accepted exactly when each case proves
the goal with its discriminator's truth or falsity supposed, and that it is
sound (`chk_split`, `split_sound`; `KERNEL.md` 17). Three rows of
`tests/kernel/check_edges.tsv` and `kernel_derived_rules_test` check the same
of the C++ kernel, and mutations that drop a case's premise or leave the goal
unshifted past the split's hole are caught (`cases-*`).

`cases` and `decompose` are also `IMPLEMENTED` as statements of a verified
function's body (`SPEC.md` 20.7, `CASE-017` to `CASE-020`), over values that can
change. The subject is read at the versions current where the split is written;
each arm continues the path with its case's discriminator as a fact, and the rest
of the body is verified once per arm, exactly as the proof-side split supposes
each case. An arm holds only nested splits and a `contradiction` claim that ends
its path; an omitted case is an omitted-case obligation checked against the
path's facts. A case fact is about one version: after a write, a write through a
reference that may alias it, a call that may change it, or at the head of a loop
that writes it, the storage has a new version that no earlier fact describes.
Invalidation is the storage model's own, not a mechanism of the case engine. The
path walk re-checks that every state has exactly one arm, so no state's path can
be dropped. A split erases to an empty statement.

What a split can reach is what verified bodies model. A local aggregate is
tracked member by member and has no single value, so it is split through its
members. A `std::optional`, `std::variant` or `std::expected` local or
parameter is one place: a construction, an assignment, `emplace` or `reset()`
gives it a new version, so a split after a write reads the state the write
established and nothing known of the payload before it (`e2e_sum_type_operations`).
An operation that replaces or ends a payload -- an assignment, `emplace`, `reset()`,
`swap` -- is refused where destroying a payload the type may hold runs a destructor the
program provides, since that destructor's precondition and effects are not modeled
there (`SPEC.md` CLASS-020, `negative_sum_type_operations`).
Verified code cannot reassign a pointer local, so a split over one reads a value
that does not change within the body. A split's binders are declared once for the
statement as written, so in a function template whose specializations bind
values of different types, the specializations that disagree are refused.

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

Induction is implemented over unsigned machine integers and over `@N` (see
[Case analysis and induction status](#case-analysis-and-induction-status)). The
implementation refuses induction over signed integers, structures, pointers
and collections. Recursive functions need a measure. The compiler can reuse
proof search across compilations as described under [Proof caching status](#proof-caching-status).
Its memory model covers places, versions and capabilities
(`SPEC.md` 12.10) and the storage generations of the standard container subset
(RFC 0020), described below. The rest remains `SPECIFIED`. `trusted law` and `unsafe` are
implemented and described under
[Unsafe and trusted boundary status](#unsafe-and-trusted-boundary-status).

---

# Current project state

Outside that slice, C++L should be considered primarily a **language and verification-system specification**.

The following documents define the intended direction:

```text
README.md
SPEC.md
DESIGN.md
FOUNDATIONS.md
TRUST.md
COMPATIBILITY.md
ROADMAP.md
SECURITY.md
ACKNOWLEDGEMENTS.md
STATUS.md
```

Unless implementation evidence says otherwise, documented features should be treated as:

```text
SPECIFIED
```

rather than:

```text
IMPLEMENTED
```

---

# Current milestone

The current milestone is the release 1.2.0, "Production-Ready Mathematical
Foundation". [ROADMAP.md](ROADMAP.md#120---production-ready-mathematical-foundation)
states its scope and criteria, and [the record below](#120-release-criteria) the
state of each group of them. It completes the formal core over the subset the
earlier milestones verify: collections with extensional equality, induction and
measures over `@N`, symbolic refinement indices, propositions as invariants, and the
contracts of construction, destruction and dispatch with effects.

The milestone before it brought the verified fragment to the shape of parser and
accounting code built from several translation units, as four `PROTOTYPE` or
`PARTIAL` slices that compose: contracts cross translation units through
verification interfaces (RFC 0017), non-virtual member functions are verified
over their implicit object's storage (RFC 0018), signed arithmetic, division
and integral conversions carry their defined-behavior obligations (RFC 0019),
and `std::array`, `std::vector`, `std::string` and dynamic-extent `std::span`
are used through trusted library summaries with proved bounds and storage
generations (RFC 0020). `e2e_integration_ledger` verifies one program of three
units that uses all four, with every trusted law, unsafe block and library model
named across the units, compiles it to the same code as its hand erasure, and
its refused twins fail closed (`negative_integration_ledger`,
`e2e_cross_feature`, `negative_cross_feature`). The kernel gained the six
primitives of RFC 0019 and no rule or axiom (core/kernel 0.8.0). What each
slice leaves out is stated in its own section below. Memory reasoning beyond the
storage model and the container subset, and SMT automation, come later.

An earlier milestone completed the imperative foundation: verified functions
verify every return path through `if`/`else`, including
compositional calls in guards and returns, locals, assignments and their
updates, and `while`/`for` loops against explicit invariants (partial
correctness). All six integer comparisons are
represented structurally. The original function/call slices use seven rules;
path composition adds one conditional-elimination rule, and machine arithmetic
adds one linear-arithmetic rule; conjunction adds introduction and elimination,
bringing the core to eleven at that point, with zero logical
assumptions and zero runtime checks. Locals and loops add none. Unsigned arithmetic is
normalized as a ring modulo `2^width`, and order consequences are kernel-checked
(ROADMAP large slice 1). Propositions, written proofs, refinement and indexed
refinement types, termination and, over unsigned machine integers, induction
followed, as stated below.

Original target, for reference:

```text
formal core
    ↓
trusted kernel
    ↓
verification IR
    ↓
Clang semantic bridge
    ↓
C++L syntax
    ↓
proof erasure
    ↓
ordinary C++
```

The project should not claim broad language implementation before the proof semantics and trust model are sufficiently defined.

---

# Core language status

| Capability                    | Status        |
| ----------------------------- | ------------- |
| C++L language mission         | `IMPLEMENTED` |
| Genuine C++ superset model    | `IMPLEMENTED` |
| `law` declarations            | `IMPLEMENTED` |
| rejection of Law `ensures`    | `IMPLEMENTED` |
| `proves` clauses              | `IMPLEMENTED` |
| proof declarations            | `IMPLEMENTED` |
| scoped proof references       | `IMPLEMENTED` |
| proof identifier keywords     | `IMPLEMENTED` |
| `refl` / `exact` / `apply`    | `IMPLEMENTED` |
| proof instantiation `q(t)`    | `IMPLEMENTED` |
| `expects` clauses on laws     | `IMPLEMENTED` |
| `assume`                      | `IMPLEMENTED` |
| `rewrite`                     | `IMPLEMENTED` |
| `contradiction`               | `IMPLEMENTED` |
| multi-statement proof bodies  | `IMPLEMENTED` |
| proof `let`                   | `IMPLEMENTED` |
| proof case analysis `cases`   | `IMPLEMENTED` |
| case splits in verified code  | `IMPLEMENTED` |
| proposition types             | `IMPLEMENTED` |
| explicit `Eq<T>` propositions | `IMPLEMENTED` |
| direct proposition proofs     | `IMPLEMENTED` |
| universal quantification      | `IMPLEMENTED` |
| implication                   | `IMPLEMENTED` |
| conjunction                   | `IMPLEMENTED` |
| logical equivalence           | `IMPLEMENTED` |
| disjunction                   | `IMPLEMENTED` |
| existential quantification    | `IMPLEMENTED` |
| dependent types               | `IMPLEMENTED` |
| symbolic refinement indices   | `IMPLEMENTED` |
| indexed collection membership | `IMPLEMENTED` |
| refinement types              | `IMPLEMENTED` |
| algebraic data types          | `NOT PLANNED` |
| runtime pattern matching      | `NOT PLANNED` |
| impossible-state elimination  | `IMPLEMENTED` |
| impossible runtime paths      | `IMPLEMENTED` |
| definitional equality         | `IMPLEMENTED` |
| propositional equality        | `IMPLEMENTED` |
| normalization                 | `IMPLEMENTED` |
| `induction`                   | `IMPLEMENTED` |
| well-founded recursion        | `IMPLEMENTED` |
| termination checking          | `IMPLEMENTED` |
| `expects` on functions        | `IMPLEMENTED` |
| `ensures` on functions        | `IMPLEMENTED` |
| `old(e)` entry values         | `IMPLEMENTED` |
| `pure`                        | `IMPLEMENTED` |
| `verified`                    | `IMPLEMENTED` |
| verified-call composition     | `IMPLEMENTED` |
| path-sensitive `if`/`else`    | `IMPLEMENTED` |
| integer comparison predicates | `IMPLEMENTED` |
| locals and assignments        | `IMPLEMENTED` |
| `invariant` on loops          | `IMPLEMENTED` |
| partial-correctness contracts | `IMPLEMENTED` |
| `ghost`                       | `IMPLEMENTED` |
| `unsafe`                      | `IMPLEMENTED` |
| `trusted`                     | `IMPLEMENTED` |
| `decreases`                   | `IMPLEMENTED` |
| proof erasure                 | `IMPLEMENTED` |

The mission row covers the pipeline from Laws to native output for the
supported subset. The ledger and cross-feature tests exercise that pipeline
across translation units, including the refused counterparts
(`e2e_integration_ledger`, `negative_integration_ledger`, `e2e_cross_feature`,
`negative_cross_feature`). The release criteria are tracked separately.

In the ordinary C++ path the driver leaves compilation to Clang. A type
named `verified`, `pure` or `unsafe` can precede a declarator with repeated
GNU attributes or an assembler label. A declaration using a type named
`ghost` can have C linkage. The recognizer resolves ordinary uses of
`ghost` before checking prefixes on declarations it would erase. A C++
specifier, attribute or template header on an erased declaration is refused
so it cannot attach to the next declaration. See `conformance_words_as_cpp`,
`conformance_target_standard_isolation` and `negative_linkage_specification`
(CXX-001 to CXX-004, WORD-015, WORD-018, FFI-011).

A Law states one `proves` conclusion after at most one `expects` premise.
`ensures` is invalid here (LAW-001, `GRAMMAR.md` 3). Compilation discards a
malformed declaration together with its proof body, including a malformed
`trusted law`. The next valid declaration keeps its own proof
(`unit_recognizer_test`, `e2e_applied_laws`, `e2e_class_laws`).

Proof `let` (RFC 0024): `let h : P = e;` and `let h : P = { ... }` establish
`P` inside a proof body, by evidence used as `exact` uses it or by a nested
body that closes `P`, and name it for the statements after it. It elaborates to
an implication introduction eliminated at the evidence for `P`, so it adds no
kernel rule and no trust; evidence resting on a trusted law makes the claim
relative to it. Driven by `e2e_proof_let` and `negative_proof_let`; normative
text `SPEC.md` 15.6.7 (`PROOF-012` to `PROOF-015`) and `GRAMMAR.md` 5.10, for
C++L 1.1.0. The derived rule is stated and proven in `formal/rocq/Derived.v`:
the composition is accepted exactly when the evidence proves `P` in the
context standing at the `let`, without `h`, and the rest proves the goal with
`P` supposed, at the top and underneath the goal's quantifiers, and it is
sound (`chk_let`, `chk_let_quantified`, `check_let`, `kernel_let`,
`let_sound`, `kernel_let_sound`; `KERNEL.md` 17). Six rows of
`tests/kernel/check_edges.tsv` pin its verdicts in the model and the C++
kernel alike, `kernel_derived_rules_test` checks the same equation of the C++
kernel over generated derivations, and five mutations break the elaboration's
scope, evidence, body end and restated goal (`scripts/test-mutations.sh`
`let-*`). That the generator builds the composition rests on reading.
`IMPLEMENTED`: its behavior is the derived rule above, covered by end-to-end,
refusal, edge-table, generated-derivation and mutation tests.

---

# Proof system status

| Capability                           | Status        |
| ------------------------------------ | ------------- |
| Core proof calculus                  | `SPECIFIED`   |
| Propositions-as-types model          | `SPECIFIED`   |
| Trusted proof kernel architecture    | `IMPLEMENTED` |
| Kernel implementation                | `PROTOTYPE`   |
| Proof-term representation            | `IMPLEMENTED` |
| Proof-term binary/serialized format  | `IMPLEMENTED` |
| Equality checking                    | `IMPLEMENTED` |
| Substitution                         | `IMPLEMENTED` |
| Dependent application of type families | `NOT STARTED` |
| Universal introduction               | `IMPLEMENTED` |
| Universal elimination                | `IMPLEMENTED` |
| Implication introduction             | `IMPLEMENTED` |
| Implication elimination              | `IMPLEMENTED` |
| Hypothesis context                   | `IMPLEMENTED` |
| Equality substitution (rewriting)    | `IMPLEMENTED` |
| Conditional elimination              | `IMPLEMENTED` |
| Machine-arithmetic normal form       | `IMPLEMENTED` |
| Linear arithmetic (certificates)     | `IMPLEMENTED` |
| Conjunction introduction/elimination | `IMPLEMENTED` |
| Disjunction introduction/elimination | `IMPLEMENTED` |
| Falsity elimination                  | `IMPLEMENTED` |
| Existential introduction/elimination | `IMPLEMENTED` |
| Induction checking                   | `IMPLEMENTED` |
| Dedicated refinement kernel rules    | `NOT PLANNED` |
| Normalization engine                 | `IMPLEMENTED` |
| Kernel termination checker (recursive kernel definitions) | `NOT STARTED` |
| Serialized proof certificate format  | `IMPLEMENTED` |
| Kernel fuzzing (in-suite, structural) | `PROTOTYPE`  |
| Kernel fuzzing (persistent fuzz target) | `PROTOTYPE` |
| Kernel property testing              | `PARTIAL`     |
| Kernel rejection tests               | `PROTOTYPE`   |
| Mechanized core calculus             | `PARTIAL`     |
| Meta-theory / soundness proofs       | `PARTIAL`     |

The native checker is the sole authority for core proof acceptance.
The kernel target links no other C++L component. Its toolchain and
C++ standard library remain dependencies of the logical checker.
The compiler rechecks accepted evidence before publishing it. The
standalone rechecker also checks evidence without linking the proof
producer (`architecture_dependency_boundaries`,
`architecture_recheck_boundary`, `unit_evidence_authority_test`).
The architecture row covers this separation of authority. The maturity
of individual kernel rules and the formal correspondence of the native
implementation are tracked separately.

The kernel implements nineteen rules:

```text
1. Reflexivity
2. Equality substitution
3. Universal introduction
4. Universal elimination
5. Implication introduction
6. Implication elimination
7. Hypothesis use
8. Conditional elimination
9. Linear arithmetic
10. Conjunction introduction
11. Conjunction elimination (left or right)
12. Disjunction introduction (left or right)
13. Disjunction elimination (a case for each side)
14. Falsity elimination (any goal, from evidence for False)
15. Induction (a universal over an unsigned machine integer type, from P(0) and
    the step below the type's maximum, or over `@Z` under the exact guard
    `0 <= n` of its binder, from P(0) and the step at nonnegative values; the
    kernel recovers the motive and states both premises)
16. Existential introduction (a witness of the binder's type, and evidence for
    the body at it)
17. Existential elimination (evidence for the existential, and for the goal
    from any value satisfying its body, stated by the kernel)
18. Floating-point facts (a row of the float lemma table)
19. Integer facts (a row of the integer lemma table)
```

The native checker represents the nineteen rules as typed proof
constructors. Rules 1, 2, 8 and 9 check normalization, substitution
under binders, both cases of a conditional and linear certificates over
the arithmetic translation in `KERNEL.md`. The translation accounts for
machine width and wrap. Coverage includes changed motives, malformed
evidence and certificate coefficients (`kernel_check_edges_test`,
`kernel_substitution_property_test`, `kernel_normalization_edges_test`,
`kernel_arithmetic_test`, `kernel_model_oracle_test`, `e2e_proof_evidence`).

In a disjunction, proof search can expose a conditional definition on
either side of an equality under conjunctions and disjunctions. It looks
through up to 32 leaves in the same scope per attempt. It transports the
whole goal by a checked definitional equality. An altered branch, binder
or definition can invalidate the evidence (`unit_arithmetic_test`,
`e2e_disjunction`, EQ-001, EQ-007, PROOF-002). Search remains bounded.

Rules 3–7 and 10–14 are implemented by the native checker. It checks
the binder type, the substituted body, the shifted hypothesis and each
premise, including both branches when eliminating a disjunction. The
bounded search can specialize a universal in stages when later arguments
depend on earlier ones. Either arm of a guard may suggest a value. The
proof must establish that guard before it can use the conclusion, even
when the conclusion is false. Coverage includes three successive
specializations, altered hypotheses, replay and erasure
(`kernel_check_test`, `kernel_adversarial_test`, `unit_arithmetic_test`,
`e2e_disjunction`, FORALL-001, PROOF-002). The mechanized correspondence
of the native implementation is tracked separately.

The guarded form of rule 15 and the observation at a key (RFC 0036,
core/kernel 0.15.0 to 0.17.0) are `PROTOTYPE`. Type families are no kernel type:
an indexed refinement, its symbolic indices included, reaches the kernel as the
predicate of its instance, which is why "Dependent application of type families"
stays `NOT STARTED`.

`KERNEL.md` states each rule with its side conditions exactly, and how far they
are mechanized. The two mechanization rows are `PARTIAL`: a Coq model of the
checking judgment (`formal/rocq`, KERNEL.md 17) proves that whatever evidence it
accepts establishes a true proposition, relative to two stated premises,
normalization preserving meaning and the arithmetic translation being exact;
discharges both for models of the kernel's normalization, its arithmetic
translation and its certificate checker (`check_sound_closed`), leaving only
conditions on the interpretation and the definitions; and proves, with no
premise, that rules 2 to 8 and 10 to 15 cannot establish `False`. It covers
the mathematical integers `@Z` of `cppl-core-0.11.0`, exact where a machine
type wraps, with no new premise (`z_exact`, `z_typing`), and states `@N` and
the conversions between the machine integers and `@Z` as obligations lower
them (`Domains.v`), and the compositions of rules proof statements elaborate
to as derived rules, each accepted exactly when its parts are (`Derived.v`).
It rests on no axiom.
The C++ kernel is not proven to implement the model, so it stays in the logical
TCB (`TRUST.md` 41).

They act over propositions built from equality, universal quantification,
implication, conjunction, disjunction and `False`. `False` has no introduction
rule (`TRUST.md` TCB-CORE-017): evidence for it comes from a hypothesis, from an
elimination, or from linear arithmetic refuting its facts with no goal taking
part (core/kernel 0.8.0). The kernel's terms are variables,
machine-integer literals, applications of admitted definitions, observations of
an abstract value (at a constant position, at an index that is itself a
term, or at a key of the type a lookup names), and primitives: wrapping addition, subtraction and multiplication, the
six comparisons, boolean negation and selection, and those of RFC 0019:
representability of an exact sum, difference or product, truncating quotient
and remainder, and integer conversion. It admits no recursion, which
is why it needs no termination checker of its own yet (`SPEC.md` 22.2, 22.4): a
recursive verified function terminates by its measure's descent obligations,
which the kernel decides as ordinary propositions, and is never admitted as a
definition it could unfold.

Reflexivity decides definitional equality by normalization, which puts machine
arithmetic in polynomial normal form modulo `2^width` and comparisons in
canonical form (`SPEC.md` 7.1.1). Linear arithmetic concludes an equality or
comparison from facts whose evidence it checks, by checking a certificate
against the integer constraint system it states for them (`SPEC.md` 7.5). It
concludes `False` when the certificate refutes the facts alone, and falsity
elimination then closes any goal from that (`FOUNDATIONS.md` 26).
Property testing checks every acceptance against an independent finite model
of the core (`tests/support/kernel`, `tests/kernel/model_oracle_test.cpp`):
derivations built rule by rule with deliberate defects, arithmetic certificates
proposed by the untrusted refutation search, and automation's evidence, each
accepted goal evaluated at every assignment of small types and at sampled
values of wide ones; and normalization, substitution and shifting, each checked
to keep a term's value. The generator exercises guarded induction and
substitution into lookup keys under binders. For each of the nineteen
rules the seeded run requires both accepted evidence and rejection of
deliberately damaged evidence. It is `PARTIAL` because the model's carriers are finite
and wide types are sampled, so a finding is a defect while its absence proves
nothing.

Universal elimination instantiates quantified evidence at a term. The kernel
checks the evidence against the proposition it is eliminated from, derives the
argument's type itself, and obtains the resulting proposition by its own
capture-safe substitution. Several arguments are several eliminations; there is
no multi-argument rule.

Implication introduction supposes a premise and puts it in the kernel's own
hypothesis context; implication elimination discharges one against evidence for
it. A hypothesis is usable only where an enclosing introduction placed it, and
is restated for the binders it is used beneath. No rule anywhere admits a
premise on its own.

Equality substitution transports evidence through a proposition context. It is
a genuinely new capability rather than sugar over the others: without it,
evidence for `a = b` closes a goal that already is `a = b` and can do nothing
else. The kernel performs the substitution itself - the context is given to it,
its hole type-checked against the type the equality is stated at, and the
resulting proposition derived rather than accepted. Symmetry, and rewriting in
the opposite direction, are this rule at another context; neither is primitive
and neither is inferred.

Written proof declarations added no rule of their own: `refl`, `exact`,
`apply`, `assume`, `rewrite` and `contradiction`, and the arms and omissions of
`cases` and `decompose`, elaborate into terms built from these rules.
`formal/rocq/Derived.v` states the compositions of proof `let`, `assume`,
`rewrite`, `apply`, proof instantiation, definitional conversion of an
equality, a split of `cases`, `contradiction` and `induction` with written
arms as derived rules, and proves each accepted exactly when its parts are,
and the `let`, the conversion, the split, the contradiction and the induction
sound (`KERNEL.md` 17). Automation's symmetry, definitional evidence, boolean
case analysis, contract linkage, rewriting through the motive it builds and
splitting on a selection inside a premise are stated the same way, and so are
a proof's closure over the trusted laws it rests on, the discharge of those
laws where a relative proof is used, and an omitted case's closure.

Proof terms, arithmetic certificates included, have a versioned canonical
serialization: the proof evidence of one compile
(`compiler/artifact/include/cppl/artifact/evidence.hpp`, format version 1).
`cppl --cppl-emit-evidence=<file>` writes, for a compile that verifies, the
definitions the kernel admitted and every obligation and proof of a law
instance with its proposition, its trusted premises and the proof term the
kernel accepted; a compile that fails leaves none. `cppl-recheck <file>`
(`tools/cppl-recheck`) reads it as untrusted input, bounded and refused whole
unless it is canonical and of this format, kernel and core version, and checks
every proof again with the kernel alone (`TRUST.md` 32.3). An entry proven
relative to the trusted premises it lists is reported `RELATIVE` with their
names and counted apart from those proven assumption-free; a premise with no
name refuses the document (TCB-RECHECK-003). The same depth limit covers the nested implications the reader reconstructs
from separately stored premises. An explicit assumption must have a name
and a closed, well-typed statement (TRUSTED-005). Checking the identity
implication for that statement leaves the entry `TRUSTED`. A compile writes
the same bytes every time. Tests: `tests/unit/evidence_test.cpp`,
`tests/e2e/proof_evidence.sh` (the evidence of every verified fixture rechecks,
written twice and compared; tampered, truncated, foreign and oversized evidence
is rejected), the `evidence` fuzz target and its corpus,
`tests/architecture/recheck_boundary.sh` and the installed-package test.
Outstanding: a document nesting more than 256 forms is refused, since the
kernel bounds the depth of a term but not of a proof term and the rechecker
must stay within its stack. A recheck cannot show that the file holds every
obligation of its source (TCB-RECHECK-004). A function contract imported
from another unit still relies on the producing compiler and the interface
(TCB-XTU-010). Ordinary Laws can instead carry portable evidence. The
importing kernel checks it against the local goal after matching all
trusted premises to local trusted declarations. A missing or altered
premise, a circular justification and an invalid proof cannot supply the Law
(`e2e_law_exchange`).

Several rows of this table name the kernel layer only, and a capability of the
same name elsewhere in this file is a different layer:

```text
row here                               layer        where the capability itself is
Dependent application of type families kernel       source applications lower to ordinary
                                                    predicate instances at constant or
                                                    symbolic indices. See Refinement
                                                    status and DEP-001 to DEP-007.
Dedicated refinement kernel rules      kernel       refinement introduction and
                                                    elimination are ordinary propositions
                                                    the kernel checks, with no rule of
                                                    their own (RFC 0012: zero kernel
                                                    rules); see Refinement status
Kernel termination checker             kernel       the kernel admits no recursive
                                                    definition, so it has none to check;
                                                    verified functions' termination is
                                                    checked by descent obligations the
                                                    kernel decides (Termination status,
                                                    IMPLEMENTED)
Serialized proof certificate format    artifact     a certificate is written and read as
                                                    part of the proof term it belongs to,
                                                    in the proof evidence below
Kernel fuzzing                         test         tests/kernel/proof_fuzz_test.cpp
                                                    fuzzes every proof constructor from
                                                    a fixed seed inside the suite; the
                                                    libFuzzer targets kernel_proof,
                                                    kernel_arithmetic, kernel_terms and
                                                    kernel_certificate (tests/fuzz) put
                                                    the same model oracle to inputs no
                                                    one chose, replayed over their
                                                    corpora in every build
```

---

# Mathematical foundation status

| Area                            | Status        |
| ------------------------------- | ------------- |
| Curry–Howard foundation         | `SPECIFIED`   |
| Dependent type theory direction | `SPECIFIED`   |
| Inductive reasoning             | `SPECIFIED`   |
| Equality model                  | `SPECIFIED`   |
| Hoare-style contracts           | `PROTOTYPE`   |
| Weakest-precondition reasoning  | `IMPLEMENTED` |
| Refinement typing               | `SPECIFIED`   |
| SMT-assisted reasoning          | `SPECIFIED`   |
| Exact core calculus             | `SPECIFIED`   |
| Formal typing rules             | `SPECIFIED`   |
| Formal reduction rules          | `SPECIFIED`   |
| Formal substitution rules       | `SPECIFIED`   |
| Formal erasure theorem          | `IMPLEMENTED` |
| Mechanized soundness model      | `PARTIAL`     |

This table records the mathematical theory as written down in `FOUNDATIONS.md`,
`SPEC.md` and `KERNEL.md`, not the implementation: `Refinement typing` and
`Inductive reasoning` here are the formal accounts, and the implemented
capabilities of the same names are under Refinement status and Case analysis
and induction status. The four exact-calculus rows are `SPECIFIED` for the core
the kernel implements, `cppl-core-0.17.0`: `KERNEL.md` states its types, terms,
typing, substitution and shifting, normalization, rules, arithmetic translation
and certificate checking exactly, `@Z` among the types. The `@Seq`, `@Set` and
`@Map` domains are no types of that core: their values are opaque, and the
obligation generator states their finiteness, membership and equality as
propositions over observations (RFC 0036). The mechanized soundness model
is `PARTIAL`: the checking judgment, normalization, the arithmetic translation
and certificate checking are mechanized, at the machine integer types and at
`@Z`, and the checker is proven sound with no premise about normalization or
arithmetic (`KERNEL.md` 17); `@N`'s membership and obligations and the
conversions into and out of `@Z` are proven to mean what they state; the C++ kernel
is not proven to implement the model.

The [formal erasure theorem](#proof-erasure-status) is mechanized in
Rocq. `ErasureSemantics.runtime_erasure` establishes ERASE-005 for every
ordered program with resolved contextual syntax under any fixed ordinary
C++ observation relation. This theorem has no replay or scalar-fragment
premise. The broader models around the kernel and the single-unit scalar
refinement checker in `Compilation*.v` remain `PROTOTYPE` (`KERNEL.md` 17,
`TRUST.md` 41, `tools/formal/REFINEMENT.md`). Correctness of the frontend,
Clang and generated machine code remains outside the proof.

| Replay component | Implementation | Regression evidence |
| --- | --- | --- |
| M5 executable reference checker and differential runner | `IMPLEMENTED` | `formal_coq_samples`, `formal_coq_stress_0` through `formal_coq_stress_7` |
| M5 observation and accounting protocol | `IMPLEMENTED` | `formal_capture_ledgers`, `formal_coq_capture_smoke`, `formal_coq_closure_protocol` |
| M6 typed evidence and indexed collection snapshots | `IMPLEMENTED` | `formal_coq_evidence`, `formal_coq_refinement` |
| M6 anchored multi-unit replay and tamper rejection | `IMPLEMENTED` | `formal_coq_build_replay`, `formal_replay_build_snapshot` |

The observation reader requires one nonempty quoted identity for each
skipped obligation. A skipped obligation has no checker verdict. Both
protocols validate quoting, byte escapes and the number of names. The
build manifest binds the shared name reader. Changing just that reader
invalidates the bundle before replay.

These are component results. The milestone exit checks below also require
whole-suite observation and mutation results on the integrated revision.

**Reference checker (M5):** `PARTIAL`, with the executable and test
integration implemented. `tools/formal/build-replay.sh` audits the existing
model and the replay theorems in `ReplayAudit.v`, then extracts the checker
into OCaml and links Zarith. `ReplayExecution.v` composes the existing M7
normalizer, type admission, checker frames, arithmetic builder and certificate
runner; its successful results refine the existing logical checker at the
stated fuel. This is a modeled execution, not a proof of C++ source execution.
The native kernel and proof calculus are unchanged by replay.
The differential suite uses the existing generator and kernel fuzz corpora,
canonical evidence fixtures, all proof rule and certificate constructors,
lemma rows, boundary cases and replay mutations. Eight default stress shards
add at least 236,000 inputs to the 13,500 baseline generator inputs; these
are configured cases, not a record of successful execution.

The opt-in observation build (`CPPL_BUILD_COQ_REPLAY`) additionally records
final judgments in `automation::verify`, including rejected candidates,
explicit assumptions and the count of obligations without a candidate.
`tools/formal/replay-suite.sh` runs the ordinary suite with observation enabled
and compares the recorded judgments with the reference checker. Direct written
proof checks (including refused proofs), automatic induction and composed
contract checks are recorded at their original context and verdict. The
architecture gate inventories direct compiler checking sites. Speculative
search is not a published obligation judgment; canonical artifact rechecking
has its own differential tests. Private typed observation can retain a
nonrepresentable canonical claim without publishing it as M6 evidence.
The coverage review still requires a successful observed suite. An obligation
with no candidate is accounted for,
not claimed to be a rejected proof or an independently proven proposition.

**Re-checkable evidence (M6):** `PARTIAL`, with single-unit and explicit
build-plan replay implemented. The evidence recorder checks result count,
identity, goal and trust classification against the generated obligations.
Every requested evidence publication compares a separate generated claim
inventory to the round-tripped canonical document. Manifest v5 binds the
inventory, contextual source syntax and erasure record of each unit.
Unrepresentable evidence still fails publication.
Private M5 transport does not change the public parser's stack and size limits.
`tools/formal/replay-build.sh` captures the units named by a trusted ordered
plan, emits evidence and existing verification interfaces alongside their
objects, optionally links, and checks every listed proof with the extracted
checker. Its manifest binds the plan, argument files, evidence, interfaces,
objects, optional linked output, protocol and four executable identities. Verify
mode requires the manifest SHA-256 retained independently from the bundle,
checks source and dependency digests through the interfaces, and replays all
listed claims with exact verdict counts. A missing or substituted artifact
must fail, even if its replacement contains valid proofs or no proofs at all.
The manifest is not a signature and does not discover units missing from the
trusted plan or obligations never generated from the source.

**Erasure in M6 (ERASE-005, ERASE-010, ERASE-017).** Capture and verify
require `--erasure-program` to return exactly `ERASURE-CERTIFIED` with
successful exit for every planned unit, including a unit with no claims.
`ErasureSource.check_program` compares the source recorded before
projection with the selected runtime file and its plan. The extracted
checker reconstructs replacements for refinement aliases, validation
helpers and calls, dependent signatures and runtime-path proof splits.
`ErasureCorrespondence.v` covers the complete byte streams, including
variable-length replacements and directives. `ErasurePreservation.v`
proves proof-byte noninterference at fixed layout and plan, and presence
of each recorded validator and call in the output. `ErasureReplay.v`
connects the observed projection, report and ABI checks to observation and
scalar certification. `ErasureGrammar.v` checks the outer form of masked
constructs against the preprocessed text. `ErasedExecution.v` compares a
second Clang parse of the erased program with the certified scalar unit.
The proof covers every argument list in the scalar model, including
refusal, and carries certified postconditions to the erased evaluator.
`formal_coq_erasure`, `formal_coq_refinement` and `formal_coq_build_replay`
exercise these boundaries. See [Proof erasure status](#proof-erasure-status)
and [TRUST.md](TRUST.md) for what remains open.

**M5/M6 closure gates:** see [the reference checker tests](CI.md#reference-checker-tests).
Record the exact revision and toolchain, a successful complete build, closed
model and replay audits, successful extraction, all focused and stress tests,
the observed ordinary suite with complete accounting and no disagreements,
and replay mutations with no survivors or execution errors. The multi-unit
capture and independently anchored verification tests must pass, including
trust classification and omission, substitution, stale-input and failed-build
cases. Review coverage of paths outside the observation hook and resolve any
unexplained native/reference differences within the admitted input domain,
including resource refusals. The new execution adapter uses shared M7 resource
operations, but successful refinement is not a proof of equivalent native
refusals, resource cost or all intermediate allocations. Resolve any remaining
observed differences rather than treating an exhaustion as a successful proof.
Do not waive a disagreement by
counting it as a pass. Repeat the gates on the integrated revision when the
next mathematical correspondence changes land.

No successful run of these gates is asserted by this implementation record.
M5 and M6 remain `PARTIAL` until their respective exit evidence is recorded.
The native compile continues to rely on the C++ kernel; a replay claim has the
separate trust boundary stated in `TRUST.md` (TCB-META-002, TCB-META-003,
TCB-RECHECK-004). Exact native-to-model correspondence, source-to-core
completeness, erasure, resource safety and authentication of untrusted
producers are not established by differential tests or a manifest.

---

# C++ integration status

| Capability                               | Status        |
| ---------------------------------------- | ------------- |
| Clang-based C++ semantic integration     | `IMPLEMENTED` |
| Clang AST bridge                         | `IMPLEMENTED` |
| Source mapping                           | `IMPLEMENTED` |
| C++ name lookup reuse                    | `IMPLEMENTED` |
| C++ overload-resolution reuse            | `IMPLEMENTED` |
| C++ template interoperability            | `IMPLEMENTED` |
| C++ `constexpr` interoperability         | `IMPLEMENTED` |
| C++ exceptions model                     | `IMPLEMENTED` |
| C++ RTTI model                           | `SPECIFIED`   |
| C++ ABI preservation                     | `IMPLEMENTED` |
| libc++ interoperability                  | `IMPLEMENTED` |
| Existing native library interoperability | `IMPLEMENTED` |
| C interoperability                       | `IMPLEMENTED` |
| Objective-C++ interoperability           | `PROTOTYPE`   |
| JNI interoperability                     | `SPECIFIED`   |
| N-API interoperability                   | `SPECIFIED`   |
| WASM target compatibility                | `SPECIFIED`   |

The bridge records Clang's declaration identities, chosen overloads,
specializations, conversions, layouts, locations and control flow for
the verified subset. The selected driver's release must agree with the
loaded libclang before verification can consult the proof cache. The
driver's effective target and language mode still apply independently.
`negative_analysis_target` checks a release mismatch after successful
reuse, a missing release, a different effective target and configuration
files. `conformance_target_standard_isolation`, `e2e_character_types`,
`e2e_verified_templates` and `unit_abi_snapshot_test` cover target,
instantiation and layout differences (CXXTYPE-001, ARITH-014,
ARCH-CLANG-001 to ARCH-CLANG-004). The translation remains trusted.

For supported declarations, refinement indices, proof arguments and
contracts leave the native signature and object layout unchanged.
The driver compares exported verified definitions with a second
Clang parse of the erased bytes before publishing their contracts.
`unit_abi_snapshot_test` distinguishes layouts behind direct pointers
and references even with the same size, alignment and symbol. C clients
link to C-linkage definitions using ordinary declarations and erased
headers in `e2e_abi_equivalence` and `e2e_erased_headers`. An external
declaration alone supplies no verified contract (ABI-001 to ABI-005,
TCB-ABI-001). The tested targets and execution coverage are recorded
under [Proof erasure](#proof-erasure-status).

Native interoperability covers the ordinary Clang ABI with matching
target and standard library settings. `e2e_native_interop` links a C17
caller, a C++L unit and a separately built native archive containing C
and C++ objects. A vector returned by the library crosses the C++ ABI.
The verified length query uses the public library model. The program and
its projection compiled separately by Clang run in C++17, C++20 and C++23
with the default library and with `-stdlib=libc++`. The two sides of each
link use the same library. Cross-library ABI compatibility is untested.

Source mapping follows Clang's presumed file and line. The lexer decodes
the preprocessor's byte escapes once and the analysis projection restores
the same path in a single directive. Written columns are recovered where
the source still spells the tokens. Macro expansions and the runtime
program use preprocessed columns. Physical offsets identify declarations
even when their displayed positions coincide. `unit_lexer_test`,
`unit_projection_test`, `e2e_erasure_source_mapping` and
`e2e_erasure_positions` check include flags, repeated locations, UTF-8,
escaped names, diagnostics, debug information and executable observations
(ERASE-017, ERASE-018).

For the supported declarations Clang resolves names, dependent calls,
overloads and specializations. A concept named `verified` or `pure`
can constrain a placeholder, including in an imported declaration. An
arrow inside a compound requirement stays in the constraint. A constraint
supplies no proof evidence, and a function with an explicit C++L contract
still owes it. `conformance_ordinary_cpp` checks argument-dependent lookup,
specialization, constrained overloads, constant evaluation and a failed
constraint alongside a failed contract. `e2e_verified_templates` checks
each instantiated contract, including an instantiation where it fails.
`constexpr` follows Clang in the selected mode. A call in a specification
still needs its formal interpretation.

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

---

# C++ standard compatibility

Current design target:

```text
initial implementation:
C++17+

preferred primary modes:
C++20+
C++23+
```

The proof language should remain as independent as practical from the selected underlying C++ version.

Conceptually:

```bash
cppl -std=c++17
cppl -std=c++20
cppl -std=c++23
```

Current status:

| C++ mode                        | Status        |
| ------------------------------- | ------------- |
| C++98/03                        | `NOT STARTED` |
| C++11                           | `NOT STARTED` |
| C++14                           | `NOT STARTED` |
| C++17                           | `IMPLEMENTED` |
| C++20                           | `IMPLEMENTED` |
| C++23                           | `IMPLEMENTED` |
| Newer Clang-supported standards | `SPECIFIED`   |

These rows cover source mode selection and ordinary C++ interoperability
on the tested Linux x86-64 Clang profile (CXX-001 to CXX-004). Each mode
checks `__cplusplus`, evaluates a constant expression and calls across
separately built C++ and C++L objects in both directions. The call passes
an aligned aggregate and a callback through a `noexcept` function pointer.
C++20 adds concepts and `consteval`, C++23 exercises both arms of
`if consteval`. The two newer modes also import a native module declaring
C++L words and concepts. Clang resolves them without an erasure step
(`conformance_ordinary_cpp`, `conformance_words_as_cpp`,
`conformance_target_standard_isolation`, `e2e_abi_equivalence`).
The tests cover ordinary module imports only. Transport of verification
metadata across named modules remains open (MODULE-002). Other targets,
standard libraries and ABI guarantees have separate status.

---

# Verification IR status

| Capability                     | Status        |
| ------------------------------ | ------------- |
| Verification IR architecture   | `IMPLEMENTED` |
| VIR type representation        | `IMPLEMENTED` |
| VIR expression representation  | `IMPLEMENTED` |
| VIR provenance                 | `IMPLEMENTED` |
| VIR proposition representation | `IMPLEMENTED` |
| VIR control-flow model         | `IMPLEMENTED` |
| VIR state model                | `IMPLEMENTED` |
| VIR contract model             | `IMPLEMENTED` |
| VIR proof obligations          | `IMPLEMENTED` |
| VIR unsafe/trust annotations   | `IMPLEMENTED` |
| VIR serialization              | `IMPLEMENTED` |
| VIR deterministic hashing      | `IMPLEMENTED` |

The compiler uses in-memory VIR for the verified C++ subset.
Before collecting observations or definitions, the generator checks the
structure of the entire module, including unused bodies, redeclarations
and nested proof steps. It reports the source position of an invalid node
and leaves the module without obligations. Tests cover invalid widths,
missing operands, a malformed continuation after a valid declaration,
duplicate identities, a call effect with no corresponding argument and a
contract capability with conflicting provenance (`unit_vir_test`,
`unit_contracts_test`, TCB-VIR-004, VERIFIED-001, VERIFIED-003).

Propositions (`Universal`, `Implication`, `Connective`, `FormalEquality`),
control flow (`Conditional`, `Loop`, `Iterate`, `CaseSplit`,
`PathContradiction`) and the storage state model (`PlaceVersion`, `PlaceRef`,
`UnknownVersion`, `InitializedRead`, `ReturnState`, call effects) are VIR nodes
(`vir/include/cppl/vir/expr.hpp`) that obligation generation consumes.
The scoped checks still establish binder visibility, version validity,
path coverage and the preconditions of each call. Cross-unit tests compare
contracts by meaning. The cache and independent replay tests exercise
changes to these obligations (`unit_cross_unit_contracts_test`,
`unit_quantified_propositions_test`, `unit_proof_cache_test`,
`e2e_proof_evidence`). Additional C++ constructs and formal correspondence
have their own open entries.

The [VIR archive](../vir/include/cppl/vir/archive.hpp) serializes and
deserializes the complete `vir::Module`. Its deterministic SHA-256 covers
the version and every field, including types, control flow, storage,
assumption provenance, declarations and written proofs. The reader bounds
allocations and nesting and checks canonical encoding, integrity and
structure. Tests exercise all expression and proof step alternatives,
digest changes and malformed inputs with recomputed hashes
(`unit_vir_archive_test`, `fuzz_vir_archive_replay`, `e2e_vir_interchange`).
Archive inspection makes no verification claim.

The [`cppl-vir` tool](../tools/cppl-vir/README.md) also accepts a scalar
JSON profile for verification. It checks submitted models, imports closed
Law proofs and rechecks provider function contracts. Examples cover C++L,
C17, C++20 and a TypeScript producer of integer obligations
(`e2e_vir_interchange`, `fuzz_vir_wire_replay`). Source correspondence
remains `UNVERIFIED`. The profile excludes storage, resource effects and
general control flow from external verification requests.

Obligation identities still come from the core representation.
The proof-search cache keys a search
by the kernel's goal and definitions, which every compile generates again, and
the search never sees VIR (`ARCHITECTURE.md` 71.1). VIR marks a trusted law as trusted and an unsafe block as an
`UnsafeRegion` node on the path that passes through it; both are read by
obligation generation and the trust closure, never by the kernel.

---

# Contracts status

| Capability                                        | Status        |
| ------------------------------------------------- | ------------- |
| Preconditions (supported fragment)                | `IMPLEMENTED` |
| Postconditions (supported fragment)               | `IMPLEMENTED` |
| Function invariants                               | `IMPLEMENTED` |
| Loop invariants                                   | `IMPLEMENTED` |
| Loop termination (`decreases`)                    | `IMPLEMENTED` |
| Function termination and recursion (`decreases`)  | `IMPLEMENTED` |
| Verification-condition generation (returns/paths) | `IMPLEMENTED` |
| Verification-condition generation (loops)         | `IMPLEMENTED` |
| Local versioning (declarations/assignments)       | `IMPLEMENTED` |
| Weakest-precondition engine                       | `IMPLEMENTED` |
| Contract composition                              | `IMPLEMENTED` |
| Member-function contracts (non-virtual)           | `IMPLEMENTED` |
| Virtual-function contracts and overrides          | `IMPLEMENTED` |
| Constructor contracts and construction            | `IMPLEMENTED` |
| Destructor contracts and scope-exit destruction   | `IMPLEMENTED` |
| Base classes: multiple, virtual, downcasts        | `IMPLEMENTED` |
| Contract reuse across translation units           | `IMPLEMENTED` |

The table covers the verified C++ subset. CLASS-015 and CLASS-016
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
specifications and reordered fields in C++17, C++20 and C++23.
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
all of it (interface format version 4; an interface of version 1, 2 or 3 is
refused). `--cppl-import-interface=<file>`, repeatable, makes a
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

---

# Grammar coverage

| Check | Status | Regression |
| --- | --- | --- |
| EBNF inventory and stage mappings | `IMPLEMENTED` | `architecture_grammar_coverage` |
| Rule citations in the suites linked to each production | `IMPLEMENTED` | `architecture_grammar_coverage` |
| Registered regression citations for core rules | `IMPLEMENTED` | `architecture_grammar_coverage` |

The [production matrix](agent/GRAMMAR_COVERAGE.tsv) accounts for all 48
EBNF productions in the current grammar, including eight for the memory
profile. `make spec-rules-check` checks the mapping. Each rule in a row
must be cited by a regression linked from that row. The `grammar` CTest
label selects the positive, negative and compiled unit suites and the
inventory test. The 48 productions link to 93 distinct registered suites.
The architecture test also checks that registered regressions cite every
rule in `SPEC.md` sections 5 through 24. The 1.2.0 draft has 276 such
rules. Run `awk -f tests/architecture/core_regressions.awk docs/SPEC.md tests/CMakeLists.txt`
to check those citations separately. The two inventories catch missing
links. Neither proves semantic completeness.

# Refinement status

| Capability                              | Status        |
| --------------------------------------- | ------------- |
| Predicate refinements                   | `IMPLEMENTED` |
| Static refinement construction          | `IMPLEMENTED` |
| Runtime checked refinement construction | `IMPLEMENTED` |
| Refinement elimination                  | `IMPLEMENTED` |
| Refinement subtyping                    | `IMPLEMENTED` |
| Indexed refinements                     | `IMPLEMENTED` |
| Arithmetic refinement solving           | `IMPLEMENTED` |
| Bitvector refinements                   | `IMPLEMENTED` |
| User-defined refinement predicates      | `IMPLEMENTED` |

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
and calls (below), virtual functions that may write their object, destructors
other than verified ones run at a local's scope exit, alias-return lifetimes,
`old` over storage a pointer designates, and dependent object flows remain
unimplemented.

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
bases' members as its own (see base classes below). A union is refused as before.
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
default initialization leaves each scalar indeterminate (see the locals above).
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
move or a verified constructor initializing a local (see constructors below); a
class with a base whose members it does not hold as its own (see base
classes below), a union, an unmodeled member or a user-provided
destructor, except a local whose destructor is verified (see destructors
below), assigning a struct while an element of it is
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
it arrived with (`fixtures/untracked_members.cpp`).

A contract may name types a template supplies, including dependent names
spelled through one, because each clause is projected under the header its
declaration stands under. A contract on a template itself is parameterized by
the template's own parameters and means what it means after substitution, so it
is checked per specialization (`SPEC.md` 42 TEMPLATE-001).

Clang performs the substitution and selects the specialization; what is checked
is each specialization it produced. A specialization is reached from the uses
that instantiated it, because an implicit instantiation is not a declaration of
the translation unit. Each carries its own instantiated contract: the clause
probes are declared under the same header, and the body names them at its own
template arguments, so C++ instantiates a function's contract alongside the
function at exactly the arguments Clang substituted. A non-type parameter inside
a clause is the value the specialization was instantiated at, read back from
Clang rather than substituted here.

Proof identity separates the specializations structurally rather than by a rule
of its own: obligations are keyed by Clang's USR, which already distinguishes
`f<4>` from `f<5>`, so evidence for one specialization cannot discharge another
(TEMPLATE-003). A contract that is true at one argument and false at another
fails only where it is false. A template nothing instantiates has no
specialization to check, so it is refused rather than reported as verified: an
uninstantiated contract states nothing this unit discharged.

A C++ constraint remains a C++ constraint. It controls which specialization
Clang selects and never becomes a formal premise (TEMPLATE-002).

An explicit specialization is one concrete function, not an instantiation of
the primary. It states its own contract at its own declaration, so it is
checked directly: its arguments are already fixed, its contract probes are
ordinary functions rather than templates, and nothing has to be instantiated to
reach them. The primary's proof never covers it, so a specialization that
replaces the body with one its contract does not describe is refused by name,
with the goal stated at its own arguments (TEMPLATE-003).

An explicit instantiation, `template unsigned f<4u>(unsigned);`, instantiates
the body in this unit, so the specialization it names is checked here. libclang
exposes no cursor for the instantiation itself, so the specialization is reached
the way every other one is -- from a reference to it -- which the projector
emits into the analysis text alone. The runtime text keeps the instantiation the
author wrote, and the reference reaches no object file. Each instantiation is
its own specialization: a contract true at one argument and false at another is
refused whichever order they are written in. `extern template` is an
instantiation declaration rather than a definition, so it instantiates nothing
here and is still reported as uninstantiated (TEMPLATE-001).

A variadic template is checked the same way, at each pack it is instantiated
at (`SPEC.md` G.9). The body names its probes with each pack expanded,
`&ensures_1<Values...>`, so C++ instantiates the contract at exactly the pack
the function was. libclang reports that an argument is a pack and nothing of
its elements, so a specialization is paired with its probes by the argument
list Clang prints for it; a list that cannot be read pairs nothing, and the
contract is refused as not resolved rather than read for another
specialization. What is verified is what Clang expanded. A fold is the nested
operations with C++ grouping, `(... - v)` being `(v0 - v1) - v2`, and an empty
pack leaves the initial value, `true` for `&&`, `false` for `||` and `void()`
for a comma (G.10 TEMPLATE-004); each expanded operation owes its own
obligations, so a signed fold owes each addition and a fold of shifts each
count. A comma fold is a sequence of statements, or, where its value is used,
yields its last operand. An expansion in call arguments or a braced list is one
argument or element per element of the pack, each owing what the callee or the
element owes, and in a contract one argument per element of a `pure` call.
`sizeof...` is the pack's length. A fold that is the whole condition of an `if`,
which Clang instantiates without the fold's parentheses, is read as that
condition. An element of an expanded parameter pack is named as C++26 indexes a
pack, `values...[1]`, in diagnostics and counterexamples
(`e2e_fold_expressions`, `negative_fold_expressions`; RFC 0022 rows
CONSTRUCT-079 and CONSTRUCT-081). This is part of
`cppl-verification-12`. C++26 pack indexing, `values...[0]`, is refused.
A verified member template or member of a class template is checked for
each instantiated specialization. Abbreviated parameters can be constrained,
including by an earlier parameter. A declaration and definition can stand
apart (`template_members.cpp`, `abbreviated_templates.cpp`,
`abbreviated_definitions.cpp` and their refused twins).

Contract checking per instantiated function template is `IMPLEMENTED`
(TEMPLATE-001 to TEMPLATE-004). `e2e_verified_templates`, the positive and
negative `fold_expressions` and `cross_tu` suites and the generic lambda
cases in `lambda_initializers.cpp` check independent instantiations. In
particular, a safe unsigned specialization cannot justify a signed
addition in another specialization. An explicit specialization declared
with its own contract crosses translation units through a verification interface
like any function (TUBOUND-004); `f<4>`'s record never serves `f<5>`, even when
the two state the same contract. A specialization of a template a unit only
declares is not instantiated there, so its contract cannot be stated to compare
with a record, and it is refused rather than guessed.

Lambda support in verified bodies is `PARTIAL` (`SPEC.md` B.23 EXPR-029, F.13,
COVERAGE-071, COVERAGE-072, CONSTRUCT-078; `TRUST.md` "Lambdas, as
implemented"). A call of a lambda is a member call whose callee, the lambda's
body, carries no contract, so the body is verified where each call stands, as
Clang resolved the call: for a generic lambda, the specialization that call
runs, variadic ones included. Its arguments are evaluated where the caller
stands, a default argument as if written there; a parameter by value holds its
argument and one by reference binds the place its argument names; a refined
parameter is owed where the call binds it and a refined result where the body
returns it; and every operation and call of the body owes there what it owes
anywhere. A copy the lambda captures, explicitly, by `[=]` or by an
init-capture, holds the value where the closure is created, and no later write
or alias reaches it; a capture by reference is the caller's own storage, so the
body's writes are the caller's and owe what any write owes, the refinement of a
refined local among them; `this`, captured, is the caller's implicit object.
What a called body writes is carried by any loop around the call, including a
call in the loop's condition or increment, and a call in an expression writes,
for the expression's sequencing, every local its body names by reference. A
lambda is followed where the body creates it as a local, `const` or not, and
calls or locally copies it, or calls it where it is written. Modeled class values can
be copied into the closure, passed and returned. `[*this]` copies the
receiver, `[&r = x]` binds the original storage and a captured pack gives
one capture per element. A loop owes its invariants and measure anew at
each call. A return inside a loop or switch exits the lambda. A closure
cannot escape, be named in unsafe code or be called recursively.
Immediate init-captures are `IMPLEMENTED` for the same value and reference
initializers supported on a local closure. The expression walk includes
their reads where the closure is created. Mutable lambdas without captured
copies are `IMPLEMENTED`, including generic call operators and repeated
calls through a reference capture. The two `lambda_initializers.cpp`
fixtures check aliases, a refined destination, a loop and an unordered
sibling write in C++17, C++20 and C++23.

Private state of mutable local and immediately invoked lambdas is
`IMPLEMENTED` for modeled captures. Successive calls share their copies,
including calls of different generic specializations. Distinct closures
have distinct state. A loop carries the places a call can change.
`lambda_state.cpp` and its negative twin check these cases, orders of
evaluation, overflow and the distinction between the source and its copy.

Direct local closure copying is `IMPLEMENTED` for references, scalars and
objects copied memberwise with tracked scalar leaves (EXPR-029,
CONSTRUCT-078). Each copy starts with the current values of the source
and retains its reference bindings. Both `lambda_copies.cpp` fixtures
cover generic operators, mutable counters, nested records, `[*this]`,
refined writes and chains of local copies. Copies into static storage
and copies requiring user-defined copy operations remain unsupported.

C++23 static lambda calls in operator notation are `IMPLEMENTED` for
local and immediately invoked lambdas (CLASS-012, CLASS-015). The two
`lambda_static.cpp` fixtures exercise zero arguments, generic operators,
reference writes and a signed overflow.

Short-circuit calls and conditional arms are `IMPLEMENTED` for direct
lambda calls when `&&`, `||` or `?:` supplies the whole scalar initializer,
assignment value or returned value (EXPR-015, EXPR-029). The condition
runs once. Only the selected operand incurs its calls and their obligations.
`lambda_choices.cpp` and its negative twin check the two paths, a
remainder whose divisor needs a guard, private state and a writing condition.

Other refusals include a capture with unmodeled effects, a body with
`goto`, `throw`, `try`, inline assembly, ghost or unsafe code, a C variadic
call operator, a conditional call nested beside other operands, a selection
with further effects in an arm or its arguments, or a call whose body calls a function
or reaches storage through a pointer or `this` beside anything else of its
expression that may reach storage; a call while a local whose destructor the
body runs is alive, or of a body that declares one; a lambda in a clause or in
a `pure` function's definition, a closure a parameter holds,
a copy of a variable not yet assigned, and the
standard library's algorithms and `std::function`. `e2e_lambdas` proves the
accepted forms at C++17, C++20 and C++23 and runs the program and its erased
text, and `negative_lambdas` refuses each false claim at its line and each
unmodeled form by name. `e2e_lambda_statements`, `e2e_lambda_objects`
and `e2e_lambda_captures` check control flow, object values and captures.
A lambda spelled to resemble the text a capability probe is projected to grants
no capability either, because a capability comes from the recognized
`readable`/`writable` form and never from what the projection happens to emit.

A subscript `o[i]`, a call `o(x)` and a conversion of `o` to an integer, `bool`
or an enumeration -- implicit, written as a cast, or the condition of an `if` --
that Clang resolves to a verified member function of the program's own class is
verified as that member function called on `o` (CONSTRUCT-056, CONSTRUCT-061,
CONSTRUCT-063; `TRUST.md` TCB-OPERATOR-001). The operator call's first argument
is the implicit object and the rest are the function's own arguments, and from
there the call takes the path a named member call takes: the callee's contract
composed at the call, its default arguments, the object's members as the
arguments of its implicit object, and what it may write of the object left at
the post-state its contract states. A conversion function is a verified member
function whose `result` is a value of the type it converts to, whichever of
`explicit` and `verified` is written first (WORD-015). Refused by name: any
other overloaded operator; an operator of a library type the model lacks
(STDMODEL-001); a lambda's call operator other than where a verified body
creates the lambda and calls it, below (CONSTRUCT-078), and `std::function`
(STDOBL-027); a subscript or call operator returning a reference
(CONTRACTCOMP-012); a conversion to any other type, a virtual conversion
function and a deduced one; a call through an operator that writes its object
inside a larger expression; and an object that is a temporary, other than one a
verified constructor makes. `e2e_operator_calls` proves the accepted forms at C++17,
C++20 and C++23 and runs the program and its erased text against each other,
and `negative_operator_calls` refuses each false claim and each unmodeled form.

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
it is written --; every `dynamic_cast` that tests a dynamic type, of a pointer,
of an object whose dynamic type is not known or is known and not the class cast
to, which throws. General `std::type_info` values are unsupported.
`fixtures/base_conversion.cpp`, `fixtures/multiple_inheritance.cpp` and
`fixtures/downcasts.cpp` (`e2e_base_conversion`, `e2e_multiple_inheritance`,
`e2e_downcasts`, in every supported standard) and `negative_base_conversion`,
`negative_multiple_inheritance` and `negative_downcasts` pin each accepted form
and each refusal.

Member function templates, members of class
templates, volatile member functions, member functions of a union or of a class
with a base whose members it does not hold as its own, calls through pointers to
member and `this` as a value are refused by name (CLASS-015), and so are
members whose storage may overlap another place or change unseen: reference
members, members of anonymous unions and structs, and volatile members. A
bit-field of the implicit object is a place of its own of its width; one not
modeled (see [Memory model status](#memory-model-status)) is refused where it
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
A conditional local the returned value reads beneath another operation, as
`return !both;` reads `both = p && q`, splits the same way, and the composition
of the path proofs takes that `select` apart where the value has it, the motive
abstracting it there and nowhere else (`assemble` in
`compiler/automation/src/composition.cpp`; automation proposes, and the kernel's
conditional elimination is what accepts it).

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
exit from a postcondition stated as an equivalence, `result <-> (x < n)`. No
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

Pointer dereference resolves to a place and reads and writes through the common
machinery. `*p`, `*p = e`, `p->m` and `p[i]` all form a `Deref` place rooted in
the pointer and the version whose value they dereference, so `*p` before and
after a write to `p` are different places. Forming one requires a capability,
which the contract states as `readable(p)` or `writable(p, n)` and nothing else
supplies: `p != nullptr` establishes neither, and a failed capability is a
diagnostic rather than a silent assumption (`SPEC.md` 12.10 VERIFIED-037,
VERIFIED-043). Under a capability with a count `n`, `*p` and `p->m` owe `0 < n` as
`p[i]` owes `i < n`. A pointer computed by arithmetic or returned by a call names no
place this implementation can identify and stays refused. Reading requires
`readable` and writing requires `writable`; neither entails the other. Each
access owes its own: a place a read formed is written again only under
`writable`, one a write formed is read again only under `readable`, and after an
unsafe block no place formed before it is reached again at all. Where the two state
different counts, the later access owes the bound of its own.

A verified call owes the capabilities its callee's contract states, as it owes
the callee's precondition (`SPEC.md` VERIFIED-013, VERIFIED-043, `TRUST.md`
TCB-CAP-009). The caller must pass one of its own pointer parameters and hold a
capability of the same kind on it; a pointer it holds nothing for, a capability
held for another pointer, and `readable` where `writable` is required are each
refused by name. Where either side states an element count, the callee's count
instantiated at the call's arguments must be proved no larger than the caller's,
an ordinary obligation the kernel decides; an unstated count is one object, so a
caller holding `writable(q, m)` passes `writable(q)` on only where `1 <= m` is
proved. Before this check a caller with no capability at all was reported
proven; `negative_memory_capabilities` pins the refusals and matched pairs.

`readable` and `writable` are built-in specification propositions, not calls to
user functions, and they never become runtime calls. They are recognized
contextually, so ordinary C++ that already spells a function or variable
`readable` keeps its own meaning. Because a contract states one `expects`
clause, several capabilities are written joined by `&&`, and a capability may
be conjoined with ordinary predicates there too: the clause is read apart, the
capabilities on their channel and the predicates as preconditions, and a
caller owes both (`SPEC.md` STDMODEL-016). A capability combined any other way
is refused.

A capability never reaches the proof kernel. It is a property of the execution
state rather than a computable function of any value, so encoding it as a term
would need an uninterpreted constant and adding a proposition former for it
would put memory semantics inside the trusted kernel (RFC 0014 §10). Instead the
obligation layer carries capabilities as context hypotheses, structurally
separated: `vir::Capability` is deliberately not a node of `Expr`, so there is
no path from a capability to the kernel's proposition language. Capability
tracking is a correspondence-layer responsibility and carries a stated TCB delta
(`TRUST.md` 15); it adds no kernel rule, axiom or logical assumption.

Bounds are the opposite case and are *proved*. A symbolic subscript forms a
symbolic element place and owes `index < extent`. Both sides are terms, so the
kernel checks it with the existing arithmetic rules. Two symbolic elements are
disjoint only when their indices are proved unequal: a write at `a[j]`
invalidates what was read at `a[i]` unless `i != j` is established, and a false
rejection is preferred to a stale fact. Refined elements owe their predicate at
every write, symbolic or not.

An element selected at a term is followed further than a scalar. `items[i].count`,
`table[i][j]` and `shelves[i].items[j].count` are read and written; `items[i]` is copied,
assigned, handed to a call and has member functions called on it; and the same holds of
`p[i]` under a capability with a count, and of an array inside the object a pointer
designates, as in `row->values[i]`. Each subscript owes its own bound. An index may itself
be an element selected at a term. A part of a refined pointee can be
written if the body has the capability and proves the predicate of the
resulting whole. A pointer alone gives no entry fact about its target.
The same update check applies through a reference to an array of refined
elements and a range variable. A term selecting a `std::array` element
through a pointer, a subscript on a pointer to arrays and an element of
static storage remain restricted (`e2e_selected_elements`,
`negative_selected_elements`, `refined_references.cpp` and its twin).

Identity is the separate question, with the opposite conservative answer, and it
is decided on the index term (`SPEC.md` STORAGE-010, `TRUST.md` TCB-ALIAS-006).
A place's path records that a step was symbolic, not which element it chose, so
two subscripts are one place only where the index terms are seen to be one term
read at one set of versions. `a[i]` and `a[j]` are therefore two places and
carry no fact between them, and an index reassigned between two accesses names
another element at the second. The comparison is structural and errs toward
difference: an index shape it does not decide gets its own place, which costs
precision and never soundness. One term, including a compound one such as
`a[i + 1]`, still names one place, so an element written is read back. Being two
places withholds a fact and does not make the storage disjoint, so a write at
either still invalidates the other, including an element selected at a constant.

Each subscript also owes the capability its own access needs, which is how a
region held only as `writable(p, n)` refuses a read of an element it just
wrote: `writable` does not entail `readable`, and writing an element first does
not earn it.

A symbolic element read now supplies the element type's refinement (`SPEC.md`
REFINE-060 to REFINE-062, `TRUST.md` TCB-REFINE-009). The value is unknown, but
it is unknown *within* the declared type: the array entered the modeled state
through an initializer that established validity for every element, and every
later write was modeled here and charged the same predicate, so the element's
current version holds a value of its type even though which element is
undecided. The predicate belongs to that version rather than to the storage, and
it is derived and not charged again — demanding it at the read would make the
body pay for one crossing twice. `a[i]` of a `Positive[3]` therefore proves
`result > 0`, and a refinement of a refinement supplies both predicates and no
third one.

The rule needs closed accounting for the writes that may reach the location, so
this implementation applies it only where it has that: a local array, entered
through an aggregate initializer, whose address it never let escape. Indirection
is not what disqualifies a location — the spec allows the rule to reach storage
behind an alias once the accounting is closed — but this implementation does not
close it there, so a pointee gets nothing, and a pointer to a refined type is
never itself the evidence. The escape test is deliberately stricter than the one
aliasing uses: the array-to-pointer decay a subscript performs on its own base is
not an escape, while a decay into a call argument or into pointer arithmetic is.
Only the pointee limit is observable today; storage a reference parameter
designates and a local whose address escapes describe bodies this implementation
already refuses for containing an unmodeled `&` or decay, so those conditions are
the contract for when those forms are modeled rather than gates that fire now.

A parameter passed by value owns a distinct parameter object, so its ordinary
contained subobjects are places of the callee and writing one is an ordinary
write (`SPEC.md` STORAGE-011). `s.x = 5; return s.x;` verifies, a sibling keeps
the value it arrived with without becoming known, a nested member is reached by a
longer path, and a refined member owes its predicate on the way in exactly as a
local's does. A write inside the parameter object does not reach the caller's
argument and does not reach another parameter.

Ownership stops at indirection, and this implementation stops well short of it:
a parameter whose type has a pointer or reference member is not tracked at all,
because such a member is not a modeled value type, so writing any member of such
a parameter is refused rather than treated as callee-owned. `*s.p` is therefore
never reached through this rule, and a fact about a pointee does not survive a
write through a pointer that may designate it. A parameter that may designate
caller storage gets none of this and is refused where it is written. A member
array of a by-value parameter is read at a term within the extent its type states,
whether or not anything wrote it.

The extent is a term rather than a count. A constant extent canonicalizes to a
literal, and the extent a capability states does not: `readable(a, n)` bounds a
region by a runtime value that no enumeration of elements can recover. A
subscript through a capability-held pointer therefore owes `index < n` against
that term, and the bound is proved the same way an array's is. The capability
and the bound stay on their separate channels: the capability permits reaching
the region, and the arithmetic decides which element was named.

A pointer capability without a count covers one object. A subscript on
that pointer owes `0 <= index < 1`, including for a member call or a write
following a read under a wider bound. A span without a count covers the
span's own elements, none for an empty one.
An index and an extent of different integer types, and a held and a required count,
are compared as exact integers, nonnegative and below (`SPEC.md` VERIFIED-047), so no
conversion changes a bound. A container subscript still states its bound on the index
converted to the size type (`SPEC.md` STDMODEL-012). A count stated in a contract owes
that it is defined, of its type and nonnegative on entry, whether the body uses it or not.
`e2e_nullable_capabilities`, `negative_verified_storage` and `negative_verified_calls`
exercise mixed widths and refuse indices and required counts that would fit only after truncation.

The obligation is generated wherever the index is a term, and the extent comes
from the array's resolved type rather than from whichever of its elements an
earlier access happened to form. A symbolic subscript into `const T (&a)[N]`
is therefore bounded without any prior `a[0]`, and a dependent extent states
the same obligation at each specialization's own substituted `N`: `i < 8` does
not bound an index into an array of 4.

Two routes reach an indexed array, and they answer different questions
(`ARCHITECTURE.md` 21). A C++ expression that denotes storage takes the Place
route, which owns capabilities, versions, writes and aliasing; a failure to
build that Place fails closed rather than falling back. An array already held
as a formal value takes the indexed observation of `FOUNDATIONS.md` 45, which
is read-only and has no version of its own. Both prove the same bound against
the same index term.

Observing an element establishes nothing about the index: the observation is
total, and `index < extent` is owed separately. An index Clang folds to a
constant outside the extent is refused as the decided out-of-bounds access it
is, rather than becoming an obligation that merely fails to prove. Indexed
observation admits neither injectivity nor extensionality, so equal elements
never prove equal indices or equal arrays.

A capability names the pointer whose storage it describes, `readable(p)`, as
`SPEC.md` 12.10 states it. RFC 0014 §12 writes the same capability over the
place, `readable(*p)`; that spelling is refused by name, because projecting it
as written would emit the dereference the capability exists to permit.

Pointer values and proof-side `null`/`non_null` case analysis are `IMPLEMENTED`
and unaffected. Reference capture and returned aliases remain sequenced behind
the rest of the storage model (RFC 0014 §17).

Steps 1 to 7 of that model are implemented. A place is a root - a local, the
referent a by-reference parameter designates, or the pointee a pointer
designates - and a path of projections into it, so a member of a member is an
ordinary place rather than a special case.
`PlaceVersion` and `PlaceRef` are the only version and read nodes in the VIR;
there is no parallel local-only path. Every read resolves a place to its current
version through one mechanism, and every write - a declaration, an assignment, a
compound update, an increment, a member initialization, a write through a
reference - establishes a version through one mechanism, which is where the
refinement crossing is generated.

Aliasing is conservative and proved only from what Clang resolves: distinct
locals never share storage, and within one object paths that differ at some step
select different members. A write to an object reaches the members inside it and
a write to a member reaches the object it belongs to, because they are the same
storage at different granularity. Two by-reference parameters may designate one
object, so a write through either havocs the other. A dereference is the
conservative case: two dereferences of different pointers may always alias, and
a dereference may reach any local whose address the body takes, which Clang
resolves. A local whose address is never taken cannot be a pointee and is left
alone. No type-based argument is used: strict aliasing presupposes the
undefined-behavior freedom a proof has not established.

An array local is the same model: it is a record whose members are its elements,
so a constant index names a place and a write reaches exactly that element. A
variable index names a symbolic element place instead, which is not resolved to
any particular element: it owes its bound, its value is opaque, and it is never
concluded disjoint from a sibling. Only aggregate initialization, or a copy or
a move C++ defines memberwise of a whole value of the record's own type, or a
construction by a verified constructor, which states what it initialized, is
admitted for a tracked record, because any other constructor call or default
initialization would leave a tracked member holding a value the body cannot
state.

The same membership checks cover partial-correctness bodies containing loops and
their callers, including unused refined locals. Corrupt or unresolved refinement
metadata fails closed.

A verified refined return can now supply the postcondition without a repeated
`ensures`. Ordinary refined-return declarations and unverified refined storage
are diagnosed explicitly. Refined fields and aggregates follow the construction
and update rules described above.

---

# Case analysis and induction status

C++L reasons over C++ types and adds no data types of its own (`SPEC.md` §19,
RFC 0005).

| Capability                                  | Status        |
| ------------------------------------------- | ------------- |
| Generic case engine (all representations)   | `IMPLEMENTED` |
| Arm binders, scope and named premises       | `IMPLEMENTED` |
| Exhaustiveness from a provider's partition  | `IMPLEMENTED` |
| Scoped-enumeration provider                 | `IMPLEMENTED` |
| Enum residual `unnamed(value)`              | `IMPLEMENTED` |
| `std::variant` provider                     | `IMPLEMENTED` |
| `std::optional` / `std::expected` providers | `IMPLEMENTED` |
| Pointer null / non-null provider            | `IMPLEMENTED` |
| Product decomposition providers             | `IMPLEMENTED` |
| Formal value model for the above            | `IMPLEMENTED` |
| Cross-provider nested decomposition         | `IMPLEMENTED` |
| Case splits on a runtime path               | `IMPLEMENTED` |
| Case facts invalidated with their version   | `IMPLEMENTED` |
| Impossible cases (`omit ... by ...`)        | `IMPLEMENTED` |
| `induction` with explicit arms / short form | `IMPLEMENTED` |
| Machine-integer induction principles        | `IMPLEMENTED` |
| Refusal of pointer induction (INDUCT-004)   | `IMPLEMENTED` |
| Mathematical-natural induction              | `IMPLEMENTED` |
| Mathematical integers `@Z` and `@N`         | `IMPLEMENTED` |
| `@Seq` `@Set` `@Map` domains                | `IMPLEMENTED` |
| Machine-to-domain conversions               | `IMPLEMENTED` |
| Domain-to-machine conversions               | `NOT PLANNED` |
| Domain spellings protected from macros      | `IMPLEMENTED` |
| Wildcard arms                               | `NOT PLANNED` |
| General-purpose algebraic data types        | `NOT PLANNED` |
| Runtime pattern matching (`match`)          | `NOT PLANNED` |

`induction` is implemented over an unsigned machine integer parameter of a
proof (`SPEC.md` INDUCT-001 to INDUCT-005): the short form, whose cases
automation must prove, and explicit `zero` and `successor(pred)` arms, where the
successor arm supposes `pred < max` and the claim at `pred`. The kernel states
both cases and checks them with its unsigned induction rule (core/kernel 0.9.0,
`TRUST.md` 5.1), so no assumption is added, and each accepted proof has a
refused twin (`e2e_induction`, `negative_induction`). With written arms it is
accepted exactly when the zero arm proves the base and the successor arm the
successor's case with those two supposed, and it is sound (`chk_induction`,
`induction_sound` in `formal/rocq/Derived.v`, `KERNEL.md` 17); it erases whole
(`fixtures/equivalence/induction.cpp`). The subject may be a variable a statement has
already introduced, or the predecessor of an enclosing successor arm: the goal is
stated again of every value of it, with each premise that mentions it, and the
kernel checks that restatement and its use at the variable
(`fixtures/induction_restated.cpp`). A signed integer, an unguarded `@Z`, an
enumeration, a refinement, a pointer and a class have no principle and are refused
(INDUCT-004), and the specification defines none over pointer structures and
collections.

Both forms also work over a parameter or binder of `@N` (INDUCT-001, RFC 0036,
core/kernel 0.17.0). The kernel finds the nonnegative guard of the selected binder,
under later binders and premises too, recovers the claim from it and states `P(0)`
and the step at a nonnegative `n`, with no upper bound since the addition is exact.
Automation tries induction over unsigned and natural quantifiers where nothing else
proves a goal. The kernel checks both cases as it checks written ones.
`kernel_induction_test` rejects a misplaced guard and one for the wrong binder.
`e2e_induction` uses the predecessor to instantiate a quantified premise and
checks erasure in C++17, C++20 and C++23. `negative_induction` rejects the same
proof without its step, a supposed machine upper bound on the predecessor and
induction on `@Z`. The short form with another parameter in scope is covered
by `e2e_integer_domains`.

The mathematical integers `@Z` and `@N` (RFC 0026, `SPEC.md` 19.1, CXXTYPE-004
to CXXTYPE-008 and CXXTYPE-011 to CXXTYPE-014) are written in Law and proof
parameters, quantifier binders, contract and loop clauses and ghost
declarations, with exact `+`, `-`, `*`, truncating `/` and `%`, unary `-` on
`@Z` and the six comparisons. The kernel gives `@Z` its own type, the integer
type of width 0 (core/kernel 0.11.0, `KERNEL.md` 3), with no new rule; `@N` is
`@Z` with `0 <= n` as membership, and each `@N` subtraction and `@N(x)` owes a
nonnegative result. `@Z(x)` and `@N(x)` convert every modeled integer exactly;
nothing converts a domain back, and a machine operand of a domain operation
other than an integer literal is refused. A domain where the program runs, any
other `@` spelling and a program's `$Z`, `$N`, `$Seq`, `$Set`, `$Map` or `$math` are
refused, and both domains erase completely (`e2e_integer_domains`,
`negative_integer_domains`, a refused twin, `kernel_integer_domain_test`). The
kernel represents integers of magnitude at most `2^127 - 1` and rejects a proof
that needs more (CXXTYPE-014). The integer domain suites cover protection
of all five domain names in ordinary files and included headers (CXXTYPE-008),
including a macro that consumes the entire token. They cover line splicing
with trigraphs enabled and disabled, a pipe, command-line definitions and
a configuration file that tries to define a domain outside the source
overlay. Verified units refuse caller-provided file remappings and explicit
precompiled inputs. `unit_lexer_test` distinguishes literal header names
from macro arguments in directives, including digraphs, header queries
and embed parameters. `e2e_integer_domains` and `negative_integer_domains`
check opposite verdicts with a header named `@Z` and a consumed `@Z`
argument on the same conditional line.

The mathematical collections `@Seq<T>`, `@Set<T>` and `@Map<K, V>` are `IMPLEMENTED`
for the observations and equality in RFC 0036 and `SPEC.md` CXXTYPE-005, CXXTYPE-006,
CXXTYPE-015 and CXXTYPE-016. Clang identifies the declarations of `size`, `at` and
`contains`. A sequence read needs an index within bounds. A map read needs evidence
that the key is present. Every argument must satisfy its declared type, including
refinements and nested domains.

An element, key or mapped value can use a refinement family at constant
indices or at earlier integral binders with a value-preserving conversion.
The bridge follows each written application separately, including
two uses of the same family in one map and names shared across namespaces.
`fixtures/indexed_collections.cpp` checks nested lookups, records,
quantified membership, extensional equality, an existential sequence
witness and reuse of a proof about a sequence. Its negative counterpart
tests a wrong key, stronger value bounds and missing definedness premises.

For `@Map<unsigned, @Seq<Below<n>>>`, the bridge resolves `n` by
declaration. Membership shifts its reference under both lookup binders.
The same predicate applies at observation, equality and proof reuse
(DEP-006, CXXTYPE-015). If the index has a refined type, its domain is
owed before assuming collection membership, even for an empty collection.
`negative_integer_domains_adversarial` checks invalid index domains under
implications and equality, a false bound, narrowing, a mutable global and
a reference inside a collection. Clang resolves integral casts, braced
construction and unary promotion of an earlier binder. The bridge checks
every intermediate conversion before treating a cast chain as an unchanged
binder.

Computed bounds such as `@Seq<Below<n + 1u>>` retain the resolved
integer operations, conversions and source binder positions. Arithmetic,
comparisons, Boolean operators, bitwise `&`, `|`, `^`, shifts and conditional
expressions use the ordinary VIR lowering and definedness checks.
The index must be defined before membership is assumed. The regressions
cover signed overflow, division by zero, guarded division, wrapping,
shadowing, proof substitution and an empty sequence in `Eq`.
The snapshot records every operation and operand. The typed replay reader
checks the tag, arity, width and enclosing slot. Both shift directions
retain the compilation mode. The count must be in range in every mode.
C++17 additionally checks the signed operand. The C++20 and C++23
tests accept negative operands with valid counts. The extracted checker
matched all 51 claims of `indexed_collections.cpp` and rejected a shift
retagged as unary. Explicit narrowing followed by widening keeps the
intermediate value. Implicit loss at the index boundary is refused
(DEP-009). Nonconstant calls remain unsupported in collection indices.

| Collection index operation | Status | Regression |
| --- | --- | --- |
| Explicit integral conversions, promotions and shifts | `IMPLEMENTED` | `e2e_integer_domains`, `negative_integer_domains_adversarial` |
| Quantifier positions in postconditions, function invariants and entry snapshots | `IMPLEMENTED` | `e2e_integer_domains`, `negative_quantified_propositions` |
| Predecessor and zero-arm positions in induction | `IMPLEMENTED` | `e2e_integer_domains`, `negative_quantified_propositions` |

A sequence binder supplies a nonnegative length and the membership of each element
in bounds. A set or map binder supplies a finite enumeration that covers every present
key and lists only valid, present keys. A map also supplies the membership of values at
those keys. `unit/collection_membership_test.cpp` checks the generated propositions
in both directions, including their quantifier scopes. These checks do not prove a
correspondence with a concrete container. The specification provides no operations
for constructing or modifying a collection.

Equality compares observations, including those inside records, arrays, pairs, tuples
and the active alternative of a sum. Equal keys give equal results. Equal sequence
lengths alone do not suffice. The compiler refuses a type with no defined equality or
an expansion exceeding depth 32 or size 4096. A written proof can use `rewrite` on
observations and must establish the membership of its arguments. Collections have
no cases, components or induction principle. See `fixtures/mathematical_collections.cpp`,
`fixtures/collection_laws.cpp`, `fixtures/refinement_collection_membership.cpp`,
`fixtures/collection_proofs.cpp` and the refusals in `negative/integer_domains.sh`.

---

# Termination status

| Capability                   | Status        |
| ---------------------------- | ------------- |
| Recursive calls with measures | `IMPLEMENTED` |
| Explicit `decreases` clauses | `IMPLEMENTED` |
| Well-founded recursion       | `IMPLEMENTED` |
| Termination checker          | `IMPLEMENTED` |
| Mutual recursion policy      | `IMPLEMENTED` |
| Termination diagnostics      | `IMPLEMENTED` |
| Nontermination isolation     | `IMPLEMENTED` |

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
[Contracts status](#contracts-status) (CLASS-021). A measure of `@Z` is refused.

---

# C++ safety status

The C++ safety model is essential to C++L's eventual guarantees.

A theorem about C++ execution is not meaningful if undefined behavior or incorrect machine semantics can invalidate the assumptions used by the proof.

| Capability                            | Status        |
| ------------------------------------- | ------------- |
| Signed-overflow reasoning             | `IMPLEMENTED` |
| Division-by-zero reasoning            | `IMPLEMENTED` |
| Shift validity                        | `IMPLEMENTED` |
| Bounds checking                       | `IMPLEMENTED` |
| Nullability reasoning                 | `IMPLEMENTED` |
| Object lifetime model                 | `PARTIAL`     |
| Reference validity                    | `PARTIAL`     |
| Pointer arithmetic                    | `SPECIFIED`   |
| Pointer provenance                    | `SPECIFIED`   |
| Aliasing                              | `SPECIFIED`   |
| Move semantics                        | `SPECIFIED`   |
| Destruction                           | `SPECIFIED`   |
| Uninitialized reads                   | `IMPLEMENTED` |
| Cast validity                         | `SPECIFIED`   |
| Data race reasoning                   | `SPECIFIED`   |
| Implementation of C++ safety analysis | `PROTOTYPE`   |

What is implemented is a set of obligations inside verified bodies, each owed
where the operation stands and proved by the kernel, and nothing outside them:
signed overflow, division by zero, the least value over `-1` and conversions a
signed target cannot hold (RFC 0019, [Machine arithmetic
status](#machine-arithmetic-status)); `index < extent` at every modeled
subscript of an array, a capability region and a standard container (RFC 0014,
RFC 0016, RFC 0020); and, for the container subset, that a span or element
reference is used only at the storage generation it was formed at and a span is
formed only over a container that outlives it. That last is the whole of
reference validity checked today. Shifts owe the count, operand and signed
left-shift obligations of `ARITH-005`, `DEFINEDBEHAVIOR-004` and
`DEFINEDBEHAVIOR-005` in the language mode Clang compiles in (`ARITH-014`). A
read of a local declared without an initializer -- a scalar, or a member or
element of a struct or array, through a constant or a variable index -- is
proven to follow an assignment on every path that evaluates it
(`DEFINEDBEHAVIOR-010`, `STORAGE-004`), as described under [Refinement
status](#refinement-status). Passing such a local by value, or by `const`
reference, is a read of it. Passed by mutable reference, it is a read too,
refused where the local is not shown assigned before the call, unless the
callee assigns that parameter for its caller: a verified function of the unit,
not a template or a member, whose definition assigns the parameter (an integer,
`bool` or enumeration) whole, before any other use of it, on every path by which
it returns. The callee's own verification then enters the parameter holding no
value and owes it assigned at each return, and the caller reads the local after
the call at the value the callee's contract states (`VERIFIED-041`,
`VERIFIED-033`; `TRUST.md` TCB-EFFECT-007; `e2e_out_parameters`,
`negative_out_parameters`). A callee that reads the parameter first, assigns it
on some paths or in an unsafe block, the local handed twice to one call, and a
local whose address is taken are refused at the call. Nullability reasoning
covers the pointer's Boolean nullness observation, explicit comparisons
to `nullptr`, guarded capabilities and literal null arguments in the
verified subset (DEFINEDBEHAVIOR-008, RFC 0035, [Memory model
status](#memory-model-status)). A comparison alone grants no access.
Unverified code stays outside this analysis and an unmodeled cast is
refused in a verified body.

Unsupported behavior must eventually be:

```text
rejected
or
unsafe
or
trusted
```

never silently verified.

---

# Memory model status

| Capability                     | Status        |
| ------------------------------ | ------------- |
| Lifetime model                 | `PARTIAL`     |
| Ownership model                | `SPECIFIED`   |
| Borrowing/equivalent reasoning | `SPECIFIED`   |
| Aliasing rules                 | `IMPLEMENTED` |
| Pointer provenance             | `SPECIFIED`   |
| Mutation model                 | `IMPLEMENTED` |
| Move semantics                 | `SPECIFIED`   |
| Destructor semantics           | `SPECIFIED`   |
| Standard container models      | `PARTIAL`     |
| Memory verifier                | `PARTIAL`     |
| Capabilities under a null test | `IMPLEMENTED` |
| Bit-fields                     | `IMPLEMENTED` |
| Resource calculus (RFC 0031)   | `PROTOTYPE`   |
| Resource intrinsics (RFC 0031) | `SPECIFIED`   |
| Profile and claim (RFC 0031)   | `PARTIAL`     |
| Library models (RFC 0031)      | `SPECIFIED`   |
| Modeled program of a body      | `PARTIAL`     |

The mutation model is the storage model of `SPEC.md` 12.10 (RFC 0014): places,
versions and one write path that invalidates whatever may alias the storage
written, described under [Refinement status](#refinement-status); member
functions and the container subset use it and add no mutation rule of their
own. The memory verifier is `PARTIAL`: memory capabilities over pointer and span
parameters, bounds at every modeled subscript and the container generations are
checked; ownership, provenance, destruction and moves beyond a container's are
not.

Aliasing here concerns invalidation in the verified storage model
(VERIFIED-039, VERIFIED-040). A direct write, a loop iteration and a
callee's effects all invalidate observations of possibly overlapping
places, including observations through a `const` reference. Only established
disjointness preserves them. This gives no general proof of C++ type-based
access validity or pointer provenance. The positive and negative suites for
`verified_storage`, `verified_methods`, `member_storage` and `sequenced_calls`
cover writes through aliases, repeated actual arguments and index changes.

Capabilities under a null test are `IMPLEMENTED` (RFC 0035, `SPEC.md`
VERIFIED-046, `TRUST.md` TCB-EFFECT-009). Tests pair each of 64 combinations
of operation, precondition and comparison with access on the opposite route. A precondition stating `p == nullptr ||
writable(p)`, or `p != nullptr -> writable(p)`, or either with `readable`,
holds the capability of `p` on the routes a comparison of `p` with `nullptr`
selects where it is not null: an `if` condition, alone, negated, or in a
conjunction or disjunction lowered route by route. A caller holding it may hand
the pointer to a callee stating it under the same test, and not to one owing it
whatever the pointer is (`e2e_nullable_capabilities`,
`negative_nullable_capabilities`). Refused by name: a write with no test, on
the null route or after a test of another pointer, the sized form, a test of
another pointer in the clause, and a trusted law admitting one.

For a literal `nullptr` passed by value, each guarded requirement generates
a proof of the actual argument's nullness. The call's other preconditions
still apply. `e2e_nullable_capabilities` checks the resulting eight call
preconditions in `null_arguments.cpp`, the runtime calls and the erased
program in three modes. `negative_verified_calls` rejects a null argument
to a strict callee and an unmet requirement on another argument. Reading
the pointee in a postcondition and converting a pointer implicitly in
`if (p)` remain outside the modeled subset.

The lifetime model is `PARTIAL`: the storage generations of the standard
container subset (see [Standard library verification
status](#standard-library-verification-status)) end every view and element
reference of a container's storage where the storage may be reallocated,
replaced or moved, and a view is formed only over a container that outlives
it. Lifetimes outside that subset are still refused or unmodeled.

Bit-fields of the program's own structs and classes (CONSTRUCT-122,
DECLCOVER-011) are `IMPLEMENTED`. A bit-field of integer, `bool` or enumeration type
narrower than its type is verified as an integer of its width, which the core
has at every width from 1 to 64, so its storage needs no fact beside its type,
and no kernel rule, axiom or assumption is added. It is a place of its own, as
any scalar member is: a store to it leaves the bit-field beside it as it was.
Sharing a memory location with its neighbours matters only to concurrent
access, which a verified body does not perform (CONCUR-003). A read is its
storage widened to the declared type, which then promotes by the bit-field's
width as Clang records. Every store, by assignment, by aggregate or value
initialization, through a reference, a pointer, the implicit object or a name a
structured binding binds to it, owes that the bit-field holds the value, signed
or unsigned: C++ leaves the value of one
that does not to the implementation in every mode (C++20 [expr.ass],
[dcl.init]), and that is never relied on (ARITH-008). So a verified body may not
store 9 in a 3-bit bit-field and claim it holds 1, or 9; ordinary code may, and
the e2e test prints the 1 Clang stores. A full-width or padded field holds the values of its declared
type, including both values of a `bool` with padding. An unnamed bit-field is not a member and is
passed over, as C++ does. A `const` reference to a bit-field binds a temporary
holding its value. An increment, decrement or compound assignment computes at the type
the bit-field promotes to by its width and owes that the width holds the result
(ARITH-013). A C++20 literal default member initializer is checked against
the storage range for both aggregates and constructors. A refined bit-field
checks its predicate on the widened value at entry and on each write.
A value must satisfy both its predicate and the field's width.
Union storage, volatile access and nonliteral defaults are refused. Taking a bit-field's
address and binding a non-const reference to one are ill-formed C++ that Clang
refuses first (`TRUST.md` TCB-AGGREGATE-005, `e2e_bit_fields`,
`negative_bit_fields`, a refused twin, `negative_signed_arithmetic`).

The resource calculus of the memory safety profile (RFC 0031 workstream B;
`SPEC.md` 32.7, MEM-008 to MEM-023) is `PROTOTYPE` in its checker and
`SPECIFIED` in its formal soundness. Its evidence contract is in place: the
resource state (regions of leaves, chunks with dyadic permissions, object
states, lifetime generations and content versions, release authority,
provenance, extents, guarded resources), the modeled program a certificate is
checked against, the judgment's shapes, the certificate and the verdicts, in
`resource/include/cppl/resource`, with the same shapes stated in plain Coq in
`formal/rocq/Resource.v` and held to them by `architecture_formal_model`
(calculus `cppl-resource-0.2.0`). The independent checker
(`resource/include/cppl/resource/check.hpp`, `resource/src/check*.cpp`;
`TRUST.md` 15.1) implements every rule of MEM-017, the ghost steps of MEM-018,
calls against checked, imported and asserted summaries with the reviewed
library catalog (MEM-019), discharges by context or by kernel-proven evidence
(MEM-020), binding, coverage and bounds (MEM-021) and the three verdicts
(MEM-022); `unit_resource_check_test` checks RFC 0031 6.8's allocation and
deletion, a bound the evidence proves, a guarded write under its null test and
a call of a library model, each with its nearest refused twin. A certificate
is written as canonical text (`compiler/artifact/include/cppl/artifact/certificate.hpp`)
and `cppl-recheck <evidence> --resource <certificate>` checks it against the
evidence it binds, as the kernel rechecked it, and the reviewed library
models of the configuration its binding names (`unit_certificate_text_test`,
`e2e_resource_recheck`); `architecture_resource_boundary` holds the checker to
the kernel alone, and `architecture_resource_boundary_fixtures` shows it
refusing a foreign include by path or by bare name. Not yet met, and so not
claimed: the Coq soundness of
the rules, of their composition over every finite prefix, of the guarded rule
(MSP-056) and of the checking procedure (MSP-035, MSP-036, MEM-023); the
checker's correspondence with the Coq checker (MSP-049); the certificate
mutation tests (RFC 0031 section 12) and certificate production outside
the standalone profile subset described below. That subset already relies
on the resource checker. Ordinary verification makes no profile claim.

The resource specification intrinsics and resource contracts of the profile
(RFC 0031 MSP-045, MSP-046, MSP-047, MSP-056; `SPEC.md` 32.8, MEM-024 to
MEM-033) are `SPECIFIED`: `owns`, `alive`, `aliases`, `disjoint` and `borrows`,
their recognition after ordinary lookup, the contract grammar, the guarded
nullable capability in the profile, contract transfer and the equivalence of
inferred and explicit contracts. The lowering of a resource contract into the
summary the calculus checks calls against, and of a call into its
instantiation from what the caller holds, is implemented in the obligations
layer (`compiler/obligations/include/cppl/obligations/resource_contract.hpp`;
`unit_resource_lowering_test`). It is a producer only: nothing calls it yet,
and a summary is what a contract states, never evidence that a body or a call
meets it. Refused by name there until the calculus has a form for them:
`owns(result)` of storage the precondition does not own; `alive` and
`aliases` in a postcondition; `disjoint` in a postcondition of the returned
pointer, or of two pointers the precondition does not put in one allocation;
and `disjoint` of two pointers each owned, which the calculus states only
within one region. Not yet complete: `writable` in a postcondition hands back
live objects of indeterminate value, and no clause hands back the whole of
initialized ones, `readable` being a share; a `borrows` source of reference
type; a call is instantiated only where the caller holds a chunk of exactly
each footprint required, an array's bounds spelled alike wherever the contract
names them twice, and an empty range only by an empty chunk; and a guarded
requirement met by a null argument is instantiated as the lowering proposes,
which the calculus's call rule does not yet state. Under
`--cppl-profile=` the front end reads each of the five as an intrinsic where
MEM-025 places one, an unqualified call of its arity in an `expects` or
`ensures` clause, and refuses by the rule it breaks one under any connective
but a top-level `&&`, under a quantifier, `old` or a C++ operator, and every
guarded form but `readable(p)` or `writable(p)` of the tested pointer
(`unit_resource_intrinsics_projection_test`). The bridge then refuses every
contract stating one by name, so no verdict rests on an intrinsic until a
certificate for it is produced and checked (MSP-055;
`negative_resource_intrinsics`, in C++17, C++20 and C++23). Outside the profile the five names are ordinary C++
and nothing changes. Before an intrinsic is refused for that reason, Clang's
ordinary lookup of its name where the clause stands is consulted, and its
operands are resolved (MEM-026, MEM-027). A call ordinary lookup also finds
is refused as ambiguous. Argument-dependent lookup is not made: a call with
an operand of a type that has an associated namespace or class is refused as
ambiguous wherever the unit declares a function of that name, which is
stricter than MEM-026. A call whose operands no intrinsic takes is refused by
name, and so is one that only an ordinary call could be: an ordinary call in
a contract under the profile is not checked yet, so the diagnostic says to
qualify it (`negative_resource_intrinsics`). Not yet met, and so not claimed: call-site satisfaction and every
verdict resting on an intrinsic, which wait on the compile producing a
certificate for a function with a contract (MSP-055).

The memory safety profile's policy, runtime domain, closure and claim (RFC 0031
workstream A; `SPEC.md` 32.9, MEM-034 to MEM-046; MSP-001 to MSP-005, MSP-025
to MSP-027, MSP-038 to MSP-044, MSP-052 to MSP-054) are `PARTIAL`. In place and tested in C++17, C++20 and
C++23 (`unit_memory_safety_test`, `unit_driver_options_test`,
`e2e_memory_safety_profile`, with mutation rows `msp-*`):
`--cppl-profile=memory-safe` and `--cppl-profile=memory-safe-strict`, the
strongest of several governing; the runtime domain of every unit, read from the
program Clang compiles (`clang/src/runtime_domain.cpp`); the four outcomes,
aggregated so no part is promoted; open entry points; strict refusal of
declared unsafe functions, unsafe blocks, trusted laws, manually asserted
library models and imported contracts; refusal of link inputs, link options,
instrumentation options, response files and link-only commands; the report
section and JSON member with the versioned baseline; and an unchanged ordinary
build. Not yet met, and so not claimed:

- Coverage of a definition outside the standalone slice. The compile certifies a
  free function over by-value scalars with automatic scalar storage, references and
  pointers to its own locals, straight-line code and branches, up to 512 nodes, with
  no callee, contract, loop, exception or dynamic storage: it proves the obligations,
  writes and reads the certificate, and counts the function as covered only where the
  resource checker accepts it without an assumption (`compiler/driver/src/resource_gate.cpp`,
  MSP-048). This part is `PROTOTYPE`. Every other definition is refused by name as not modeled (MSP-002,
  MSP-003).
- Library model categories (MSP-053) are decided by the policy, but nothing yet
  classifies a call as (a), (b) or (c).
- Invalidation after unchecked execution (MSP-054) is recorded as a dependency
  of each definition reaching an unsafe block; the checker that invalidates the
  facts it could affect does not exist yet.
- The verification interface records the policy, claim, scope, baseline,
  definitions and dependencies of a profile compile (MEM-053), and an
  imported interface written under a weaker policy is refused (MEM-054). No
  definition is yet traced to the imported records it rests on, since a covered
  one makes no call; under `memory-safe-strict` a definition resting on one stays
  refused until a validated link binds it.
- A configuration file the driver reads, a forced include, a precompiled
  header or a module, a unit compiled as another language and a header
  compiled on its own are refused, since the closure does not read what they
  add.
- Link closure over bound libraries (MSP-043, RFC 0032 CLI-030): every link
  input and link option is refused until library evidence binds it.
- No release claim rests on the profile (MSP-055).
The library models of the memory safety profile (RFC 0031 workstream D;
`SPEC.md` Y.44, STDOBL-044 to STDOBL-063; `TRUST.md` 28.4) are `SPECIFIED`.
Their table is in place (`resource/models`, `unit_resource_models_test`): for
`std::unique_ptr` with `std::make_unique`, `std::vector`, `std::string`,
`std::span` and `std::array` with scalar elements and default policies, and
their contiguous iterators, each operation's effect on the storage its object
owns or views and on its operand's, its precondition and its exceptional
outcome, bound to the standard and the library release read from the compile's
macros (libstdc++ 11 to 16, libc++ 16 to 22 on its stable ABI), with every other
configuration, specialization and operation, `std::span` in C++17 included,
refused by name. Each row is made an asserted resource summary for one call
(`unit_resource_summaries_test`): containers' elements under a pin, storage
replaced into a fresh region, iterators valid only while their range is held
alive, a unique_ptr's object with its `delete` authority, with the identity a
producer asserts parsed back exactly and the checker's catalog
(`library_summaries`) holding only the binding's configuration. Under a
profile the driver reads each unit's configuration from the unit's own
preprocessed macros and the trust report states it, with its binding
component, or why no model applies there, by name
(`e2e_library_model_configuration`). Programs lowered by hand that call the
summaries are put to the resource checker with the catalog the binding
selects (`unit_resource_library_check_test`): RFC 0031 6.2 and 6.5 and a use
after each operation that may replace a vector's storage or end a unique_ptr's
object are refused by the checker's rules, by name, and the same programs with
the use first are checked, conditional on the asserted models they call. Not
yet met, and so not claimed: a producer that reads the key from Clang, with
the leaf counts of sequential memory lowering, and emits the summaries, so
that a C++ unit's own calls are checked so; `cppl-recheck` handing the catalog
to the checker (MSP-048); shared ownership
(`shared_ptr`, `weak_ptr`), views, associative containers, and custom
allocators and deleters (MSP-028). No verdict rests on a library model yet.

The modeled program of a body (RFC 0031 workstream C2; `SPEC.md` 32.10, MEM-047
to MEM-052 and MEM-055; `TRUST.md` TCB-MEM-006) is `PARTIAL`. Under a memory safety
profile the Clang bridge lowers a function that is not a member, over integer,
enumeration and `bool` parameters, locals and results, to the operations of
the resource program: each automatic object's storage acquired, its object
begun and, on every path leaving its scope, ended and its storage released,
the last declared first; each read and write at the version its contents
hold; `if`, `while`, `do` and `for`, `break`, `continue` and `return`, with
`&&`, `||` and `!` as routes, join versions where routes meet and at every
loop head; and values as terms of the core's primitives
(`unit_resource_program_test`, in C++17, C++20 and C++23). Local lvalue
references and pointers to those objects are followed to the object each
designates, and an access through one is made to it (MEM-055). Every other form
is refused by name, among them pointer parameters, pointer arithmetic, arrays, classes, calls,
`new` and `delete`, `switch`, `goto`, `try` and `throw`, a modification inside
an expression and flowing off the end of a function returning a value. Each
program is given a certificate by the producer in
`compiler/obligations/src/resource_certificate.cpp`, built through the
checker's own rules with the versions the lowering planned where routes meet,
and the resource checker accepts every memory-defined body of that subset as
`Checked` with no evidence obligation; it refuses a read of an object with no
value, a local released as if deleted, released twice, read after its end or
left unreleased (`unit_resource_certificate_test`, in C++17, C++20 and C++23).
The compile covers the functions of the standalone slice above by such a
certificate (MEM-037). Not yet met, and so not
claimed: pointer parameters and every pointer use MEM-055 refuses, dynamic storage, calls, classes,
construction, destruction, RAII and moves, exceptional edges, loops in the compile's
own certificates, and
every verdict (MSP-055).

The exact formal memory calculus is not yet frozen.

---

# Machine arithmetic status

| Capability                       | Status        |
| -------------------------------- | ------------- |
| Mathematical integer distinction | `IMPLEMENTED` |
| Fixed-width integer semantics    | `IMPLEMENTED` |
| Unsigned `+` `-` `*` (modular)   | `IMPLEMENTED` |
| Order reasoning (linear)         | `IMPLEMENTED` |
| Signed `+` `-` `*` and unary `-` | `IMPLEMENTED` |
| Division, remainder              | `IMPLEMENTED` |
| Integral conversions             | `IMPLEMENTED` |
| Shifts, bitwise operators        | `IMPLEMENTED` |
| Checked arithmetic               | `IMPLEMENTED` |
| Checked arithmetic builtins      | `IMPLEMENTED` |
| Wrapping arithmetic              | `IMPLEMENTED` |
| Saturating arithmetic            | `IMPLEMENTED` |
| Big integer proof domain         | `IMPLEMENTED` |
| Bitvector solver integration     | `IMPLEMENTED` |
| Overflow diagnostics             | `IMPLEMENTED` |
| Floating point (binary32/64)     | `IMPLEMENTED` |

The built-in `bitvector-decision` strategy handles equalities and tests
over small words, narrowing conversions, and low and high fields of
unsigned words up to 64 bits. Its search budget allows eight independent
input bits in total and fewer than 4096 proposition nodes. It keeps
the computation width and signedness of every intermediate operation.
It proves each split and substitution and submits the whole tree to
the kernel. Running out of search or evidence budget yields no candidate
(EQ-009, EQ-010, `unit_arithmetic_test`, `e2e_bitvectors`,
`negative_bitvectors`). External solver integrations are tracked separately.

Explicit lifts into `@Z` and `@N` preserve the value of the machine
expression at the lift (ARITH-001, ARITH-003, CXXTYPE-007). The
`integer_domains` and `sequenced_calls` tests distinguish lifting a
wrapped unsigned sum from adding one to the lifted maximum. They also
reject an implicit change of domain and a false equality at wraparound.

Fixed-width integer semantics are `IMPLEMENTED` for the modeled widths
from 1 to 64 bits. Arithmetic, shifts, bitwise operations, conversions
and comparisons use the promoted types Clang selects. An operation that
C++ defines only under a condition owes that condition on each path where
it is evaluated (RFC 0019, ARITH-001 to ARITH-017).

A refused signed operation reports its promoted type and required numeric
range. Division and remainder name the quotient limit. Narrowing and
bit-field stores report the range at the destination. For a signed left
shift the representability note follows the selected language mode.
Coverage includes 8–64 bit destinations, a promoted unsigned short product,
one-bit fields and the C++17/C++20 shift boundary (`negative_signed_arithmetic`,
`negative_bit_fields`, `negative_enum_casts`, `negative_bit_operations`,
ARITH-005 through ARITH-008). A counterexample, when available, accompanies
the failed condition.

Unsigned addition, subtraction and multiplication use the ring modulo
`2^width` of the promoted common type (ARITH-003, EQ-002, EQ-009). Proofs
cover carry and borrow tests and cancellation under a common offset. For
an odd literal factor, automation can multiply both sides of an equality
by its modular inverse. The kernel checks the congruence and normalizes
the products at the original width. Even factors can map distinct inputs
to the same value. Tests reject cancellation in that case, replay with
a different coefficient and order claims that ignore a possible wrap
(`unit_arithmetic_test`, `e2e_linear_equalities`, `negative_linear_equalities`,
`e2e_arithmetic_properties`).

The six built-in integer comparisons use the promoted types Clang
selects, both as propositions and as Boolean results (EXPR-012,
EXPR-013). Linear order proofs account for possible wraps (EQ-009).
When an unsigned coefficient is even, scaling by the inverse of its odd
part leaves a power of two in the equation. For example, from
`2000006u * x == 2000006u * y` at 32 bits the search derives equality
modulo `2^31`. With both operands below `2^31` and `y < end`, it proves
`x + 1 <= end`. Admitting `x == 2^31` defeats the implication at `y == 0`,
`end == 1`. Tests check this boundary, proof replay with a weaker premise
and comparisons over all 65,536 pairs of signed and unsigned bytes
(`unit_arithmetic_test`, `e2e_linear_equalities`, `negative_linear_equalities`).

Division and remainder implement truncation toward zero at the promoted
type. Both owe a nonzero divisor and both exclude the signed minimum over
`-1` on every evaluating path (ARITH-007, ARITH-009). When a quotient is
itself a divisor the search can split on its being zero. In that case the
checked identity `x = (x / d) * d + x % d` gives `x = x % d`. For positive
`d` this contradicts `x >= d` or `x <= -d`. An input one short still fails
the divisor check. The kernel checks both branches and the original division
still owes its own conditions (`unit_arithmetic_test`, `e2e_unsigned_quotients`,
`negative_unsigned_quotients`, `e2e_arithmetic_properties`). The search is
bounded and does not decide arbitrary inequalities over symbolic divisors.
Signed overflow is checked at the promoted type before use of each
result (ARITH-006, DEFINEDBEHAVIOR-001). The arithmetic search proves
representability from linear constraints, checked bounds on both factors
or a guard through a quotient. For positive `b`, a proof of
`0 <= a <= MAX / b` also gives `0 <= a * b`, and `MIN / b <= a <= 0`
gives `a * b <= 0`. The search partitions `b` at powers of two. In each
interval it bounds either the product directly or the distance from the
quotient using the checked reconstruction identity. A strict sign needs
the corresponding strict bound on `a`. Tests exercise both factor orders,
the signed minimum, zero, a guard one short and an attempted replay under
a weaker guard (`unit_nonlinear_arithmetic_test`, `e2e_signed_arithmetic`,
`negative_signed_arithmetic`, `e2e_quotient_bounds`, `negative_quotient_bounds`).
If the search cannot prove representability, verification fails.

Signed addition, subtraction and negation use the exact linear result
under their representability obligations. For products, the sign cases
also apply when the product occurs in a comparison. The full range
`[-46340, 46340]` of each of two factors gives the bounds
`[-2147395600, 2147395600]` on their signed 32-bit product even though
translating the whole first interval to start at zero would make a
corner overflow. The tests cover the corresponding 64-bit bounds and
reject each stronger claim at a reachable corner (ARITH-006,
`unit_nonlinear_arithmetic_test`, `e2e_nonlinear_arithmetic`,
`negative_nonlinear_arithmetic`). Proof search remains bounded.

Integral conversions use the types Clang resolved (ARITH-008).
An unsigned target receives the residue. A signed target requires a
proof that the value fits, including in C++20 and C++23. For example,
given unsigned operands, `stride > 0` and `count <= INT_MAX / stride`,
the checker can establish that `count * stride` fits in `int`. On each
divisor interval the search compares the product with the quotient
times the divisor, then reconstructs the original bound. Tests cover
explicit casts, initialization, assignment and return, round trips
and a guard allowing one value too many for each of four signed widths
(`unit_definedness_arithmetic_test`, `unit_nonlinear_arithmetic_test`,
`e2e_unsigned_quotients`, `negative_unsigned_quotients`,
`e2e_signed_arithmetic`, `negative_signed_arithmetic`).

A compound assignment, `++` and `--` of any modeled integer type, `bool`, every character
type, an enumeration whose promotion Clang gives and a narrow bit-field included,
computes where C++ does (ARITH-013): at the type the operands convert to, a right
operand wider than the target among them, or at the target's promoted type for a shift,
`++` and `--`, at the width of `int` the Clang driver reports. The result is converted
back, each operation and the conversion owing its condition, through a pointer or an
element as through a name (`e2e_bit_operations`, `e2e_bool_integers`,
`e2e_compound_integer_types`, `e2e_pointer_updates`, `negative_compound_integer_types`,
`negative_pointer_updates`, `negative_bit_operations_adversarial`). The kernel
checks `|=`, `&=` and `^=` on two unconstrained `bool` values by cases on
their promoted values (`e2e_bit_bounds`, `negative_bit_bounds`).

A caller can reserve room for an increment after a verified multiplication
through a reference. For example, `count <= 32766u / stride` with positive
`stride` suffices for a callee requiring `count <= 32767u / stride`. The
caller then uses the product in the proven postcondition to justify the
next conversion to `short`. Tests reject the reversed comparison and the
increment when the first update can already reach 32767
(`e2e_compound_integer_types`, `negative_compound_integer_types`).

A bit-field promotes by its width as Clang records
(`negative_signed_arithmetic`). An integer cast to an enumeration whose
underlying type is fixed, scoped or written `: T`, is the integral conversion to
that type, owing that a signed one holds the value (`e2e_enum_casts`,
`negative_enum_casts`). `char8_t`, `char16_t` and `char32_t` are the unsigned
integers C++ makes them, at the width Clang gives them; `wchar_t` has the width
and signedness the Clang driver reports for the target (`__WCHAR_WIDTH__`,
`__WCHAR_UNSIGNED__`), and is modeled only where the analysis gives it that
width and a parse is given that answer. Each promotes and converts as Clang
records it
(`e2e_character_types`, `negative_character_types`). Shifts and
bitwise operators are `IMPLEMENTED`. The operators `<<`, `>>`, `&`, `|`,
`^`, `~` and the compound assignments
`<<=`, `>>=`, `&=`, `|=`, `^=` are lowered exactly onto the existing ring,
quotient and remainder primitives (`compiler/obligations/src/bits.cpp`): a shift
is the product with, or truncating quotient by, `2^count` (a selection over the
counts where the count is not a constant), a constant mask is a sum of remainder
runs, and two unknown operands are decomposed bit by bit. Every shift owes a
count in `0..width-1` (DEFINEDBEHAVIOR-004). The language mode is the one the
Clang driver compiles in, asked of it with the program's own arguments (its
`__cplusplus` and `__STRICT_ANSI__` under `-E -dM`), whatever selects it: an
option, a configuration file or the driver's default. The analysis is given it
explicitly as `-std=`, a verification interface records it and is refused in
another mode, and a unit whose mode cannot be established, or whose arguments
define `__cplusplus` anew, is not verified (ARITH-014). Before C++20 a signed
shift owes a nonnegative operand and, shifting left, a result its type holds
(DEFINEDBEHAVIOR-005); from C++20 it owes its count alone, `<<` is the product
reduced modulo `2^w` and `>>` the quotient rounded down
(`e2e_shift_modes`, `e2e_bit_operations`, `negative_bit_operations`). An
elaboration given no mode, which the driver never does, owes the conditions of
every mode, which asks more and never less. Conversions to a signed type
owe that the value fits in every mode, as ARITH-008 says. This moved the
verification semantics to `cppl-verification-10`. Because an operand is restated up to once
per bit, or a count once per selection, each nested operation multiplies the
term by the width. The shift and bitwise operations of one value are bounded
to `kMaxBitTermNodes` (2^16) nodes, and one past the bound is refused as
unsupported semantics before its term is built. Four 64-bit operands of `&` once
exhausted memory and are now refused (`negative_bit_term_bound`). So are some
laws that verified slowly before, such as `Eq(x ^ y ^ z, x ^ y ^ z)` at 64
bits. A local does not shorten the term, since its value is substituted where
it is read. A claim about a shift by a non-constant count is proven by
splitting on the count, from the root of the selection the core states, once
per condition, under a budget of its own (`kMaxCountSplits`, 128), each case
the path's premises exclude closing by their refutation: `x >> k <= x` for
`k < 64`, `x >> k <= x / 2` where `k >= 1`, `x << k >= x` where `x < 2`.
`x & y`, `x | y` and `x ^ y` of two unknowns are related to their operands by
one lemma for each unsigned type, which the automation builds and the kernel
checks (`compiler/automation/src/bit_bounds.cpp`): `x & y` is at most each
operand, `x | y` at least each and, where `x + y` does not wrap, at most it,
and `x ^ y` at most `x | y`, for signed operands the path shows not negative
too and for the compound assignments; a claim one step past these is refused
with its counterexample (`e2e_bit_bounds`, `negative_bit_bounds`,
`unit_bit_bounds_test`). This changes what verifies, also under
`cppl-verification-12`. The search can now use a power-of-two bound
for both operands of OR and XOR. It can prove `(x | y) <= 255` for two
unsigned bytes and `(x & y & z) <= x` for unsigned operands
(`bit_ranges.cpp` and its refused twin). At a leaf of a count selection,
the search can establish another count by linear arithmetic and substitute
it in a goal or a premise. This covers consecutive counts, counts adding up
to 63 and a C++17 signed left shift guarded by a shifted upper bound.
The kernel checks the equality and the substitution. A weaker sum bound
and a count that may reach 64 are refused (`e2e_bit_bounds`,
`negative_bit_bounds`, `unit_bit_bounds_test`). Independent counts may
still exhaust the case budget. The compiler refuses operations past
`kMaxBitTermNodes`. Every goal that
uses the lemma carries its evidence, about 3 MB as `--cppl-emit-evidence`
writes it for 32-bit operands and 6.5 MB for 64-bit ones, which the compiler
holds while it checks the translation unit. The lowering's identities are proven
over the model's integers in `formal/rocq/Bits.v`, as correspondence lemmas
outside the trusted base. The arithmetic property test runs every operator at
the edges of eight types and seeded values, in C++17 and C++20, against the
host's executed value and the standard's definedness for the mode
(`e2e_arithmetic_properties`). Before C++20 a signed `>>` of a negative value,
and a signed `<<` whose product only the unsigned type holds, are defined with a
value the implementation chooses. Both are refused, by the nonnegative operand
and the representable result a signed shift owes before C++20, as a conversion
to a signed type owes that it keeps its value in every mode (ARITH-008). A conversion between `bool` and an integer
type, implicit or written, is what C++ defines it to be: an integer converts
to `bool` as whether it is nonzero, and `bool` to an integer as 1 when true and
0 when false (`negative_boolean_conversions`). An enumeration whose underlying
type is fixed is a value of that type. An unscoped one without a fixed type
holds the values of the narrowest integer type that holds its enumerators,
signed where one is negative ([dcl.enum]/8): `enum Phase { idle, busy, done }`
holds 0 to 3 and `enum Balance { owed = -1, even, ahead }` holds -2 to 1, and
it is modeled as that type. A value of an unscoped enumeration converts to an
integer type as that value and to `bool` as whether it is nonzero, a bit-field
of one at least as wide as its values holds each of them, and a cast of any
enumeration's value to an integer type is that value converted. An integer
cast to an unscoped enumeration without a fixed type owes that its value is one
of the enumeration's, whatever the signedness, since C++ leaves any other
undefined ([expr.static.cast]/10; `Definedness::Enumeration`). libclang does
not say whether a type is fixed; the bridge reads it from the declaration Clang
prints, ` : T` after the name exactly where it is (`fixed_underlying_type` in
`clang/src/enumerations.cpp`), and a cast to an enumeration whose printed
declaration has any other shape, such as one with an attribute, is refused by
name, as is a cast to one whose enumerators are all 0, which C++17 gives the
value 0 alone. Such an enumeration's value is read as its whole underlying
type, which asks more and never less (`e2e_unscoped_enumerations`,
`negative_unscoped_enumerations`). This changes what verifies, also under
`cppl-verification-12`.
A non-volatile integer constant of static storage can use arithmetic
in its initializer. Each read owes that evaluation is defined unless
the language has already required a constant expression. A floating
constant needs `constexpr`. A fold alone cannot justify an overflowing
initializer or an undefined index (`negative_global_constants`,
`e2e_constant_indices`, `e2e_memory_safety_profile`).

`<cppl/wrapping.hpp>` supplies `cppl::Wrapping<T>::add`, `sub` and `mul`.
Each pure definition reduces into the specified signed or unsigned integer
type, including narrow integers and plain `char` (ARITH-015 to ARITH-017).
Only instantiated members contribute definitions (TEMPLATE-001, PURE-005).
`e2e_wrapping` checks symbolic cancellation, signed wrap and the erased
program against wider arithmetic. `negative_wrapping` refuses an ordinary
signed sum without a range proof and rejects unsupported types.

`<cppl/checked.hpp>` supplies `cppl::Checked<T>::add`, `sub` and `mul`.
Each verified call returns the overflow flag and writes the residue to a
`T&` even on overflow. Both results have contracts in terms of pure
overloads. The arithmetic search can unfold the flag in a caller's
premise and prove both cases with the existing kernel rules
(`e2e_checked`, `negative_checked`, `unit_arithmetic_test`).

`<cppl/saturating.hpp>` supplies `cppl::Saturating<T>::add`, `sub` and
`mul`. The pure definitions choose the endpoint from the operands on
overflow, including unsigned subtraction below zero and the signed minimum
times minus one. `e2e_saturating` proves bounds and checks every byte pair
and wider boundaries before and after erasure. `negative_saturating` checks
false endpoints and unsupported types. All three headers install under
`include/cppl` and use the existing builtin correspondence (TCB-EFFECT-008).

Checked arithmetic builtins are `IMPLEMENTED` (RFC 0034, ARITH-015 to
ARITH-017, `TRUST.md` TCB-EFFECT-008). The bridge checks Clang's declaration
before modeling a call. `__builtin_add_overflow(a, b, &x)`,
`__builtin_sub_overflow` and `__builtin_mul_overflow` store the core's wrapping
operation at the type of `x` and return the negation of its representability
test, where `x` is a local or a parameter of a standard integer type, a
reference parameter's referent included, whose type holds every value of each
operand's type. The call is a write of `x` after its operands, admitted where
C++ evaluates it with the full-expression -- returned, negated, in an
initializer, as a statement -- and as an operand of an `if` condition's `&&` or
`||`, which is lowered on the route that evaluates it; a loop carries the write
as it carries an assignment. Proof search splits cases on a representability
test as on a comparison. When a contract uses the flag as a value, a linear
step, product bounds or a quotient guard can establish that bit before
substitution. The kernel checks the evidence, including each bound.
`e2e_overflow_builtins` compares both outputs against exact integer arithmetic
for every pair of signed bytes and every pair of unsigned bytes for all three
operations, before and after erasure, in C++17, C++20 and C++23. A contract
reading the stored value where the flag is
false is proven, and one reading it where the flag may be true is refused with
its counterexample (`e2e_overflow_builtins`, `negative_overflow_builtins`).
Refused by name: the builtin in an arm of `?:` or on some paths of `&&` or `||`
outside an `if` condition, writing a global, a member, through a pointer, a
`volatile`, `static` or `bool` object, an operand wider than the object, a read
C++ does not order against the write, the typed variants such as
`__builtin_saddl_overflow`, and any other address-of (CONSTRUCT-022).

A three-way comparison (CONSTRUCT-044, `TRUST.md` TCB-ARITH-006) of integers,
`bool` values, enumerations or modeled floating values, whose result is tested against literal 0 where it
stands -- by `<`, `<=`, `>`, `>=`, `==` or `!=`, with the 0 on either side, or
by `std::is_lt`, `std::is_lteq`, `std::is_gt`, `std::is_gteq`, `std::is_eq` or
`std::is_neq` -- is the same relation between its operands as Clang converted
them, the 0 on the left swapping the operands; it owes nothing more, since the
comparison is defined for every value. Two floating values of which one is a NaN are
unordered: of the tests only `!= 0` holds (`e2e_floating_forms`). Refused by name: an ordering
stored, passed or returned, or produced by a class's `operator<=>`, defaulted
or not; two orderings compared with each other, or one with anything but
literal 0; and `<=>` of pointers or of floating values where floating point is not modeled
(`e2e_three_way`, `negative_three_way`).

Binary32 and binary64 arithmetic implement the model of RFC 0030
(FLOAT-001 to FLOAT-004, COVERAGE-012, CONSTRUCT-002,
`TRUST.md` TCB-ARITH-007 to TCB-ARITH-010).
`float` and `double` are the kernel's binary32 and binary64 where the driver
establishes, for the options and pragmas a unit is compiled with, IEC 559
formats evaluated without excess precision or contraction: the target's
macros, `__FLT_EVAL_METHOD__` 0, SSE registers on x86, contraction turned off
by name (`-ffp-contract=off` or `-ffp-model=strict`, since Clang contracts by
default in C++), no fast-math option, configuration file or floating-point
pragma. Otherwise every floating type is refused, naming what was not
established, and `long double` and the other floating types always are. A
literal is read from its encoding alone, a `float` one only where binary32
holds it exactly. `+`, `-`, `*`, `/`, unary `-`, the six comparisons,
conversions between the formats and to and from integer types, and updates of
a local, member or element are lowered onto the float primitives, and each
operation owes what C++ leaves undefined of it where it is evaluated: a
divisor other than +0 and -0, a result that is an infinity or a NaN only where
an operand is one, and a truncation the integer type holds. On literals the
kernel's evaluation decides it. On unknown values it is proven where literal
bounds in scope make the operation defined: each operand's bounds bound the
operation's value through the rows of `cppl-core-0.13.0` (the monotonicity of
each operation in each operand, orders chained, finiteness between finite
bounds), a product of factors of either sign is taken by cases on one's sign,
and the kernel checks every step (`compiler/automation/src/float_bounds.cpp`).
Where the bounds admit an overflow, a NaN, a zero divisor or a truncation the
type does not hold, it stays unproven: a quotient by a divisor bounded below
only by +0, which may be subnormal, among them. Integer bounds carry
through rounding by monotonicity. For conversions between formats, search
can use stated bounds on the converted value. A sum or difference of unbounded unknowns stays
unproven even where it is defined. `-x` is defined of every `x`. A comparison of
unknowns is decided by following the orders in scope from one value to the other,
however many lie between. One that holds excludes the one that reverses it, so a path
whose conditions contradict each other returns nothing that must be proven.
Formal `Eq<T>` for a floating type states identity of modeled values.
It distinguishes signed zeros and is reflexive even on the modeled NaN.
The C++ test `x == y` instead compares zeros equal and is false for NaN.
A successful equality gives both weak orders. An order that holds excludes
NaN for both operands. A failed order gives the reverse comparison only
with independent evidence that neither operand is NaN. The search applies
this to clamps, chains of equalities and disjunctions that handle NaN
(`e2e_floating_orders`, `negative_floating_orders`, `e2e_floating_comparisons`,
`negative_floating_comparisons`). The default floating-point
environment is reported beside each claim that rests on it, never as a kernel
fact, and travels through calls and verification interfaces
(`e2e_floating_values`, `negative_floating_values`, `e2e_safety_subset`, the
`float-bridge-*` mutation entries).

A floating value may be stored in a scalar object. A member left out of an
initializer is +0, one with a literal as its default value holds it, and
verified constructors, braced initializers, `thread_local` variables, lambda captures
and parameters, ghosts, range-based `for`, the
elements of `std::vector`, `std::span` and `std::array` and the payloads of
`std::optional`, `std::variant` and `std::expected` take one. A verified handler
can catch a floating value by type but cannot read its parameter
(EXCEPTCONCUR-008). A named constant, at
namespace scope or `static`, is the value Clang computes for it where it is declared
`constexpr` or initialized by a literal; one whose initializer overflows, is
invalid or writes a literal outside its type's range is refused. An update is
computed in the type C++ computes it in and converted back, as in `f += 0.1` of a
`float` and `n *= 1.5` of an `int`, and owes that the result fits. A
floating value converts to `bool` as `x != 0`, which is true of a NaN
(`e2e_floating_forms`, `negative_floating_forms`). Branches may return different
floating values. `?:` can select an initializer of a local or a ghost, the
value in an assignment or update, a call argument, a return value or an
operand of a floating operation or comparison. Each arm owes only its own
operations. Ghosts bind the selected value before the next declarator and
erase in full. An effect in either arm prevents erasure
(`e2e_floating_selections`, `negative_floating_selections`). The bridge
refuses unsupported selection sites and operations reading more than 64
arms. The library models cover selected numeric functions separately.
Calls such as `std::sqrt`, `std::fma` and floating environment access
remain outside RFC 0030.

---

# Verified C++ subset status

| Capability                                   | Status        |
| -------------------------------------------- | ------------- |
| Explicit V1 verified subset (RFC 0022)       | `IMPLEMENTED` |
| Annex X constructs verified in a body        | `PARTIAL`     |

The constructs a verified body may use are listed, one row for each construct
of `SPEC.md` Annex X, in `tests/fixtures/subset/manifest.tsv`, and
`e2e_safety_subset` checks every row on every run (RFC 0022). Of the 151
constructs, 128 are verified: each has a fixture that is proven with nothing
unresolved and runs, and a refused twin, the same program with one thing
changed, that shows the construct is modeled rather than passed over. The other
23 are refused wherever a verified body uses them, each with the diagnostic its
row pins, and never written to an object: among them pointers
other than parameters read under `readable`, dynamic allocation,
unresolved `typeid` observations and `dynamic_cast` tests, casts between class types
other than a conversion to a reference to a base whose members the class holds
and a downcast of an object known to be of the class cast to or of one deriving
from it, unions,
static storage and globals other than constants, thread-local storage other
than the `thread_local` locals described under locals above,
coroutines and modules. The manifest
must name each construct of Annex X exactly once, so a construct the
specification adds is refused until it is classified. `PARTIAL` above is the
share of Annex X verified, not a weakness of the matrix: widening it is a later
RFC.

The rest of the test fixtures are held to the same standard. Every fixture the
compiler accepts has a refused twin, the same program with one thing false,
listed in `tests/fixtures/negative/twins/manifest.tsv` and checked by
`negative_refused_twins`. It compiles 179 twins beside their fixtures,
including any imported units. Another 186 fixtures have counterparts
checked by their own scripts. Twelve fixtures are themselves the refused
half of a pair and 24 fixtures are exempt, each
with its reason, because they state no claim (ordinary C++ clients, among them
programs using C++L words as their own names, tampered erasures, a C++ type
error). A fixture added without a row fails the test.

---

# Unsafe and trusted boundary status

| Capability                          | Status        |
| ----------------------------------- | ------------- |
| `unsafe` syntax                     | `IMPLEMENTED` |
| `trusted law`                       | `IMPLEMENTED` |
| Trusted memory propositions         | `PARTIAL`     |
| Unsafe-to-verified transition rules | `IMPLEMENTED` |
| Unsafe dependency reporting         | `IMPLEMENTED` |
| Trust propagation                   | `IMPLEMENTED` |
| Assumption closure                  | `IMPLEMENTED` |
| Trust reporting (closures, categories) | `IMPLEMENTED` |
| Trust report output (text and JSON) | `IMPLEMENTED` |

The intended verification statuses are:

```text
PROVEN
TRUSTED
RUNTIME-CHECKED
UNSAFE
UNVERIFIED
UNRESOLVED
```

`PROVEN` and `TRUSTED` are distinct implemented states, and `UNRESOLVED` is the
fail-closed default. A `trusted law` is assumed rather than proved and is named
in the trust report with its location and a content-derived identity; writing a
proof for one is refused, since the declaration would ask both to assume and to
prove it.

A proof uses a trusted law by naming it in `exact`, `apply`, `rewrite` or
`contradiction` (`SPEC.md` TRUSTED-006 to TRUSTED-009, PROOFSRC-005). The proof
is then established relative to it: its evidence is closed over the law's
proposition as a premise, and the kernel checks the claim under exactly the
premises its verdict names, so a claim cannot use an assumption it is not
reported as resting on. The law's own premise is still owed, and the law is not
a premise anywhere it is not named. A proof that uses such a proof rests on the
same laws, an omitted case rests on those of the proof it is written in, a
runtime path claimed not to occur rests on those of the proof it names, and a
verified function's contract rests on those of the obligations of its body and
of every contract it calls, closed to a fixed point over recursive calls. Each
proven law, proof declaration, proof of a law instance, contract, omitted case
and impossible path is reported with its closure, marked as named directly or
reached through what it uses, and each category is split into
`assumption-free` and `relative to trusted laws`. Trusted laws nothing rests on
are listed as unused. A dependency the report cannot attribute is an internal
error, not an omission.

A call to a function whose unsafe code may write what it is handed -- one that
holds an unsafe block, calls such a function, or is recorded by an imported
interface as resting on one -- is modeled as writing every reference, pointer
and view it hands over, whatever their constness: the callee's contract
describes each at the value the call leaves there, temporaries included, so no
caller keeps a fact about a `const` argument that `const_cast` in the block
could break (`TRUST.md` TCB-UNSAFE-004, `negative_unsafe_callees`).

A runtime path claim is the one way a trusted premise enters a verified body, so
a contract rests on a trusted law only through one, in its own body or in a
function it calls. A recursion group is closed the same way, to a fixed point
over its cycle, which `tests/unit/trust_closure_test.cpp` exercises with trusted
laws and unsafe blocks. Across translation units, a verification interface
carries each recorded contract's closure, each category apart: a claim proven
through an imported contract rests on that record, as an external verified
dependency, and on the trusted laws, library models, unsafe blocks and further
imported contracts its proof rested on, each named in the report with the
interface and record it came from (`SPEC.md` TUBOUND-002, TUBOUND-006). Such a
claim is never assumption-free, and whenever an interface was imported the
report says that interface provenance is unauthenticated (`TRUST.md`
TCB-XTU-010). A verified call to a function defined in another unit whose
interface is not imported is refused, so no claim rests on an assumption this
unit cannot list.

Both reports identify each checked proof by the SHA-256 digest of its
canonical portable evidence and associate the obligations with the claims
they support. They also list possible external boundaries in the non-system
runtime AST with source locations and scan completeness. The JSON document
names, for each claim, the
proven claims its proof uses directly (`proof_dependencies`, `TRUST.md` Annex
C.2), so the proof-dependency graph is discoverable from it. The report is written as text by
`--cppl-trust-report` and as a JSON document for tools by
`--cppl-emit-trust-report=<file>` (`DEVELOPER_GUIDE.md` 12.2): one summary
rendered twice, each claim classified by one predicate in both, and every count
and claim list of one checked against the other (`e2e_trust_report_json`,
`unit_trust_report_test`). The document states of each claim whether its trusted
closure is empty (`TRUST.md` Annex C.5), records the build, and is written only
once a compile has verified; a compile that does not verify removes one an
earlier compile left at its path. Runtime validation sites are reported, each
`RUNTIME-CHECKED` with the claims resting on it (`SPEC.md` RUNTIMECHECK-013,
RUNTIMECHECK-014), and cross units in their own interface category.

A trusted law may admit a memory proposition, `readable(p)` or `writable(p, n)`,
under an ordinary premise (`SPEC.md` TRUSTED-003, VERIFIED-044). It is recorded
as an explicit assumption with its location and a content-derived identity,
reported `TRUSTED` with what it admits, shown so in an editor, and erased. This
is `PARTIAL` for one reason: a capability is not a proposition the kernel checks
(RFC 0014 §10), so no proof goal or premise can be one, and no statement can
name such a law as evidence. It is therefore listed among the unused trusted
laws with that reason. A proof statement naming one, and a proof or an ordinary
law whose own claim is a memory proposition, are refused by name
(`negative_trusted_dependencies`). No construct of this implementation consumes
a trusted capability; one would need a statement that names capability
evidence, which `SPEC.md` does not yet define. [RFC 0038](rfcs/0038-trusted-memory-use.md)
proposes such a statement for review. It is outside 1.2.0.

An indexed parameter restricts the declaration's domain. Its index must
be defined even without a premise or explicit count. Membership conditions
appear in the trust report and participate in the assumption identity.
A global evidence name shared with a proof, a trusted logical Law or
another trusted memory Law is ambiguous (TRUSTED-009).

Every proven claim is listed in the trust report with the content identity of
what it states (`TRUST.md` 36.1): under `Trust-dependent claims` with each
trusted law it rests on, or under `Assumption-free claims`. A law named twice,
or reached both directly and through a proof, is one dependency, marked direct;
a law reached through another law's written proof is reached through a proof it
uses (`fixtures/trust_closure.cpp`).

`unsafe` marks a runtime boundary (`SPEC.md` 26). A block `unsafe { ... }` and an
`unsafe` function declaration are recognized under the same C++-first rule as
every contextual word: in a unit that uses the word for anything else, both stay
ordinary C++, and a warning says so where an unsafe boundary could have been
meant: on a declaration, and on a block in a verified body or whose braces hold a
statement (`WORD-018`). `unsafe{};` elsewhere is a temporary, and nothing is
said about it. Both erase to the C++ they mark: the keyword
leaves, and the function, the block's braces and every statement in it stay and
run as written (`fixtures/equivalence/unsafe_boundaries.cpp`).

In a verified body a block's statements are not verified: nothing they compute
is known after the block, and they establish no fact (UNSAFE-003, UNSAFE-005).
Every place the block could have written gets a fresh value no earlier fact
describes and that keeps no refinement (`TRUST.md` TCB-UNSAFE-002,
TCB-UNSAFE-003): what a pointer designates, the storage a reference parameter
designates, and every local whose address the body takes or that any unsafe
block of the body names, since a block may keep an address and write through it
later from a block that never names it. A name a structured binding declares is
the member or element it designates, and a copy's decomposition is an object of
its own that a block naming one of its names may reach whole, an array's next
element included; a write through a binding reaches its object as a write
through a reference does (`negative_unsafe_exits_adversarial`). A parameter the
body does not follow that a block may rebind is refused, and writing a member or an element of one,
taking its address, binding a reference to it or calling a member function on
it is rebinding it: a member is part of its object. No memory capability of the
contract holds
after a block, for a dereference or for a verified call. Control may leave a
block by a `return`, a `goto`, or a `break` or `continue` of an enclosing loop
or switch, at a moment nothing checked chooses: each such exit is a path of its
own, taken or not as an unknown condition says, that leaves from the block's end
state, where every place the block may have written is unknown. It owes what
that jump owes anywhere: the postcondition and the result type's refinement at
a return, the invariant and the decrease at a `continue`, what follows the
label or the loop otherwise. A value it returns is unknown within the result
type, member by member for a record; a record type that states a refinement is
refused there, since nothing owes it of that value. A `break`, `continue` or
`goto` that stays inside the block is not an exit. Refused by name: a computed
`goto`, whose target is not known, and a jump to a label before the block,
which forms a loop that states no invariant (`clang/src/unsafe.cpp`,
`e2e_unsafe_exits`, `negative_unsafe_boundary`). An exception may leave a block
too, and since its statements are not lowered, what may raise one is read from
them: a `throw`, a `new`, a `dynamic_cast` to a reference, a `typeid`, a call
to a function not declared not to throw or to any override a virtual call may
run, and what Clang runs there that no call spells, a default argument, a
default member initializer and the destruction of an object or temporary whose
destructor may throw; a default argument is read wherever a call stands. The
block is read closed: a statement or expression this implementation does not
read as unable to throw, a `delete` of a class object, a range-based `for`, a
structured binding, a lambda, a `try` block, and the initialization of an
object whose class, a member's or a base's declares a constructor, a
constructor template or a destructor, or that is a closure, is itself a site,
taken to be able to throw, and so are a value of a class that converts by a function of
its own, which a braced list may apply out of sight, and a use of a
`thread_local`, by name or as a member, whose dynamic initialization runs
there or that this unit does not show initialized. A specialization of a
class template is read as Clang instantiated it
(`negative_unsafe_exits_adversarial`). An exception
leaving the block runs the destructor of every verified local alive, or of what
a constructor constructed, each owing its precondition there, and enters a
handler around the block; nothing the block may have written keeps a fact. A
`throw` in a block of a constructor is refused where the destruction of what it
constructed is not modeled. A function whose block holds any of them may itself
end by an exception, and its caller is treated so. Not so one declared not to
throw, a destructor, where the exception ends the program, or a block inside a
`try` whose `catch (...)` catches it
(`negative_unsafe_exits_adversarial`, `e2e_unsafe_exits_adversarial`). Proof
syntax inside a block is refused. A contract proven across a block is partial
correctness only, since nothing says the block terminates. What follows a block
is established only by explicit means (UNSAFE-004): a runtime check on the path
after it, or a claim that the path cannot occur, which may rest on a trusted
law.

An `unsafe` function is neither verified nor pure, however its declarations are
spelled, and states no contract; a verified body calls one only inside an unsafe
block, and a proposition cannot mention one. A `pure` function holding an unsafe
block is not pure. Unsafe functions are recognized at namespace scope; one
declared in a class is refused. Each refusal is a fixture of its own
(`negative_unsafe_boundary`).

The trust report lists every unsafe boundary a unit writes, each outermost block
with the verified function that holds it and each unsafe function once however
often it is declared, whether or not anything rests on it. Every claim that rests
on one is listed under `Unsafe-dependent claims` with each block, marked as in
its own body or reached through a verified call: a contract whose body or any
verified callee's body holds a block, and a claim that a path or a case of such a
body cannot occur. Such a claim is counted `relying on unsafe code` and is never
listed as assumption-free, whatever else about its function is proven
(`TRUST.md` TCB-REPORT-005). An unsafe block is not a trusted assumption and
adds none (`fixtures/unsafe_boundary.cpp`). An editor colors `unsafe` where the
compile of the unit recognized it.

---

# FFI status

| Boundary                     | Status        |
| ---------------------------- | ------------- |
| C                            | `IMPLEMENTED` |
| Objective-C++                | `PROTOTYPE`   |
| Objective-C++ file selection | `IMPLEMENTED` |
| Objective-C++ region erasure | `IMPLEMENTED` |
| JNI                          | `SPECIFIED`   |
| N-API                        | `SPECIFIED`   |
| WASM imports/exports         | `SPECIFIED`   |
| Inline assembly              | `SPECIFIED`   |
| OS APIs                      | `SPECIFIED`   |
| Verified FFI contract format | `NOT STARTED` |
| FFI contract checker         | `NOT STARTED` |

Foreign code must not automatically count as verified.

The C boundary uses ordinary C linkage (FFI-001 to FFI-003).
`e2e_objective_cpp_c_linkage` and `e2e_erased_headers` cover C clients,
layout and exported symbols. In `e2e_native_interop` a checked export
calls a wrapper that reads a C function through an unsafe block. Its
bound follows from the branch after the block. The report retains the
unsafe dependency on both contracts. The suite rejects an unwrapped
foreign call, a bound claimed without the branch and an unguarded index.
The foreign implementation and the C caller remain unchecked.

Objective-C++ is experimental Objective-C++ compilation with checked C++
regions (RFC 0032; `SPEC.md` 35.1, FFI-004 to FFI-013), not Objective-C
verification, and it makes no memory safety claim for any code. A unit named
`.mm` or `.M`, or one that `-x objective-c++` or `-ObjC++` selects, is compiled
by `cppl`: its verified functions, laws and proofs are checked as in a C++ unit
and erased, and the unit is then the code Clang makes of it without its C++L,
compared with native compilation at `-O0` and `-O2` in `c++17`, `c++20` and
`c++23`, under ARC and without it. Checked code refuses every Objective-C
construct and every Objective-C value by name. A unit compiled as C or
Objective-C is refused for any C++L it holds, and is otherwise Clang's. A
verified function with C linkage keeps its native symbol, visibility and
layout for C, Objective-C and Swift callers, which are unchecked. Verification
interfaces and trust reports are bound to the unit's language mode, its
Objective-C runtime, ARC, blocks and exceptions included, and a trust report
says of each Objective-C++ unit that only its C++L is checked. The language
server reads a document in the language its build compiles it in.

The driver and language server honor an explicit `-x` before the global
`-ObjC++` selection. The latter selects source mode even for `.c`, `.m`
and `.h`. The driver and editor tests check that choice. On Linux,
`e2e_objective_cpp` checks erasure against Clang and the reported scope.
`negative_objective_cpp` checks the same false contract and counterexample
under all three suffixes in each supported standard mode.

Linux runs the portable fixtures and, where the GNU Objective-C runtime is
installed, the programs. Apple ABI and runtime compatibility is validated only
in the macOS CI job: a Foundation program with ARC and without it, and a Swift
program calling verified C++L through an Objective-C++ bridge `cppl` compiles,
on macOS and on the iOS simulator, each compared with native compilation.
Elsewhere those tests are reported as skipped, never as passed; a Linux run is
no evidence of Apple ABI or runtime compatibility.

Contracts on Objective-C methods are unsupported. With no language
override, Clang reads `.m` and `.c` directly and refuses C++L in them. A unit read from
standard input is passed to Clang unread; an interface proven in one language
mode is refused in the other; a column in a diagnostic on a line whose macro
expansion changes its length may be off; `cppl-format` refuses `.mm` files, and
leaves exactly as written C++L that follows an unexpanded macro the file does
not define as something C++L reads past; the editor
extensions do not send Objective-C++ documents to the language server by
default, and its navigation, hover and completion read a document as C++, so
they answer nothing of its Objective-C. RFC 0032 CLI-021 to CLI-023 apply once
the memory safety profile admits Objective-C++ units, and nothing is claimed
for them yet.

---

# Proof erasure status

| Capability                       | Status        |
| -------------------------------- | ------------- |
| Proof erasure model              | `IMPLEMENTED` |
| Ghost erasure model              | `IMPLEMENTED` |
| Dependent argument erasure       | `IMPLEMENTED` |
| Erasure implementation           | `IMPLEMENTED` |
| Runtime-equivalence tests        | `IMPLEMENTED` |
| ABI-equivalence tests            | `IMPLEMENTED` |
| Scalar erasure certificate       | `IMPLEMENTED` |
| Formal erasure correctness proof | `IMPLEMENTED` |
| Erased shared headers            | `IMPLEMENTED` |

The [ERASE-005 proof](../formal/rocq/ErasureSemantics.v) starts from
preprocessed units with contextual roles resolved. The source reader
walks the syntax in order. `ErasureLayout.syntax_layout` and
`language_erasure` prove agreement with masking and replacing spans.
`erasure_correct` connects this erasure to the actual bytes in each
accepted M6 record. `observable_erasure` proves that every observation of
the complete ordered program is possible before erasure exactly when it
is possible after erasure, for the same C++ interpretation. This includes
observations of lifetime, exceptions and divergence.

The [trusted correspondence](TRUST.md) still includes preprocessing,
contextual recognition, ghost and template admissibility, faithful capture,
binding the recorded file to Clang's input and native execution. The
theorem does not prove that the frontend always classifies raw source
correctly or that Clang implements the chosen interpretation. M7 concerns
the native proof kernel.

The separate [scalar certificate](../tools/formal/REFINEMENT.md#checking-scalar-execution-after-erasure)
checks the recorded analysis AST, VIR and a separate AST of the emitted
C++ for the admitted integer and Boolean fragment, including calls and
pure helpers. Rocq proves that the three evaluators agree.

Erasure currently removes law and trusted-law declarations, proofs, contracts,
loop invariants and measures, ghost declarations whole, the `verified`, `pure`
and `unsafe` specifiers and the `unsafe` keyword of a block, which leaves the
block's braces; reduces a
claim that a path cannot occur to the empty statement its `;` leaves; and lowers
a refinement type declaration to the alias it means. The implementation checks a
strong property rather than asserting success: the runtime program must be the
analysed program with every proof-only span blanked, keeping only its newlines,
each runtime-bearing declaration replaced by the canonical C++ recomputed from
that declaration, and nothing else changed, with line numbering unchanged
(`TRUST.md` 29). The text Clang compiles is written only after that check, from
the text checked. Ordinary compilation runs this structural check.
M6 build replay additionally runs the extracted Rocq checker on both
records.

A preprocessor directive inside a C++L construct -- a `#pragma`, a `_Pragma`
operator's, a line marker after a long comment -- stays in the runtime program
where it stands, the validator refuses a runtime program that lost one, and the
analysed program is subject to it at the same point
(`tests/e2e/erasure_directives.sh`, `SPEC.md` `ERASE-017`). One inside an
expression or a statement C++L states is refused. `cppl-format` does not yet
keep a directive written inside a C++L declaration when it lays the declaration
out again, so the fixtures that hold one are excluded from the format check.

Erasure keeps every column as well as every line: a refinement's lowering is
padded to its declaration's length, a validation calls a validator whose name
fits where `validate<R>` was written, and the validator refuses a runtime
program in which code after a lowering moved; a refinement whose validator
cannot fit before code on its line is refused. The analysed program resumes
ordinary C++ after everything it generates at the line and column the program
has it at, so a position C++ observes, as a template argument included, is the
same in the program verified and the program run
(`tests/e2e/erasure_positions.sh`, `SPEC.md` `ERASE-018`). Columns are those of
the preprocessed text, which writes a run of whitespace between two tokens as
one; that is a known limitation for a unit using C++L (`COMPATIBILITY.md` 13).

The analysed text declares no Law where ordinary C++ can find it: each Law and
proof is projected into a formal namespace with a reserved name, which only
Laws and proofs look into (`SPEC.md` `LAW-008`). A Law that would otherwise be
the better overload, hide a function or satisfy a detection idiom changes
nothing the program verified, and a template is verified at the arguments the
program instantiates it at (`tests/e2e/erasure_equivalence.sh`,
`tests/negative/erasure.sh`). A Law is named only by an unqualified name in a
Law's or a proof's proposition, from the namespace it is declared in and every
namespace nested in that one, and from the namespace enclosing an unnamed or
inline one it is declared in; a qualified name such as `geo::area(x)` is
refused as naming nothing.

Nor does proof-only text instantiate what the program does not (`SPEC.md`
`ERASE-019`). A Law, a proof's statements, a contract or loop clause, a
refinement predicate, a ghost declaration, a claim or a case split that names,
calls or reads a template of the program's own, or a class with a member
template, or a standard template at one, or calls a function a template of the
program's shares a name with, is refused where it does so: a class template's
instantiation is kept for the rest of the unit, and a friend it defines changed
a detection idiom in the program verified alone. Standard templates, templates
of data alone and the program's own classes stay usable in all of them, and a
clause restates the parameters of a function it is defined with
(`tests/negative/proof_instantiation.sh`). A class of the program's own may
hold, as a base or a data member declared outside proof-only text, an implicit
specialization of a template of the program's: its definition completes that
specialization in the program run too, so only what the template defines on
demand is followed, and a template declaring besides data members initialized
by literals, member types and enumerations only member functions neither
virtual nor assignments and friends that are functions and no templates
completes nothing more where the class is used. Its arguments and the types it
holds its data members at are checked as any other use's, and a use naming the
specialization or a member of it is held to the rule as before
(`Checker::completed_specialization`). The rule is otherwise conservative: a
use of a specialization the program has already instantiated before it is
refused too.
The standard library is trusted not to change with where it is instantiated at
the program's types (`TRUST.md` `TCB-SOURCE-010`).

The validator checks the recognizer's spans against lexical tokens for
modifiers, Laws, proofs, contracts, loop clauses, ghost declarations and
standalone path claims. `unit_projection_test` varies the metadata and
projected bytes together, including a `verified` span widened over `static`.
It also checks an expression shortened inside nested parentheses and a
proof body extended past its matching brace. `e2e_abi_equivalence` calls
a function with a dependent parameter and result through an ordinary
function pointer, including an unchecked native call outside its contract.
The computed index and ghost local disappear in the native program.

Each construct family also has a C++L fixture and
its erasure written by hand, and the two must print the same and compile to
identical assembly at `-O0` and `-O2` in `c++17`, `c++20` and `c++23`
(`tests/e2e/erasure_equivalence.sh`). ABI equivalence is tested the same way for
a library whose interface uses refinements and contracts, and by linking an
ordinary C++ client, compiled by Clang alone, against it
(`tests/e2e/abi_equivalence.sh`). The runtime comparisons cover the
supported constructs on the host. A separate native client exercises 256
refined inputs, aligned returns, a callback and C linkage at both
optimization levels, with Microsoft x64 and the platform calling convention
on Linux x86-64. The assembly comparison for `abi_targets.cpp` also covers
Linux x86-64 and AArch64, Windows x64, and macOS x86-64 and arm64 in all
three standards. Cross-compilation supplies code comparisons only.
Platform runtime coverage remains a separate release criterion.

Units that use one another's
contracts through verification interfaces compile to exactly the code of their
erasures written by hand, and each links with the other's plain C++
(`tests/e2e/cross_tu.sh`): an interface is never compiled and reaches no object.

A header shared with native consumers is erased on request by
`cppl --cppl-emit-erased-header=<file> <header> [Clang options]` (RFC 0032
CLI-032, `SPEC.md` 44.1, TU-005 to TU-010). The erased header is the header
with each C++L construct's written text replaced by spaces, so every
declaration, linkage specification, macro, include, conditional directive and
comment stays on its line and column, and a header with no C++L comes out byte
for byte as it went in. The header is read as C++, Objective-C++, C and
Objective-C under the command's one configuration; a mode Clang cannot
preprocess it in is skipped with a warning, and C++ must read it. The erased
form is written only once each mode that read the header reads it as the
header with its C++L removed, with no construct or domain left, and Clang
accepts it in that mode. Refused with a diagnostic, and nothing written: a
construct a macro spells, a macro whose replacement holds C++L, a construct
partly in another file or around a line its reading skips, C++L on a line no
mode reads in the configuration, a line directive, a refinement type, a
validation, a case split, clauses on a function that is not `verified`, and an
erased form Clang refuses, as one still including a header that carries C++L.
`tests/e2e/erased_headers.sh` erases a header with C-linkage declarations,
macros, nested conditionals, includes and an Objective-C section in `c++17`,
`c++20` and `c++23`, compares the result with its reference byte for byte and
twice with itself, compiles it with plain Clang in all four languages, links C
and C++ callers with the object C++L wrote for its definitions and runs them,
and shows a C++L caller relying on the contracts only through the header with
C++L and the defining unit's verification interface: refused without the
interface, through the erased header, and with an interface of another
standard or of another configuration of the header's macros. Objective-C and
Objective-C++ readings are recognized in the Objective-C++ dialect, so a
contract right after an `@end` is erased. `tests/negative/erased_headers.sh` runs each refusal and each refused
command; `unit_header_erasure_test` holds the checks to hand-written readings.
Erasure uses one configuration (TU-008). If no language reads a branch
containing C++L, the command refuses the header. Each reading gets the unit
validator's token checks. An inner clause word supplied by a macro is refused
even if the first and last tokens are written directly. The scanner joins
continued directives, recognizes `%:` and checks replacement lists and line
directives after splicing. The native test generates C declarations from
Clang's AST of the emitted header and uses them alone to compile, link and
run a client of both scalar and typedef-based functions (TU-007). Third-party
binding generators have no separate compatibility guarantee.

C++L's intended mature pipeline is:

```text
verified C++L
    ↓
proof erasure
    ↓
ordinary C++
    ↓
Clang / LLVM
```

---

# Runtime status

C++L does not intend to introduce a mandatory theorem runtime.

| Runtime feature                  | Status        |
| -------------------------------- | ------------- |
| Dedicated proof VM               | `NOT PLANNED` |
| Runtime theorem checker          | `NOT PLANNED` |
| Mandatory C++L garbage collector | `NOT PLANNED` |
| Mandatory alternate runtime      | `NOT PLANNED` |
| Runtime refinement validation    | `IMPLEMENTED` |
| Ordinary C++ execution           | `IMPLEMENTED` |
| Clang/LLVM native output         | `IMPLEMENTED` |

On the Linux x86_64 profile, `conformance_ordinary_cpp` exercises ordinary
sources and `e2e_abi_equivalence` and `e2e_erasure_equivalence` compare
the native output with ordinary C++ (ERASE-005, ERASE-006).
`e2e_sequenced_calls` links the emitted object with Clang and separately
compiles the erased source at `-O2`. Both executables run the same checks
in C++17, C++20 and C++23. Its negative twin checks that a failed
verification leaves no executable.

Runtime refinement validation is ordinary C++ and nothing else. A condition the
program writes is kept byte for byte, and a crossing it selects is proven, not
checked. A validation expression the program writes lowers to a call of a
validator its refinement's declaration lowers to, in the same translation unit,
and is kept; no library, runtime support or check the program did not request
is added (`SPEC.md` RUNTIMECHECK-001, RUNTIMECHECK-009, RUNTIMECHECK-021,
ERASE-012, ERASE-013). Which claims rest on a validation is reported (Refinement
status).

---

# Automation status

| Capability                       | Status        |
| -------------------------------- | ------------- |
| Definitional-equality strategy   | `IMPLEMENTED` |
| Automatic Law proofs             | `IMPLEMENTED` |
| Simplification                   | `IMPLEMENTED` |
| Rewriting                        | `IMPLEMENTED` |
| Arithmetic automation            | `IMPLEMENTED` |
| Contradiction solving            | `IMPLEMENTED` |
| Induction tactic                 | `IMPLEMENTED` |
| cvc5 integration                 | `NOT STARTED` |
| Z3 integration                   | `NOT STARTED` |
| Proof certificates               | `IMPLEMENTED` |
| Independent certificate checking | `IMPLEMENTED` |
| Counterexample extraction        | `IMPLEMENTED` |

Automation must not weaken the meaning of `PROVEN`. A Law ending in
`;` can be closed by checked automation (PROOF-002). The current grammar
has no separate `proof auto` statement.

Witness search in `compiler/automation/src/witnesses.cpp` can combine
linked equations, repeated sums, integer conversions and a quotient
and remainder of the same dividend. It drops an intervening binder
only after checking independence. These steps propose candidates.
The kernel checks the original instance with all membership and
definedness conditions. `e2e_existential` combines this search with
sequence lengths, induction over a set prefix and a function invariant.
A loop with a quantified invariant passes the result of a recursive
function to another call at the same dependent signature. The caller
compares the final reference value with its entry snapshot. The negative
case checks that a witness about the loop head cannot replace that snapshot.

Automatic induction searches unsigned and `@N` goals under universal
binders, conjunctions, either side of a disjunction, instantiated
existential bodies and conclusions of implications (INDUCT-001,
INDUCT-005, PROOFSRC-004). The search is bounded.
The kernel checks the chosen alternative, including the base and step.
Failure to find evidence leaves the goal unresolved. `unit_arithmetic_test`
replays candidates against the original and weakened premises.
`e2e_induction`, `negative_induction` and `kernel_induction_test` cover
the two domains, nested alternatives, missing cases and invalid guards.

Proof certificates and independent checking cover the current kernel
proof terms, including arithmetic certificates. Every successful strategy
submits its candidate to the kernel. A separate process can replay the
canonical document without automation or a compiler frontend. The checks
include the bounds, statement and assumption handling described under
[Proof system status](#proof-system-status). Source completeness and
authenticity are outside this verdict (TCB-RECHECK-004).

The definitional strategy proposes reflexivity after kernel normalization.
Simplification uses the same normal forms and rewrites with proven
equalities. If rewriting in the supplied order fails, a second pass can
expand a variable introduced on either side of an equation. Each reversal
has its own symmetry proof, followed by equality elimination for the
substitution. Both passes share the expansion budget. No new equality
or trust rule is needed (EQ-002 to EQ-007, PROOF-002, TCB-PRODUCER-001).
`unit_arithmetic_test` varies the orientation of all three equations and
the order of projections onto structured values. `e2e_rewritten_proof`
covers wraparound, scoped variables, rejected cycles and native execution.
These strategies run during proof search and add no surface syntax.

Arithmetic automation proposes evidence for contracts and Laws. Linear
steps use Fourier-Motzkin certificates checked against constraints the
kernel states. Products, quotients, modular equalities, shifts and bitwise
bounds combine those steps with ordinary kernel proofs. For example, the
search compares two unsigned quotients with the same positive divisor
when their dividends are positive constants at most half the unsigned
maximum. It splits the divisor into intervals and uses quotient
reconstruction and product order to exclude the reversed strict inequality.
The search is bounded. An exhausted budget leaves the obligation unresolved
unless another checked proof succeeds. No external solver is trusted.

Contradiction solving uses the same checked arithmetic and logical
evidence. The search for a written contradiction is always about
`False` under the current premises. An omitted case contributes its
discriminator and a runtime claim contributes the facts of its path.
Automation cannot replace the named evidence or discharge either claim
by proving the surrounding goal (CASE-012 to CASE-016, VERIFIED-045).

The elimination substitutes each equality a system states for one of its
unknowns before it combines every row that bounds an unknown from above with
every row that bounds it from below. Combining every pair multiplies the rows
at each step, and three equalities among four bounded unknowns already passed
the search's bound on rows that way, so a claim that followed from them stayed
unresolved; a substitution is the same projection and leaves no more rows than
it was given. Where a substitution would leave the core's integers, or the rows
still outgrow the bound, every pair is combined as before. The search stays
untrusted and the kernel checks each certificate it finds; there is no kernel
change (`e2e_linear_equalities`, `negative_linear_equalities`,
`unit_refutation_test`). This moved the verification semantics, at 1.2.0, to
`cppl-verification-13`.

A comparison of two machine integers wraps their difference, so a premise that
two differ is a disjunction over that wrap, and the search splits disjunctions
in the order the system states them, reaching the wraps last: one such premise
per `switch` label the path does not take passed its bound on nodes. Where the
search refutes nothing, it searches again pinning first each wrap that the rows
naming it alone, and each row's bound given theirs, leave a single integer; the
rows refute every other value, so a pin adds no case. A system refuted before
is refuted exactly as before, and the kernel checks each certificate
(`unit_refutation_test`, `e2e_settled_refutation`;
`compiler/refutation/src/refute.cpp`).

The search also rounds over the integers
(`compiler/refutation/src/integer_rounding.cpp`). A row whose unknowns'
coefficients share a factor `g >= 2` that its constant does not, `g·f + c <=
0`, bounds `f` by `floor(-c / g)` over the integers, which the rationals do not
say; rows are first derived by substituting each equality for an unknown of
coefficient 1, which is exact over the integers. Where such bounds refute the
standing constraints, each is taken as an `IntegerSplit` whose other case
contradicts the row it rounds, so a remainder by 4 of a multiple of 400 is 0
and a nonzero multiple of ten divided by ten is not 0. A search makes a bounded
number of these passes. Automation establishes the premise of an implication
in scope without case analyses on comparisons, and leaves them to the case
split on that premise's comparison around the goal: a loop invariant guarded
by where the loop stands, `(i == first -> v == 0) && (i > first -> 0 <= v <=
cap)`, is then used, where proving each guard alone had spent the analyses the
split needed. No kernel change (`e2e_integer_divisibility`,
`negative_integer_divisibility`, `unit_refutation_test`).
Of the implications in scope, automation takes first those whose premise
arithmetic settles as the path stands, so a loop invariant or postcondition
stating one case per step count under a guard reaches its own case before the
bound on implied premises is spent on the others. Before a goal is split into
its conjuncts, a fact reached through four or more eliminations is supposed
once as a premise by a cut the kernel checks, and arithmetic tries first the
facts connected to the goal by a variable or a member, so each case's evidence
cites its facts by hypothesis (`e2e_guarded_cases`, `negative_guarded_cases`).
A table of implications premised on the values of one term is also taken
where the goal bounds the term rather than mentioning what a case concludes,
so a count bounded only by its last case, whose conclusion contradicts the
path, is kept within its cases; and where the cases are the conclusion of an
implication whose premise is in scope as stated, `m != 0 -> (cases)`, that
conclusion is supposed and taken apart first (`e2e_trailing_zeros`,
`negative_trailing_zeros`).

Bounded products of unknowns are `IMPLEMENTED` (ARITH-003, ARITH-006). The linear
translation reads `x * y` as a value of its type unrelated to `x` and `y`
(`KERNEL.md` 12), so automation proves lemmas relating them and the kernel
checks each lemma when it is built and every use of it
(`compiler/automation/src/nonlinear.cpp`, `nonlinear_lemmas.cpp`): monotonicity
of a product over a bounded range, by unsigned induction on the factor; from it
the bounds of a product of two ranges and the four McCormick inequalities, the
bounds of a square by a split on its sign, and the order of two products with a
common factor of known sign. For a nonpositive common factor, automation
reverses the order by negating both factors in each product. It requires the
negated ranges to fit and the kernel checks the resulting lemma. A signed
product's representability is
rewritten, by equalities proven from the operands' ranges, to the product of
the operands converted through the narrowest types holding those ranges, which
the kernel's representability rule decides. Each range is guessed by bound
propagation over the facts and kept only where a linear step proves it. Bounded:
products of at most four factors, six products and four orderings per goal,
factors bounded by constants at machine types, and lemmas whose every product
fits the type. Where the rounded ranges are too wide, as for two `int` factors
within `[-46340, 46340]`, cases on the sign of each factor bound the product by
the corners of its ranges (`e2e_nonlinear_arithmetic`,
`negative_nonlinear_arithmetic`, `unit_nonlinear_arithmetic_test`). This moved the verification semantics to
`cppl-verification-12`.

Bounds through a quotient by an unknown divisor are `IMPLEMENTED`, on the
kernel's rule 19 (RFC 0033, `KERNEL.md` 11). The ten rows proved in
`formal/rocq/IntFacts.v` include product bounds for signed and unsigned
machine integers. The product of a quotient and its divisor fits unless
the signed dividend is the least value and the divisor is -1. A factor
between zero and another keeps a product within the type. The quotient
moves toward zero as a positive divisor grows, including at `@Z` and `@N`.
A separate attempt reconstructs the dividend from the quotient and
remainder using wrapping operations. Source operations still owe their
own definedness checks (`e2e_unsigned_quotients`, `negative_unsigned_quotients`).
`compiler/automation/src/quotients.cpp` instantiates them at the quotients a
goal and its facts mention, each premise a linear step: a product guarded by
`a <= INT64_MAX / b`, `b < INT64_MIN / a` or their mirror images in each sign
case is shown within `int64`, as are a quotient times a factor between zero and
its divisor, and `x / d + 1` and `x / d - 1` where `d >= 2`, by cases on the
sign of `x` where it is unknown. Two quotients of one dividend by unknown
divisors of known order are ordered by the dividend's sign. The search also
uses positive literal divisors that occur only in the conclusion. For example,
`d >= 7u` establishes `x / d <= x / 5u` for unsigned operands. The
`ordered_arithmetic.cpp` fixtures check both orderings, including false
claims with weaker sign or divisor premises (ARITH-007).
`compiler/automation/src/tables.cpp` takes cases
on `x <= c` for each value `c` a table of implications in scope, `(x == c) ->
P`, is premised on, such as a loop invariant stating `power` for each step,
using each implication where a linear step proves its premise; tables of 2 to
32 values, 32 analyses a proof search, each begun only for a goal that
mentions what the table's conclusions mention. Before its cases, an analysis
supposes each side of every conjunction in scope on its own, and arithmetic
cites a fact by such a hypothesis rather than through the conjunctions above
it, which keeps the evidence of a 19-row table at about 6 MB rather than past
what `cppl-recheck` reads. A use of an implication whose premise is not proven
gives back the case and selection splits it spent. The search considers
at most six quotients per goal. Where no table of values is in scope, one whose
premises compare a term with literals in any way, `(x < 10 -> r == 1) && (x >=
10 && x < 20 -> r == 2) && (x >= 20 -> r == 3)`, is taken cases on at the
values where they change. Implications whose premises `&&` and `||` connect, as
`lo <= x && x < hi -> r == 1` with `lo` and `hi` unknown, are used by deciding
each part, at most four parts an analysis and eight analyses a proof search
(`e2e_ranged_cases`, `negative_ranged_cases`, `unit_table_cases_test`;
`e2e_quotient_bounds`, `negative_quotient_bounds`, `kernel_int_facts_test`).
This leaves the verification semantics at `cppl-verification-13`.

Bounds of `&`, `|` and `^` of two unknowns are `PROTOTYPE` too, with no kernel
change. The core states `x & y` as the sum of `2^i` times the product of the
two operands' bits `i`, which the linear translation reads as unknowns
unrelated to `x` and `y`. The automation builds closed lemmas, `forall a b`,
for the unsigned type and the bound on its set bits. Each thread keeps
up to four lemmas. Two comparisons of the same expression can share
one lemma in a conjunction. The kernel checks each lemma when it is
built and again inside every proof that uses it
(`compiler/automation/src/bit_bounds.cpp`). It rests on an invariant of a block
of bit positions: the sum of the products is at most the sum of each operand's
bits, and those sums are within the block's capacity. That invariant holds of
one position by the McCormick inequalities of two bits, and of two adjacent
blocks merged as the core sums them, each block's sum of an operand's bits
stated by quotients of the operand, so that the kernel reads two blocks joined
as the same polynomial as the block they make. Each lemma used at many
positions, and each conjunction a lemma's steps draw on, is supposed once by a
cut, and a goal supposes the lemma and the path's facts once each, so that no
evidence is copied into every step that uses it. A
claim about a shift by an unknown count takes cases on the count from the root
of its selection, under `kMaxCountSplits`, apart from `kMaxCaseSplits`
(`compiler/automation/src/selections.cpp`). A goal that concludes with a
selection and that this search leaves unproven is searched again taking first,
outermost first, each selection whose condition holds none and one of whose
cases linear arithmetic over the premises refutes, keeping the other, so that a
premise deciding an outer bound is not reached only after every choice nested
inside it has been split; where none is decided, the outermost selection is
taken cases on whole. Its refutations and splits are bounded by
`kMaxDecisions`, and a goal proven before is proven exactly as before
(`compiler/automation/src/decided_cases.cpp`). That pass also tries only an
implication in scope concluding that two terms the goal names are equal, as a
callee's `a == 1 || a == 4 -> result == 50` where the goal relates the result
to 50, so that none is tried in proving an implication's premise about `a` and
the attempts on implications stay within their bound, and takes a disjunction of distinct values of one machine term apart by
cases on each value in turn, in either association: `(a == 1 || a == 4) || a ==
7` is proven as `a == 1 || (a == 4 || a == 7)` and the goal from it by
disjunction elimination, each side tried by arithmetic alone before its case,
so that the search is linear in the sides
(`compiler/automation/src/disjunctions.cpp`, `e2e_called_implications`).

Counterexample extraction implements bounded search (CEX-001, CEX-002).
For a failed obligation with at most 32 integer and floating variables,
the search tries for each the
values 0, 1, 2, -1, -2, the type's minimum and maximum and their neighbours, and
every literal of the goal and its neighbours, at most 50,000 combinations. Where
none refutes the goal, and for every other goal, it searches through what the
premises and the conclusion read: a variable, a member of an object or an
element of an array is given a value only where one of them needs it. An
equation gives its own value, two objects supposed equal are read as one, a
premise that fails ends the choice, and the values tried first are those the
refuter's integer assignment gives the linear premises together with the
negation of the conclusion, which is how premises that meet only away from every
edge are met. A nested quantifier over integers is evaluated at every value its
own premises leave where those are at most 64. Otherwise it is evaluated at a few
values and at one value of each region between the points its body compares with, at
most 64 points, where the body cannot differ inside a region; where regions do not cover
the range, the values tried may refute a universal or show an existential and nothing else.
A sequence, a set or a map is given a size and the few keys the goal reads, as in
`size(s) = 1, at(s, 0) = 0`, and the report adds `where no set or map holds another key`.
Every operation
is evaluated with the kernel's normalization, three-valued, and values are
reported only where each premise is true and the conclusion definitely false:
`counterexample: the goal is false when x = 2147483647, y = 1`
(`compiler/automation/src/counterexample.cpp`, `model.cpp`). Each value is named
as the source names it: a parameter, a member (`l.high`), what a call returned
(`counted(limit)`), or a variable a loop changes, as it is at the loop's head
(`i at line 9`). A value the compiler has no name for is `binder` and its number
(`e2e_counterexamples`, `negative_counterexamples`). It is a diagnostic
and never evidence, and it changes no verdict (`TRUST.md` §6). The search
can choose records and arrays for quantified variables and use object and
floating keys. It also tries values near an integer square root, a product
limit and the endpoints of a truncating quotient interval. Every candidate
is checked against the original operations, including wraparound
(`unit_counterexample_test`, `negative_counterexamples`). This search is
incomplete. It can miss assignments outside the sampled values or where
the model cannot decide the premises or the conclusion.

For a fact inside a conjunction, each elimination in its proof restates
the conjunction selected at that level. The search and the obligation
generator now build those steps on demand (`compiler/automation/src/scope.cpp`
and `compiler/obligations/src/available.cpp`). The kernel checks the resulting
proof.

---

# AI integration status

| Capability                   | Status        |
| ---------------------------- | ------------- |
| AI-oriented proof workflow   | `SPECIFIED`   |
| Structured proof goals       | `IMPLEMENTED` |
| Machine-readable diagnostics | `IMPLEMENTED` |
| Counterexample feedback      | `IMPLEMENTED` |
| AI patch loop                | `NOT STARTED` |
| AI-generated proof checking  | `SPECIFIED`   |
| AI as trusted authority      | `NOT PLANNED` |

AI output must always be independently verified. Each failed obligation's
diagnostic states its goal, the kernel's reason for rejecting the evidence, the
obligation's content-derived id and its status, and `cppl-lsp` publishes them as
structured LSP diagnostics; the trust report has a JSON form
(`--cppl-emit-trust-report=<file>`, `trust_report.cpp`), and `cppl check`,
`cppl prove` and `cppl explain` print their results as JSON with `--cppl-json`.

A failed obligation also states its goal a second time, as its author would
write it: one note `assuming: ...` for each fact that may be used, and one note
`to prove: ...` for the claim (`compiler/obligations/src/readable.cpp`,
`unit_readable_goal_test`). The exact form the kernel checks stays beside it as
`goal: ...`. A diagnostic lists the last twelve facts and says how many it left
out; `cppl explain` lists them all. The JSON document holds both forms, the source one
as `assumptions` and `to_prove`. CLI JSON and LSP diagnostics also carry
the full obligation digest, subject, origin, typed binders and offered
trusted laws. This includes a written proof the kernel rejects during
lowering. A failure before a goal exists has only the applicable
diagnostic fields. `negative_counterexamples`, `negative_diagnostic_categories`,
`unit_counterexample_test` and `lsp_background_test` check these records.

Counterexample feedback distinguishes `found`, `none_found` and `not_run`.
A counterexample the search finds appears as a `counterexample: ...` note on the
failed obligation's diagnostic, a line of `cppl explain` and of editor hover,
and in JSON a list that gives each variable's name, type and value. The
model records when no set or map can hold additional keys. All three
search outcomes preserve the kernel verdict. The nonlinear cases in
`negative_counterexamples` check five failures and their values in one
unit, including an overflow in the body of a verified function.

---

# Developer tooling status

| Tool                                 | Status        |
| ------------------------------------ | ------------- |
| Clang-compatible driver              | `PROTOTYPE`   |
| `cppl build`                         | `PROTOTYPE`   |
| `cppl check`                         | `PROTOTYPE`   |
| `cppl prove`                         | `PROTOTYPE`   |
| `cppl explain`                       | `PROTOTYPE`   |
| `cppl trust-report`                  | `IMPLEMENTED` |
| LSP: sync and diagnostics            | `IMPLEMENTED` |
| LSP/CLI: canonical clause formatting | `PROTOTYPE`   |
| LSP: case completion and hover       | `PROTOTYPE`   |
| LSP: C++ and C++L completion         | `PROTOTYPE`   |
| LSP: signature help                  | `PROTOTYPE`   |
| LSP: hover over C++ and C++L names   | `PROTOTYPE`   |
| LSP: verification status in editors  | `PROTOTYPE`   |
| LSP: code actions                    | `PROTOTYPE`   |
| LSP: semantic tokens (all names)     | `PROTOTYPE`   |
| LSP: definition and declaration      | `PROTOTYPE`   |
| LSP: references and highlights       | `PROTOTYPE`   |
| LSP: document outline                | `PROTOTYPE`   |
| LSP: folding and selection ranges    | `PROTOTYPE`   |
| LSP: build flags (compile_commands)  | `PROTOTYPE`   |
| LSP: imported verification interfaces | `PROTOTYPE`  |
| LSP: inlay hints                     | `PROTOTYPE`   |
| LSP: background compiles, cancel     | `PROTOTYPE`   |
| LSP: workspace index and symbols     | `PROTOTYPE`   |
| LSP: rename                          | `PROTOTYPE`   |
| IDE proof goals                      | `PROTOTYPE`   |
| Proof navigation                     | `PROTOTYPE`   |
| Counterexample UI                    | `PROTOTYPE`   |
| Structured diagnostics               | `IMPLEMENTED` |
| Installed package and archive        | `PARTIAL`     |

`cmake --install` installs `cppl`, `cppl-lsp` and `cppl-format`, relocatable
and naming no file of the source or build tree; the canonical formatting style
is built into the formatter. An installation uses the LLVM it was built against,
found by the paths recorded at build time (`docs/INSTALL.md`). The release
archive holds exactly the install, with its SHA-256 beside it.
`integration_installed_package` installs to a fresh prefix, moves it, and from
an environment with nothing but a minimal `PATH` prints the release record,
compiles ordinary C++ and verified C++L, has a false Law refused, formats a
file and drives `cppl-lsp` through `initialize`, a refused document,
`shutdown` and `exit`. It is `PARTIAL` because only Linux x86_64 with LLVM 22
has been installed and tested; no archive is produced for another platform.

The driver is Clang-compatible: `cppl` takes the arguments `clang++` takes. A
first argument of `build`, `check`, `prove`, `explain` or `trust-report`, and only the
first, names a command (`DEVELOPER_GUIDE.md` 18.4); every other first argument is
Clang's, so `cppl file.cpp -o out` compiles exactly as before. `cppl build` is
that compile. `cppl check`, `cppl prove`, `cppl explain` and `cppl trust-report` run the same
pipeline with Clang told `-fsyntax-only`, keep every other flag, drop each
option that names an output (`-o`, `-c`, `-MD`, `-MF`, ...), refuse an option of
C++L's that writes a file, and verify every translation unit given even after
one fails. `prove` adds a line per obligation: where it is, its status, its
claim, its id, and the strategy and trusted grounds that decided it or why it
is not proven, and then a count by status. The lines stand under the law, proof or
contract they belong to, and a contract says what became of it, such as `UNRESOLVED, 2 of 3
obligations proven`. Where something was refused that is no obligation, the report ends with
`not complete:`, since it then leaves something out. `explain` prints, for each
obligation that is not proven, or for the one `--cppl-obligation=<id>` names,
its claim, the variables it quantifies over, its hypotheses, the goal they must
establish, its context lines, why it is not proven and any counterexample. These
four are `PROTOTYPE` because the driver is. `explain` gives the goal twice: in
the words of the source, as `assuming:` and `to prove:` lines, and in
the kernel's form as `kernel goal:`, where a variable is its position `#k` and "for all:" lists
the name it stands for (`e2e_cli_commands`). It also walks a law's written proof: before each
statement it shows what is given and what is left to prove, with each arm of a split as a goal
of its own, and says which statement was refused or which goal no statement was written for. A
statement `closes the goal` only in a proof the kernel accepted. At most 2000 goals of one
proof are shown, and the report says when there were more (`e2e_explain_proofs`).
`check`, `prove` and `explain` print JSON
with `--cppl-json` (`negative_counterexamples`): the claims with their obligations, the goal in
both forms, the states of each proof, the counterexample, and `complete`, which is false
where the text says `not complete:`.
`cppl trust-report` prints the text `--cppl-trust-report` prints beside a compile or, with
`--cppl-json`, the JSON document of `--cppl-emit-trust-report=<file>`. It prints a report only
when every file given verifies and Clang accepts it, and otherwise fails and says that there is
none (`e2e_cli_commands`). The report counts partial-
correctness contracts and loop-invariant obligations separately, lists every
proven claim with the content identity of what it states, apart by whether it
rests on trusted laws and, if so, with each law it rests on, and lists every
trusted law with its identity and the ones nothing rests on.
`--cppl-emit-trust-report=<file>` writes the same report as a JSON document
(`DEVELOPER_GUIDE.md` 12.2). Both include checked evidence hashes (`TRUST.md` 36.2).

`cppl-lsp` implements `initialize`, `shutdown`, `exit`, incrementally synced
`textDocument/didOpen`, `didChange` and `didClose`, and
`textDocument/publishDiagnostics`. Diagnostics come from the ordinary compile
pipeline over the live buffer (`driver::compile_buffer`), so the server has no
decomposition, exhaustiveness or verification engine of its own; a structural
linter adds contextual C++L checks over the same recognized syntax rather than
re-recognizing it. The buffer compile names the buffer by the document's own
path, so a diagnostic is shown where it was written, at the column its author
wrote it at, and one located in an included header is shown on the document's
`#include` that brought the header in, with the header's location as related
information. Compiles run in the background, a change's once typing pauses for
300 ms, so requests are answered while one runs. Each edit clears the
previous verification result. Only the latest request for the open document
can publish diagnostics, even after reopening identical text. A client
advertising version support receives the matching document version.
Malformed change batches are discarded as a whole. These cases are
covered by `lsp_document_test`, `lsp_server_test`, `lsp_transport_test`
and `lsp_background_test`. A request withdrawn while it waits its turn is answered as
cancelled, each compile is reported as work in progress to a client that shows
it, and after a compile the client is asked to fetch its code lenses and
semantic tokens again. Each document is compiled, and read by its editor unit,
with the
flags its build gives it in the nearest `compile_commands.json`, followed by
the server's `--clang-arg` flags, and with the verification interfaces that
entry imports, checked as the CLI checks them. A quoted `#include` is looked for beside the
document. Transport is separate from analysis, and the library is tested
without an editor. The server also advertises
`documentFormattingProvider`, `documentRangeFormattingProvider` and
`documentOnTypeFormattingProvider`, backed by one shared `compiler/formatter`
engine that also backs the standalone `cppl-format` CLI: `expects`, `ensures`,
`invariant` and `proves` clauses are relocated onto their own canonically
indented line, ordinary C++ layout is delegated to `clang-format`, and a
`check_style` pass reuses the same clause-placement rule to add style warnings
to `publishDiagnostics`. `codeActionProvider` serves the same engine's syntax
migrations as quick fixes where their edits land, and canonical formatting as
`source.fixAll.cppl`, computed only when asked for rather than as the cursor
moves. A split missing arms is offered them as a quick fix, from the coverage the
compiler's case engine recorded for the current text. Completion and hover count
an arm the engine matched to a state, alias or not, while that arm is written.

Every diagnostic carries a category, which the CLI prints in brackets and the
editor shows as the diagnostic's code. Only Clang's own diagnostics are
`cpp-semantic`. The Clang bridge gives each refusal of its own a category too:
C++ that Clang accepted and that lies outside the modeled fragment, such as an
ordinary function returning a refined value, refined storage built outside a
verified body, a refinement written as a template argument or proof-only text
that may instantiate a template (`ERASE-019`), is `unsupported-semantics`; a
refinement whose application it could not resolve is `elaboration`; and a
failure of libclang's own queries is `internal`
(`negative/diagnostic_categories.sh`).

`completionProvider` and `hoverProvider` are advertised and serve C++L's own
syntax: inside a `cases`/`decompose` arm block, completion offers each state
the subject's provider lists that the statement has no arm for yet — the
residual state included, since it is a real semantic state and not a catch-all
— and each item inserts an arm carrying the provider's own binder names. Hover
names the subject's resolved representation, its provider, and the full
partition with written arms marked; an omitted case is marked as claimed
impossible, not as proven. Both read the states the compiler's case
engine recorded while elaborating the buffer (`elaboration::SubjectStates`),
so the server still has no decomposition or exhaustiveness engine of its own;
where the compiler has not confirmed a subject's states, they offer nothing
rather than guess. Elaboration runs on publish rather than per keystroke, so
offered labels may lag the buffer by one edit. A case split in a verified body
is served the same way, from the states the compiler recorded while elaborating
the body.

Outside a case block, completion offers what Clang would accept at the position,
matched against what has been typed and ranked by Clang's own priority, with a
call's parameters as snippet placeholders for a client that takes snippets, and
never a name the projection generated. C++L's own words are offered as snippets
where the compiler's recognizer says they may be written: declarations at
namespace scope, proof statements at a statement's start, the assumptions in
scope, trusted Laws and proofs a statement can name after `exact`, `apply`,
`rewrite` or `contradiction`, and the clauses a declaration may still take.
The recognizer reads text still being written through its draft mode, which
keeps a Law or a proof not yet written whole and reads past a statement it
cannot read; the server reads no C++L grammar of its own. A draft has no
authority (ARCH-LSP-007): nothing only a draft keeps is offered as evidence,
and elaboration refuses a syntax that holds any of it.

`signatureHelpProvider` shows, while a call's arguments are written, every
declaration Clang says the call could resolve to, with the argument being
written marked.

`documentSymbolProvider` outlines the document: every declaration Clang finds
whose name the document writes outside a function body, nested as declared,
with each Law, proof and refinement type the compiler's recognizer finds placed
among them where it is written. A declaration the projection generated is never
in it. A client that cannot nest an outline gets a flat list naming each
entry's container.

`foldingRangeProvider` folds what Clang parsed:

- each body between its braces;
- each run of `#include`s, as imports;
- each branch of a conditional directive, as a region, paired from the
  directives Clang lexed.

It also folds each C++L proof body, arm block, arm body, bodiless Law and
refinement type that the recognizer found, and each comment block or run of
whole-line comments that the frontend's lexer passed over.

`inlayHintProvider` labels each argument with the name of its parameter and
each variable declared `auto` with its deduced type, from Clang, where the text
was written. An argument that already spells the name, a default argument, an
overloaded operator's operands and a call a macro's body writes get none.

`selectionRangeProvider` grows a selection from the token under the cursor. It
goes through each construct Clang parsed and each C++L span the recognizer
recorded: clause, statement, arm, body, declaration. The server reads no
structure from the text itself.

Outside a case block, hover describes any name. For C++ it shows what Clang
reports: the declaration's kind and qualified name, the declaration without a
body, a variable's type, a constant's value where Clang evaluates it, a type's
size and alignment, the declaration's comment, and the file it is declared in.
For a name that stands for a C++L declaration -- a Law, a proof, a refinement
type, a verified function, a name `assume` binds -- it shows the declaration as
written rather than what the projection generated for it. `result` and `self`
are explained, not shown as the generated parameters they are to Clang.

`codeLensProvider` states, over each Law, proof and verified function the
document writes, what became of its obligations in the last compile, and hover
over any of them lists each obligation's status, goal, trusted premises and
evidence, or why it is not proven. The compile copies these out of the
verdicts after the kernel has decided (`driver::ObligationRecord`), so an
editor says `PROVEN` only where the trust report would. It also names, beside a
PROVEN verdict, everything the report says the claim rests on, wherever that
arrives from. That means its trusted laws, the imported contracts, the library
models, the unsafe blocks and the runtime validations, including those that
come through a proof it uses or a verified function it calls (`TRUST.md` 36.3).
A verdict is shown only for the buffer version it was computed for. Hover states a goal in
the words of the source, and for a trusted law about memory, which has no goal, the accesses
it admits. Hover over the keyword of a proof statement shows the proof's state there: the
facts that stand, the goal, and the goals the statement leaves, as `cppl explain` does
(`lsp_proof_state_test`). A proof cannot be edited through its state, hover does not say
what a pointer may access or a function may write at a place, and C++L written through a
macro gets neither navigation nor hover. A counterexample, when the bounded
search finds one (Automation status, Counterexample extraction), is shown in
hover as `Counterexample:` beside the verdict, and as related information of
the diagnostic. It is the only counterexample UI: there is no view of the
instance evaluated, and nothing is shown where the search finds none. The row
Counterexample UI is `PROTOTYPE`.

`semanticTokensProvider` colors every name by what it names, for a whole document, a range
of it, or as what changed since the client's last answer (`lsp_semantic_tokens_test`,
`lsp_transport_test`).

- **C++ names come from Clang.** The types are namespace, type, class, struct,
  enum, type parameter, parameter, variable, field, enumerator, function,
  method and macro. The modifiers are declaration, readonly, static member,
  deprecated and system-header.
- **C++L comes from the recognizer.** Every C++L word is a keyword. The names of
  Laws, proofs and refinement types are declared, and so is each name `assume`
  binds. The names proof statements use are colored as the compile resolved
  them.

Positions are the ones recorded in the buffer as written, and a name inside a
Law's proposition is where the Law writes it. This includes the proof
statements the editors' TextMate grammar cannot tell from C++ declarations,
such as `exact h;` and `contradiction name;`. A `contradiction` statement in a
verified body is reported only when the compile
of the whole unit, headers included, also recognized claims, since a header
that names `contradiction` makes the statement ordinary C++ (WORD-002). A case
split in a verified body, with the keywords of its arms, is reported on the same
terms, when the compile of the whole unit recognized splits (WORD-012).

`definitionProvider`, `declarationProvider`, `typeDefinitionProvider` and
`implementationProvider` are answered by Clang, through libclang, over an
editor unit per document: the analysis projection the compiler makes, made from
the buffer as written so that its `#include`s stay directives, kept with a
precompiled preamble and reparsed after an edit. A header that holds C++L, and
every other open buffer, is read as its projection. The projection records
where it kept written text in place and where it copied written text into a
declaration it generated, so a name inside a Law's proposition, a Law's
parameter, a parameter named in a contract, a Law named by a proof's `proves`
clause and a refinement type all lead to what was written; a position Clang
reports in generated text that stands for nothing written is not shown.

A name a proof statement uses (`exact p;`, `apply p;`, `rewrite h;`,
`contradiction e;`, the evidence of an omitted case) is not C++. Elaboration
records what it resolved each one to, a proof, a trusted Law or an `assume`
binding, and where that is declared (`elaboration::ResolvedName`), as a
byproduct nothing in the compiler reads; the server navigates and lists
references from those records, and only where the buffer still spells the name
where it was recorded.

`referencesProvider` and `documentHighlightProvider` are answered from the same
units: every open document's unit reports where a name, identified by Clang's
USR, is written in it and in the headers it includes, and a parameter the
projection repeats in several generated declarations counts as the one the
author wrote. Highlights mark declarations, reads and writes.

A workspace index (`lsp::WorkspaceIndex`) reads every other file of the folders
the client opened, and each file a compilation database there lists. It reads
each as an open document of it would be read, several at once at a lower
priority than the editor's requests: by Clang through its projection with its
build's flags, and by the compile as far as elaboration. Files edited, added or removed on disk are read again within 2
seconds. References reach those files, and `workspace/symbol` lists every
declaration an outline would show in the open documents and the index. An open
document always answers as the editor holds it (ARCH-LSP-009), and each pass
that reads files is reported as progress.

Rename (`textDocument/prepareRename`, `textDocument/rename`) rewrites every
place references finds, declarations and a class's constructors and destructor
included, whole or not at all. It refuses, with the reason, a new name that is
no C++ identifier or is a keyword, a place in a file neither open nor indexed,
a place that no longer spells the name, a use a macro's body spells, a C++L
word written inside C++L, and any edit after which the recognizer reads a
file's C++L differently (ARCH-LSP-010). It also refuses a new name that changes what some
name means. Clang reads each file the rename edits before and after: there must be no new
error, and two places must name one thing after exactly when they did before. A name a proof
already uses, and a Law's or proof's name the file already has, refuse it too
(`lsp_rename_test`). Only the files a rename edits are read again, so a file that merely
includes one of them is left to its next compile.

---

# Standard library verification status

The status of each row applies to the tested subset in the last column.
Proofs using library summaries depend on the assumptions in `TRUST.md`.
The broader targets for complete implementations in COVERAGE-081 through
COVERAGE-096 remain open, as does independent verification of the library
implementations themselves.

| Area                       | Status        | Tested subset |
| -------------------------- | ------------- | ------------- |
| Primitive types            | `IMPLEMENTED` | Integer comparisons, representability, unsigned bit queries and floating predicates |
| `std::array`               | `IMPLEMENTED` | Fixed products, element places, bounds and whole-array reads |
| `std::span`                | `IMPLEMENTED` | Dynamic extent, capabilities and view invalidation |
| `std::optional`            | `IMPLEMENTED` | Engagement, payload access and updates, comparisons and `value_or` |
| `std::variant`             | `IMPLEMENTED` | Indexed alternatives, valueless state, payload access and updates, comparisons |
| `std::expected`            | `IMPLEMENTED` | Value and error states, guarded access, updates, comparisons and fallbacks |
| `std::vector`              | `IMPLEMENTED` | Length, element access, mutations and storage generations |
| `std::string`              | `IMPLEMENTED` | Length, character access, mutations and storage generations |
| Smart pointers             | `IMPLEMENTED` | Closed groups of local unique, shared and weak handles to scalars |
| Standard algorithms        | `IMPLEMENTED` | Numeric selection, midpoint and whole-array algorithms with default comparisons |
| libc++ specification layer | `IMPLEMENTED` | Release and ABI binding for public summaries and imported dependencies |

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
Floating min, max and clamp require ordered values, and clamp requires
ordered bounds. The numeric models include `std::isnan`, `std::isinf`,
`std::isfinite` and `std::abs`. Integer magnitude must fit its result
type. Clang supplies the values of supported `std::numeric_limits`
constants, `INFINITY` and `NAN` (`e2e_numeric_functions`,
`negative_numeric_functions`, TCB-LIB-015).

---

# Concurrency status

| Capability                          | Status        |
| ----------------------------------- | ------------- |
| Sequential semantics                | `SPECIFIED`   |
| Thread model                        | `NOT STARTED` |
| Atomic model                        | `NOT STARTED` |
| Memory-order reasoning              | `NOT STARTED` |
| Race-freedom proofs                 | `NOT STARTED` |
| Concurrent invariants               | `NOT STARTED` |
| Verified synchronization primitives | `NOT STARTED` |

Until concurrency semantics exist, concurrency must not be silently treated using sequential reasoning.

A verified body that uses a thread, an atomic object or operation, a mutex or
lock, a condition variable, a latch, a semaphore, a barrier, a future or a
promise is refused by name at the use, reached or not (`SPEC.md` CONCUR-003,
`negative_concurrency`). Ordinary threads around verified calls keep their C++
behavior, and an unsafe block may perform an atomic operation without making a
proof fact of it (`e2e_concurrency`).

---

# Proof caching status

| Capability | Status | Scope |
| --- | --- | --- |
| Incremental verification architecture | `IMPLEMENTED` | Local Ninja builds schedule changed units and consumers of their interfaces. Every scheduled compile regenerates obligations and checks evidence. |
| Proof dependency graph | `IMPLEMENTED` | Source locations, unit-local VIR IDs, claim and interface dependencies, checked evidence and transitive definitions in trust reports. |
| Content-addressed proof cache | `IMPLEMENTED` | Canonical proof-search entries in a directory or in memory for one command. |
| Semantic invalidation | `IMPLEMENTED` | Search questions, their dependencies and verifier identity (TCB-CACHE-007). |
| Deterministic proof artifacts | `IMPLEMENTED` | Canonical evidence for the proof selected. |
| Cross-build proof reuse | `IMPLEMENTED` | Local directory shared across compatible builds, with each candidate rechecked. |

`--cppl-proof-cache=<dir>` keeps what automation's proof search found, keyed
by the goal and everything its answer depends on, and offers it to a later
search for the same question (`TRUST.md` 32.4, `ARCHITECTURE.md` 71.1). It
saves the search and never the check: every compile still generates every
obligation, and every proof, recalled or found, is put to the kernel for the
goal now asked. A stale, corrupt, foreign or forged entry is refused or
rejected and costs a search. Over every fixture, a compile given the cache it
filled itself writes the same verdicts, diagnostics, trust report, interface,
evidence and object file as without one, and answers from it every search the
first compile recorded (`tests/e2e/proof_cache_corpus.sh`).
`--cppl-proof-cache-stats=<file>` writes how the cache was used; nothing else
mentions it, and the trust report has no cache category. Tests:
`tests/unit/proof_cache_test.cpp`, `tests/unit/proof_cache_invalidation_test.cpp`,
`tests/e2e/proof_cache.sh`, `tests/e2e/proof_cache_corpus.sh`, the
`proof_cache` fuzz target and the cache mutations.

The optional `--cppl-proof-cache-memory=<bytes>` store shares the same
canonical answers between translation units of a single invocation.
`e2e_proof_cache` checks reuse at the exact byte budget, FIFO eviction
one byte below it, an entry larger than the budget, cold starts, changed
contracts and refusal of a false postcondition. The budget limits retained
entry bytes. The index has a separate limit of 4096 entries.
The directory can also take a byte limit with `--cppl-proof-cache-limit`.
It counts pre-existing evidence and skips writes that would exceed the
budget. Neither mode skips the kernel checks or persists a verdict.

The key includes transitive definitions by name and content and their
relative admission order. An unrelated declaration can renumber a
definition without invalidating the proof. A changed premise, a changed
dependency, a different admission order or a template argument that
changes the question prevents reuse. `unit_proof_cache_test` tests these
boundaries, including a weaker assumption under the same name and
incompatible evidence, kernel and core versions.

On the development tree with the cache implementation of `a1359bb5`,
all three `e2e_proof_cache_corpus_*` groups passed. The 238 root, 128
subset and 914 negative cases compare three compilations each, without
a cache, while filling one and on reuse. `e2e_proof_cache` also tests
corruption, stale entries, concurrent publication and both byte budgets.
The directory limit requires cooperating writers. A third party can
supply a valid proof the local search would miss. Reproducing such a
build can require the same cache (`TRUST.md` TCB-CACHE-009).

The installed `CpplVerification.cmake` module tracks headers and the
transitive interface closure. `e2e_incremental_verification` builds four
units, checks a no-op rebuild, changes a provider header, checks that
the independent sibling is untouched and compares the consumer's object
and report byte for byte. It exercises missing interfaces, damaged cache
entries, a false postcondition and recovery. `e2e_trust_report_json`
checks evidence links across units and both report formats.
Incremental scheduling is at translation-unit granularity. Within a unit,
the cache saves proof search only. There is no remote cache. The wider goals remain in
[Scalable Verification](ROADMAP.md#180---scalable-verification).

---

# Trust model status

| Capability                  | Status        |
| --------------------------- | ------------- |
| Explicit TCB model          | `IMPLEMENTED` |
| Small-kernel architecture   | `IMPLEMENTED` |
| Hidden axioms forbidden     | `IMPLEMENTED` |
| Trust transitivity          | `IMPLEMENTED` |
| Solver trust reporting      | `IMPLEMENTED` |
| FFI trust reporting         | `IMPLEMENTED` |
| Per-Law assumption closure  | `IMPLEMENTED` |
| Trust-report implementation | `IMPLEMENTED` |

The JSON `trust_model` object and the five `TCB` lines of the text
report distinguish logical, correspondence, runtime, artifact reuse
and reporting dependencies (TCB-LAYERS-001). The reports identify the
kernel, list its primitive axioms separately from explicit assumptions,
and distinguish an interface read from a contract relied on through it.
The active dependencies include models, validation sites, the memory
profile checker and loaded libraries where applicable.
`unit_trust_report_test`, `e2e_trust_report_json` and
`e2e_memory_safety_profile` cover these distinctions. The small-kernel
architecture refers to the dependency and authority boundaries in
[Proof system status](#proof-system-status).

No solver or automation is trusted directly. The text count and JSON
inventories record that policy. The FFI inventory reports potential calls
without a visible definition, indirect and dynamic calls, Objective-C
messages and assembly as `UNVERIFIED` in non-system runtime syntax.
It records incomplete scans and makes no whole-program absence claim.
`e2e_trust_report_json` checks solver authority and distinguishes a local
definition from external and indirect calls and assembly.

Only a named, explicitly trusted Law can receive a logical assumption
verdict (TRUSTED-001, TRUSTED-004, TRUSTED-005). The verdict, trust closure
and publication checks reject a record combining that authority with
proof dependencies. A kernel acceptance for the same proposition cannot
change a trusted declaration into a proven claim or replace refused
written evidence (STATUSPROMO-002). `unit_verdict_test`,
`unit_trust_closure_test`, `unit_evidence_authority_test` and
`negative_trusted_dependencies` cover these boundaries.

The TCB is stated in `TRUST.md` 4 and 5. There are no primitive axioms. A
`trusted law` (`SPEC.md` 27) is the one implemented way to admit a proposition
without proof: it is stated to the formal core, given status `TRUSTED` rather
than `PROVEN`, never counted among proven laws, and named individually in the
trust report with its source location. Declaring a law trusted and also writing
a proof for it is refused. A build with no such declaration reports zero trusted
axioms, because that is true of it. The trust report prints counts it can
substantiate, and says _not analysed_ where C++L does not yet look.

Transitivity and per-claim closure are described under
[Unsafe and trusted boundary status](#unsafe-and-trusted-boundary-status). The
closure of a claim is the set of premises the kernel checked it relative to,
joined across verified calls; the reporting code that computes and prints it is
reporting TCB (`TRUST.md` TCB-REPORT-006) and fails the build rather than
report a claim it cannot account for.

See [TRUST.md](./TRUST.md).

---

# Security status

| Capability                                           | Status        |
| ---------------------------------------------------- | ------------- |
| Proof-soundness issues classified as security issues | `SPECIFIED`   |
| Responsible disclosure policy                        | `SPECIFIED`   |
| Kernel fuzzing                                       | `PROTOTYPE`   |
| Parser fuzzing                                       | `PROTOTYPE`   |
| Proof-certificate fuzzing                            | `PROTOTYPE`   |
| Erasure fuzzing                                      | `PROTOTYPE`   |
| Reproducible release metadata                        | `IMPLEMENTED` |

See [SECURITY.md](../SECURITY.md).

A development-only defect in 1.2.0 could prove a false postcondition
when a quantified collection bound referred to the wrong parameter.
The fixes cover both insertion of the logical result and duplication
of the entry state. `negative_quantified_propositions` rejects both
original cases, nested lookups and an equality at a dependent type.
Rebuild any evidence from an affected development compiler. This
feature was absent from 1.1.0.

Eight soundness defects found while 1.2.0 was developed are in the released 1.1.0,
which accepts a program it should refuse. Each is fixed in the development tree, with
refused twins in the named test; none is in the kernel. `CHANGELOG.md`, "Fixes",
describes each, and 1.1.0 itself is not corrected.

| Construct 1.1.0 accepts | Regression |
| --- | --- |
| A write to a `mutable` member through a `const` access path, which the caller takes for no write | `negative_const_access_paths` |
| `*p` or `p->m` under `readable(p, n)` or `writable(p, n)` where `n` may be 0 | `negative_memory_capabilities` |
| A second access to an element through another capability, whose own count is not owed | `negative_memory_capabilities` |
| Replacing a `std::variant` payload whose destructor the program provides | `negative_sum_type_operations` |
| A parameter passed by value whose destructor the program provides, when the body never reads it | `negative_struct_values` |
| `noreturn`, `const`, `pure` and the other asserting attributes on a verified function, and `cleanup` in its body | `negative_verified_functions` |
| A destructor skipped among several locals of one declaration when a later one throws | `negative_exceptional_flow` |
| A standard-library operation that may throw, taken to be one that never does | `negative_exceptional_flow` |

The fuzzing rows are `PROTOTYPE`: each is a libFuzzer target that CI's Fuzzing
job searches under AddressSanitizer and UndefinedBehaviorSanitizer and that
every build replays over its corpus (`tests/fuzz`, `docs/CI.md`, "Fuzzing").
Kernel fuzzing is `kernel_proof`, `kernel_arithmetic` and `kernel_terms`, whose
oracle is the independent model of the core described under [Proof system
status](#proof-system-status); proof-certificate fuzzing is `kernel_certificate`,
which puts integer systems and certificates decoded from bytes to the checker
and searches for a point that a certificate it accepted should have excluded.
Parser and erasure fuzzing are `frontend`: lexing tiles the input, projection
is deterministic and only blanks characters, and erasure of what recognition
accepted only deletes text, keeps every line and reports no error. That is a
structural check of erasure, not of runtime equivalence, which the erasure
equivalence fixtures test (Proof erasure status). A target that finds nothing
proves nothing.

`cppl --cppl-version` is the release record (`docs/INSTALL.md`): the compiler
version, the Git commit, tag and tree state it was built from, the compiler
that built it, the verification semantics and their digest, the kernel, formal
core and interface format versions, the libclang that analyses and the Clang
driver that compiles, and the target, language mode and standard library that
driver selects for the arguments given. It names no path and no time, and a
driver that cannot be asked makes it fail
(`tests/integration/release_metadata.sh`). Release archives carry a SHA-256
file each, checked by `integration_installed_package` and `tools/release.sh`.
CPack fixes the timestamps of Linux release archives.
`integration_installed_package` packages the same build with different
staging paths, input timestamps and time zones, then compares both archives
and their checksum records byte for byte. This check covers the same
toolchain, ownership and file modes. The tagged release build and GitHub
attestation remain separate release checks. No attestation was made here.

Two clean checkouts of the untagged commit `59f5d4bc` in different
directories built all six installed tools independently on Linux x86_64
with the `release` preset, Clang 22.1.8, CPack 4.5.1 and ccache disabled.
Both passed `integration_release_metadata`, `integration_installed_package`,
`e2e_containers` and `negative_containers`. Their compiler records, archives
and checksum files matched byte for byte. The SHA-256 of both archives was
`1f6b996297b12f0b00b3ab74b03a66e3f9dbcb2c1f31943baaf88375ea7bb22f`.

---

# Documentation status

| Document                                          | Status      |
| ------------------------------------------------- | ----------- |
| [`README.md`](../README.md)                       | `SPECIFIED` |
| [`SPEC.md`](SPEC.md)                              | `SPECIFIED` |
| [`GRAMMAR.md`](GRAMMAR.md)                        | `SPECIFIED` |
| [`DESIGN.md`](DESIGN.md)                          | `SPECIFIED` |
| [`FOUNDATIONS.md`](FOUNDATIONS.md)                | `SPECIFIED` |
| [`TRUST.md`](TRUST.md)                            | `SPECIFIED` |
| [`ACKNOWLEDGEMENTS.md`](../ACKNOWLEDGEMENTS.md)   | `SPECIFIED` |
| [`ROADMAP.md`](ROADMAP.md)                        | `SPECIFIED` |
| [`COMPATIBILITY.md`](COMPATIBILITY.md)            | `SPECIFIED` |
| [`SECURITY.md`](../SECURITY.md)                   | `SPECIFIED` |
| [`CONTRIBUTING.md`](../CONTRIBUTING.md)           | `SPECIFIED` |
| [`STATUS.md`](STATUS.md)                          | `SPECIFIED` |
| [RFC process](rfcs/README.md)                     | `SPECIFIED` |
| [Formal semantics reference](FORMAL_SEMANTICS.md) | `SPECIFIED` |
| [C++ memory-model reference](MEMORY_MODEL.md)     | `SPECIFIED` |
| [Kernel reference](KERNEL.md)                     | `SPECIFIED` |
| [Erasure reference](ERASURE.md)                   | `SPECIFIED` |

---

# What C++L does not currently claim

Until implementation reaches the appropriate status, C++L does **not** claim:

- production readiness: not before the release criteria of 1.2.0 hold
  ([ROADMAP.md](ROADMAP.md#120---production-ready-mathematical-foundation)) and the
  maintainer's review of the kernel is done (README, "Status"), and never outside
  the admitted subset on the tested platform
- memory safety of a program: the profile is incomplete and its goal is 1.3.0
- that the native kernel, the compiler or the machine code refines a mechanized
  model: the Rocq results are about the models they name (M7, `TRUST.md` 5.5, 41)
- verified C++ compatibility
- a completed proof kernel
- a completed dependent type checker
- completed theorem proving
- completed refinement solving
- sound C++ pointer verification
- sound concurrency verification
- complete verified machine arithmetic (see
  [Machine arithmetic status](#machine-arithmetic-status) for what is refused)
- verified standard-library implementations (the container models are trusted
  summaries, `TRUST.md` 28.1)
- completed proof erasure
- completed Clang integration
- completed SMT integration
- a stable ABI
- a stable proof artifact format

Documentation of a feature is not evidence that the feature has been implemented.

---

# What may be demonstrated early

Early prototypes may demonstrate narrow vertical slices such as:

```text
law
    ↓
proof obligation
    ↓
kernel
    ↓
PROVEN
```

or:

```text
refinement
    ↓
SMT
    ↓
checked evidence
```

or:

```text
C++L
    ↓
erase proof syntax
    ↓
C++
    ↓
clang++
```

Such prototypes should be marked `PROTOTYPE` rather than presented as broad language support.

The first of these now exists: see _What the current implementation does_ above.
It is marked `PROTOTYPE` throughout this document, and the fragment it verifies
is stated explicitly rather than implied.

---

# Promotion rules

A feature should move from:

```text
SPECIFIED
→
PROTOTYPE
```

when executable implementation work exists.

A feature should move from:

```text
PROTOTYPE
→
PARTIAL
```

when the core implementation works but defined semantics remain incomplete.

A feature should move from:

```text
PARTIAL
→
IMPLEMENTED
```

only when:

- required semantics are implemented
- positive tests pass
- negative tests pass
- regression tests exist
- diagnostics are adequate
- trust impact is documented

A feature should move from:

```text
IMPLEMENTED
→
VERIFIED
```

only when the project's additional formal verification requirements for that component have been satisfied.

---

# No silent status promotion

Features must not be marked `IMPLEMENTED` merely because:

- a demo works
- a test passes
- an AI generated working code
- a solver returned `SAT` or `UNSAT`
- Clang accepted generated C++
- one proof example succeeded

Status reflects the defined semantics, not the best-case example.

---

# Current release policy

Before the first stable release, version numbers should communicate experimental status.

Examples:

```text
0.1.0
0.2.0
0.x
```

A `1.0.0` release should mean that the project's declared V1 guarantees are implemented and sufficiently stable to be relied upon.

---

# 1.2.0 release criteria

[ROADMAP.md](ROADMAP.md#120---production-ready-mathematical-foundation) states the
criteria and what decides each. None is recorded as met: no evidence for a release
candidate of 1.2.0 exists yet. This table says where the work stands.

| Group | State |
| --- | --- |
| Production readiness | Open. No release candidate has been chosen. |
| Semantic completeness of the core | The [Core language](#core-language-status) table records 52 implemented capabilities for the admitted subset and two outside the plan (WORD-003). The proof system and mechanized correspondence have separate open items. The release review against the specification is open. |
| M5 and M6 | `PARTIAL`; their [closure record](#mathematical-foundation-status) is open. |
| M7 | `PARTIAL`. Rocq proves refinement for the source interpreter. The [remaining work](#native-kernel-refinement-m7) includes execution order, container heaps and release validation. |
| Mechanical verification in Rocq | `PARTIAL`. The soundness of the calculus, its normalizer, arithmetic and replay, models of the surrounding layers and the certification of the scalar fragment are stated and audited as theorems about models. All 27 `formal_*` tests passed in the development run recorded below. The release audit remains open. |
| Regression and adversarial tests | Open. Earlier [test runs](#test-runs) cover development builds. A later full mutation run reported surviving mutations and build errors. Targeted reruns cover a subset of those failures. A clean full run is outstanding. |
| Compatibility, ABI, interoperability | The compiler compares analysed and erased declarations of exported verified functions (TCB-ABI-001). The [RFC 0032 matrix](#rfc-0032-acceptance-matrix) still needs macOS and iOS execution for the release. |
| Performance | Open. `CI.md` defines the method of a comparison with an earlier release. By the maintainer's decision it was not run; the compiler's own cost was [measured and its slowest searches were made faster](#compile-time-and-memory) instead, on the development tree. |
| Diagnostics, reproducible release | Implemented as in earlier releases; the record for the release is open. |
| Validation on real projects | One small external program is [recorded](#validation-on-an-external-project); larger ones are open. |

## Evidence so far

Recorded on the development tree, not on a release candidate, so no box of the roadmap
is ticked by it. Host: Linux x86-64, Clang 22.1.8, Rocq in the pinned formal image.

### Native kernel verification results

The native audit covers 7,525 theorems, 24 of 24 registered obligations and 771 specification definitions.
The source checks, including ASan and UBSan, the semantics comparisons
and `verify_native_obligations.sh --complete` passed on the native tree
of `715c1ac8`. The report lists 13 trusted dependencies outside these
statements.
`Print Assumptions` reported `Closed under the global context` for
refinement, termination, soundness and consistency of the captured checker
in the interpreter. The [M7 record](#native-kernel-refinement-m7) lists
the remaining connections to native execution.

The host comparison covered 2,157,408 states. The Rocq comparison covered 79,976 states and 192 rule verdicts.
On the same tree all 40 obligation audit cases gave their expected results
and the semantics checks detected all 46 selected mutations. On `fb494ac3`
the checks detected `assignment-left-first`, `braced-effects-refused`,
`no-destruction-on-unwind` and `no-destruction-on-return`. The earlier run
on `9fa3886b` detected `frame-read-past-end`, `frame-keeps-removed`,
`allocation-never-fails` and `copy-without-allocation`. The 13 external
dependencies remain in the [trust inventory](../tools/formal/audit/residual_trust.tsv).

### Test runs

On the commit `098c4af9`, except where a row says otherwise.

| Run | Result |
| --- | --- |
| `make test`, on `6e729dc8`, which differs in one mutation entry | No failure in 519 tests; three need macOS and were skipped. |
| `make asan-ubsan`, both sanitizers in one build | No failure in 518 tests, the same three skipped; no report. |
| `make tsan`, the tests that use threads | 28 of 28 pass; no report. |
| `make ci-fuzz`, 200000 inputs a target, on `30f534a7` | 13 of 13 searches end without a finding. |
| `formal_*` in the pinned image | All 27 passed on the development snapshot `c25d6192` before the rebase, including the replay snapshot and capture ledger tests. The `ci-formal` preset also passed 27 tests, including two architecture checks. |
| Mutations of the newest code: updates, by-value parameters, constructor defaults, dependent indices, the refinement probes and the proof search | 78 entries of `scripts/test-mutations.sh`, each caught, on the trees that added them. The other entries, about 1450, were not run again. |

An independent audit of compound updates and increments asks the compiler to prove the
value a native program computed, and another value, for random types, forms, operators and
operands. Over 1800 cases no false claim was accepted, and no update that is undefined was
proven. In the last 900 it proved 757 of the 830 defined updates. The other 73 compute a
value the object cannot hold, a conversion C++L refuses even where C++ defines it.

### Compile time and memory

Each of the 1567 C++ sources under `tests/fixtures` and `examples` compiled once to an
object with `-std=c++20` by the release build, eight at a time, under a cap of 4 GiB a
process. Times are user and system CPU seconds of one compile, read from one sample, so
differences of a tenth mean nothing.

Before the work on it, at `c1126ba7`, all took 184 s together; at `098c4af9` they take
146 s. The 43 that took more than half a second went from 63 s to 34 s. The median is 0.05
to 0.06 s in both. No source changed its exit status.

| Source | Before | After |
| --- | --- | --- |
| `bit_bounds.cpp` | 6.3 s, 1614 MiB | 4.6 s, 1587 MiB |
| `negative/called_implications_claims.cpp` | 5.2 s, 137 MiB | 2.4 s, 135 MiB |
| `negative/integer_divisibility_claims.cpp` | 4.2 s, 90 MiB | 1.1 s, 87 MiB |
| `negative/exponent_tables_claims.cpp` | 3.5 s, 639 MiB | 1.1 s, 232 MiB |
| `exponent_tables.cpp` | 3.4 s, 713 MiB | 0.8 s, 307 MiB |
| `called_implications.cpp` | 3.2 s, 144 MiB | 1.3 s, 143 MiB |
| `nonlinear_arithmetic.cpp` | 2.9 s, 1108 MiB | 0.5 s, 264 MiB |
| `nonlinear_adversarial.cpp` | 2.3 s, 1129 MiB | 0.3 s, 185 MiB |

What remains of `bit_bounds.cpp` is the kernel's normalization of its lemmas, which was
not changed. Of the other sources above half a second, most spend their time in Clang
reading standard headers. The comparison with an earlier release that `CI.md` describes
was not made, so nothing here says how 1.2.0 compares with 1.1.0.

### RFC 0032 acceptance matrix

State of each row of [RFC 0032](rfcs/0032-clang-language-interoperability.md#7-acceptance-matrix)
on this host, whose GNU Objective-C runtime links and runs the programs.

| Row | Evidence | State |
| --- | --- | --- |
| Ordinary `.mm` with classes, selectors and messages | `e2e_objective_cpp`, `e2e_objective_cpp_programs` | Shown |
| `.mm` with a verified C++ function | `e2e_objective_cpp`, `e2e_objective_cpp_programs`, `e2e_objective_cpp_arc` | Shown |
| False postcondition in `.mm` | `negative_objective_cpp` | Shown |
| Selectors named as C++L words; C++L words in strings and comments | `e2e_objective_cpp`, `unit_objective_cpp_recognition_test` | Shown |
| Explicit `-x objective-c++` | `e2e_objective_cpp`, `negative_objective_cpp` | Shown |
| ARC enabled and disabled | `e2e_objective_cpp_arc`: same code as native for the GNUstep ABI, not run | Shown for the code; run on macOS only |
| Message send, ARC-qualified local, foreign callback or block in checked code | `negative_objective_c_in_checked_code` | Shown, refused by name |
| Unchecked caller violating a precondition | `e2e_objective_cpp_programs`, `e2e_objective_cpp_c_linkage` | Shown, no guarantee asserted |
| Objective-C and C++ exceptional cleanup | `e2e_objective_cpp_programs`, `negative_objective_c_in_checked_code` | Shown |
| Framework headers, macros and shared C++ headers | `e2e_erased_headers`, `e2e_objective_cpp_programs` | Shown for shared headers and macros; a framework on macOS only |
| Changed target, mode or ARC configuration | `negative_objective_cpp_interfaces` | Shown, refused |
| Memory safety profile over native code | `e2e_memory_safety_profile`: a definition covered in a C++ unit is refused in an Objective-C++ one | Shown, fails closed |
| Mixed `.cpp`, `.mm` and `.m` build | `e2e_objective_cpp_programs` | Shown |
| macOS SDK compile, link and run | `e2e_objective_cpp_foundation_macos` | Not shown here: needs macOS |
| Verified `extern "C"` function | `e2e_objective_cpp_c_linkage`, `e2e_objective_cpp_programs` | Shown |
| Libraries built from C++L objects | `e2e_library_binding`, `negative_library_binding` | Shown for static and shared ELF libraries; frameworks and DLLs are not supported |
| Interface record of another, rebuilt or missing object | `negative_library_binding`, `negative_interface_integrity`, `negative_interface_fields` | Shown, refused |
| Header with C++L read by a C compiler | `e2e_erased_headers`, `negative_erased_headers`, `unit_header_erasure_test` | Shown |
| Swift through an Objective-C++ bridge | `e2e_objective_cpp_swift_macos`, `e2e_objective_cpp_swift_ios_simulator` | Not shown here: needs macOS |
| Existing C++ suite | `make test` | Shown |

The two rows not shown, and the parts marked macOS only, are decided by the hosted macOS
job. Its result belongs to the release record.

### Validation on an external project

The C++ example `userPropagator` of Z3 5.5.0 (Microsoft, MIT license): an n-queens solver
of 1038 lines with its own CMake build. It was taken because its sources were installed on
the host, not for what it would show. One small program says little about large ones.

| Step | Result |
| --- | --- |
| Build unchanged with `CMAKE_CXX_COMPILER=cppl` | Builds; its object code is identical to Clang's. |
| `log2i` with the contract that it returns the least `k` with `n <= 2^k` | Refused: the loop's invariant is not preserved and its measure is not shown to decrease. The refusal is right. For `n > 2^31` the doubled value wraps to 0 and the original never returns, confirmed by running it on 2147483649. |
| The same with `n > 2^31` answered before the loop | Proven, termination included, assumption-free. No input that returned before returns another value. |
| `std::hash` of a board: the index reads within the vector and the loop ends | Refused as written: a 32-bit index is compared with a 64-bit size, so a vector of more than 2^32 - 1 elements is never left. Proven with a `std::size_t` index. |
| `user_propagator::bvToInt`, `checkValidPlacement` | Refused by name: they call into Z3's own classes, whose bases and members are not modeled. |
| Program built from the verified source | Same answers as the original for each of the four methods on boards 4 to 10 (2, 10, 4, 40, 92, 352 and 724 solutions). |

What the contract cost: the invariant and the postcondition of `log2i` had to be written
one case per power of two. The shorter `l == 1u << i` is refused, since the search does not
decide a symbolic shift under that many cases. The proof is most of the unit's compile
time and memory.

### Skills evaluation

The tasks of [`skills/EVALS.md`](../skills/EVALS.md) were worked through once, by one
agent that had the skills, against this compiler. It shows what the compiler does on each
task, not that the skills help: the protocol compares fresh sessions with and without the
skill, and no control session was run.

| Task | Outcome |
| --- | --- |
| W1, W2 | Proven, with the runtime results the contracts state; the withdrawal checks its external input at run time. |
| P1 | The wrong last path is refused with a counterexample; the repaired body is proven under the original contract. |
| P2 | Both undefined cases, a zero divisor and the least value over -1, are reported; the checked division is proven. |
| P3 | The invariant that fails after one iteration is refused, the repaired one is proven, and a loop without `decreases` is reported as partial correctness. |
| M1 | `log2i` of the external project above: same signature, callers unchanged, rest of the project unverified. |
| R1 | Accepted, and not flagged: the compiler does not report that a precondition excludes every input. The report of contracts that hold vacuously covers only bodies that never return. A reviewer has to find it. |
| R2 | Refused: a null check gives no right to read the object. |
| R3 | Proven relative to one trusted law, which the report names. |
| B1 | A changed contract and a stale interface are refused; the matching pair builds and runs. |
| B2 | The false Law stays refused with a counterexample. |
| V1 | Refused by name as not modeled. |

---

# V1 target

C++L V1 should provide a coherent end-to-end implementation of:

```text
formal Laws
+
proofs
+
dependent/indexed relationships
+
refinement types
+
equality
+
induction
+
termination
+
contracts
+
explicit trust boundaries
+
C++ safety obligations
+
proof erasure
+
ordinary native C++ output
```

The implementation may initially support only a defined subset of difficult C++ constructs inside verified regions.

That subset must be explicit. It is: see [Verified C++ subset status](#verified-c-subset-status) and RFC 0022.

Unsupported C++ may remain executable as ordinary/unverified C++.

It must never silently count as formally verified.

---

# V1 closure

This section is the release-gate record for V1. `ROADMAP.md`, "V1 release
gates", states each gate's pass condition and points here; this section gives
each gate's status, the evidence behind it and what is still open. A gate's
status judges the behavior V1 requires, within the scope RFC 0022 fixes. The
rows elsewhere in this file judge the full specified semantics, which is why a
row may read `PROTOTYPE` or `PARTIAL` while its gate reads `IMPLEMENTED`: the
row covers semantics V1 does not claim, such as induction over the `@` domains,
or semantics not yet frozen. A gate is met only when its status is
`IMPLEMENTED` or `VERIFIED` and its pass condition holds.

**V1 is met at 1.0.0 except for one step only the signed tag performs.** G1 to
G17 are met. G18 is met by the release candidate's build, test and install on
the one platform the release claims, and its attestation is produced only by
`release.yml` from the pushed, signed tag; until that run succeeds no
archive is published, and nothing here claims one is.

| Gate | What it covers | Status | Met |
| --- | --- | --- | --- |
| G1 | C++L syntax | `IMPLEMENTED` | yes |
| G2 | Laws and kernel-checked proofs | `IMPLEMENTED` | yes |
| G3 | Dependent and indexed relationships | `IMPLEMENTED` | yes |
| G4 | Refinement types, static and runtime-checked construction | `IMPLEMENTED` | yes |
| G5 | Equality | `IMPLEMENTED` | yes |
| G6 | Induction | `IMPLEMENTED` | yes |
| G7 | Termination | `IMPLEMENTED` | yes |
| G8 | Contracts, within and across translation units | `IMPLEMENTED` | yes |
| G9 | Explicit unsafe and trusted boundaries | `IMPLEMENTED` | yes |
| G10 | C++ safety semantics of the verified subset | `IMPLEMENTED` | yes |
| G11 | Proof erasure and native output | `IMPLEMENTED` | yes |
| G12 | Trust reporting | `IMPLEMENTED` | yes |
| G13 | Kernel assurance: mechanized model | `IMPLEMENTED` | yes |
| G14 | Kernel and verifier assurance: adversarial testing | `IMPLEMENTED` | yes |
| G15 | Correspondence TCB | `IMPLEMENTED` | yes |
| G16 | Artifact provenance | `IMPLEMENTED` | yes |
| G17 | Stability of the specification and the proof system | `IMPLEMENTED` | yes |
| G18 | Delivery: platforms, ABI and release | `IMPLEMENTED` | when `release.yml` attests the `v1.0.0` archive |

Outside V1 and still refused wherever they would be used, so none can silently
count as verified: induction over collections and pointer structures, kernel type
families and the constructs RFC 0022 lists as refused.

Added since 1.0.0, each with its own status row: proof `let` (RFC 0024), shifts
and bitwise operators, the mathematical integers (RFC 0026), a serialized
proof-term format, and the mathematical collections and induction over `@N`
(RFC 0036). V1's gates do not judge them.

## V1 closure: syntax (G1)

`IMPLEMENTED`. `GRAMMAR.md` is the normative grammar of the V1 surface, and the
recognizer implements it with the C++-first contextual-word rule (WORD-001 to
WORD-013): a program that uses a C++L word as a C++ name keeps its C++ meaning,
and is warned.

Evidence:

- `conformance_contextual_identifiers`, `conformance_readme_examples` and
  `conformance_guide_examples`;
- `unit_recognizer_test`;
- the `fuzz_frontend` corpus;
- the mutation entries `declarator-list-ends-clauses` and
  `verified-specifier-span`.

## V1 closure: Laws and kernel-checked proofs (G2)

`IMPLEMENTED`. Every PROVEN claim comes from a kernel acceptance of exactly its
goal (`TRUST.md` 36.3). The kernel checks 19 rules and adds no axiom
(cppl-kernel-0.14.0, cppl-core-0.14.0, `KERNEL.md`; 15 rules and 0.9.0 at
1.0.0). 0.11.0 adds the integers `@Z` as a type and no rule (RFC 0026).
0.12.0 adds the IEEE 754 formats binary32 and binary64 as types, their
literals and sixteen primitives as terms, and the rule `float_fact` (RFC
0030): normalization folds a primitive on literals by an integer
transcription of the proven evaluation, and `float_fact` concludes one of 23
proven rows exactly. 0.13.0 adds rows 23 to 50 (51 in all): classification,
a value between finite bounds is finite, negation, order and inequality, the
monotonicity of `fadd`, `fsub`, `fmul` and `fdiv` in each finite operand, and
the finiteness of a converted machine integer. 0.14.0 adds the rule
`int_fact` (RFC 0033): six proven rows about a signed machine type's truncated
quotient and the representability of a product, which bound a product guarded
through a quotient by one factor and a quotient by a divisor of at least 2.
The current tables also cover IEEE equality, order and NaN exclusion,
unsigned products, quotient bounds at mathematical integer types, and the
quotient and remainder identity. Verified code uses floats where
the target is established (Machine arithmetic status); a claim proven from them
rests on the default floating-point environment, reported beside it.

Evidence:

- tests: `kernel_check_test`, `kernel_malformed_test`, `kernel_adversarial_test`,
  `kernel_substitution_property_test`, `kernel_evidence_regression_test`,
  `e2e_valid_law`, `e2e_invalid_law` and `negative_written_proofs`; for the
  floats `kernel_float_test`, `kernel_float_edges_test` (the vectors of
  `formal/rocq/FloatExamples.v`), `kernel_float_differential_test` (against the
  host's binary64 and binary32 hardware) and `unit_evidence_test`;
- mutation entries: one for each rule's check, and the `float-*` set for the
  float typing, folds, operand order, rounding, rows and substitution.

## V1 closure: dependent and indexed relationships (G3)

`IMPLEMENTED` within RFC 0022:

- indexed refinements applied at a constant;
- contracts and propositions whose meaning depends on parameters, including
  quantified and implicational ones;
- indexed observation with its bound as a separate obligation (RFC 0016).

Kernel type families are post-V1. Evidence: `e2e_refinement_types`,
`e2e_quantified_propositions`, `negative_quantified_propositions`,
`e2e_safety_subset`, and `kernel_paths_test`.

## V1 closure: refinement types (G4)

`IMPLEMENTED`. A value enters a refinement type only on a static proof, which
may use the facts of its path and adds no runtime code (RUNTIMECHECK-010).
Otherwise it enters only through an explicit validation `validate<R>(e)`, whose
validator the program keeps and whose site the claim names
(RUNTIMECHECK-011 to RUNTIMECHECK-021, RFC 0021). Anything else is refused.

Evidence: `e2e_refinement_types`, `e2e_refinement_flow`,
`e2e_runtime_validation` and `negative_runtime_validation`; the matrices of
`e2e_runtime_validation_matrix` (a validation in every admitted position, 21
contracts run on valid, invalid and boundary input) and
`negative_runtime_validation_matrix` (46 refusals: every route, write, call,
alias and loop after which the fact no longer holds, every position where no
program runs it, every predicate no program can evaluate soundly); and the
`validation-*` and `runtime-check-*` mutation entries.

## V1 closure: equality (G5)

`IMPLEMENTED`. Covered: definitional equality by the kernel's normalization,
propositional `Eq<T>`, and `rewrite` by capture-safe substitution. Evidence:
`e2e_formal_equality`, `negative_formal_equality` and `e2e_rewritten_proof`,
and the `transport-result` and `substitution-capture` mutation entries.

## V1 closure: induction (G6)

`IMPLEMENTED` over unsigned machine integers, which is the V1 scope (RFC 0022).
It covers the short form and explicit arms. It is checked by the kernel's
induction rule, with the range premise in the successor arm (INDUCT-002 to
INDUCT-005). Induction over `@N` came after V1 and has its own row.

Evidence: `kernel_induction_test`, `e2e_induction` and `negative_induction`.

## V1 closure: termination (G7)

`IMPLEMENTED`, as described under [Termination status](#termination-status).
Evidence: `e2e_termination`, `negative_termination`, and the mutation entries
`recursion-needs-measure`, `recursive-call-descent-owed`,
`totality-through-callees` and `totality-unmeasured-loop`.

## V1 closure: contracts (G8)

`IMPLEMENTED` for the verified subset:

- preconditions and postconditions;
- paths, locals, loops with invariants, and verified calls;
- non-virtual member functions (RFC 0018), and virtual functions that do not
  write their object, with every override checked substitutable (RFC 0025);
- constructors, initializing their object in C++ order and summarizing what
  they initialize to their callers (RFC 0027);
- destructors, run on a local wherever its lifetime ends and owing their
  precondition there (RFC 0028);
- derived-to-base conversion to a base holding only data, whose members are
  the derived class's own (RFC 0029), multiple and virtual inheritance among
  such bases, and downcasts of an object of the class cast to;
- contracts across translation units through verification interfaces
  (RFC 0017), with cycles across units refused.

Evidence: `e2e_verified_*` and `negative_verified_*`, `e2e_cross_tu`,
`negative_cross_tu`, `e2e_integration_ledger` and `e2e_cross_feature`, and the
`xtu-*` mutation entries.

## V1 closure: unsafe and trusted boundaries (G9)

`IMPLEMENTED`. See [Unsafe and trusted boundary status](#unsafe-and-trusted-boundary-status)
and `TRUST.md` 36.3. Evidence: `e2e_unsafe_boundary`,
`negative_unsafe_boundary`, `e2e_trusted_assumptions`, `e2e_trust_closure`
and `negative_trusted_dependencies`, and the `unsafe-*` mutation entries.

## V1 closure: C++ safety semantics (G10)

`IMPLEMENTED` for the explicit subset: RFC 0022 and
[Verified C++ subset status](#verified-c-subset-status). All 151 constructs of
Annex X are classified: 126 are verified, each with a refused twin, and 25 are
refused, each with its diagnostic (96 and 55 at 1.0.0).

Evidence:

- defined behavior of arithmetic (RFC 0019);
- memory capabilities, aliasing and lifetime of scalars and the sequence subset
  (RFC 0014, RFC 0020), including the adversarial storage and bounds attacks
  of `negative_sequence_attacks`, and the exhaustive matrices of
  `negative_sequence_generations` and `negative_sequence_boundaries` (316
  refusals) with their 328 accepted twins, each run to its stated value;
- a refused twin for every accepted fixture (`negative_refused_twins`).

## V1 closure: proof erasure and native output (G11)

`IMPLEMENTED`. The runtime text is checked against the analysed text with every
proof-only span blanked and every lowering recomputed (`TRUST.md` 29). It is
compiled by Clang to ordinary native code with the same assembly as a
hand-erased twin at `-O0` and `-O2`, in each standard mode the fixtures name.

Evidence:

- `e2e_erasure_equivalence`, `e2e_erasure_equivalence_providers`,
  `e2e_erasure_equivalence_programs` and `e2e_abi_equivalence`;
- `e2e_erasure_source_mapping` and `negative_erasure`;
- the `erasure-*` mutation entries.

The V1 guarantee relies on the native checker (G15). The
[M6 erasure proofs](#mathematical-foundation-status) cover the recorded
projection, preservation of validation and, with the separate scalar
certificate, execution in the recorded fragment. Contextual source
classification and compiled C++ behavior remain trust boundaries.

## V1 closure: trust reporting (G12)

`IMPLEMENTED`. Every claim's closure covers trusted laws, library models, unsafe
code, imported contracts with their interface provenance, and runtime
validation sites. The text report, the JSON report and the editor name each
category, and a proven claim with no closure is an internal error.

Evidence:

- `TRUST.md` 36.3;
- `unit_trust_closure_test`, `unit_trust_report_test`,
  `e2e_trust_report_json`, `lsp_verification_test` and
  `lsp_interfaces_test`;
- `e2e_provenance_matrix` and
  `every_claim_of_the_provenance_matrix_names_exactly_its_closure`: the exact
  closure of each of 52 claims, with every kind of dependency reached at its
  source, through one call, a chain of three, a diamond, a recursion group, a
  unit between and in combination, and not at all, agreeing across the text
  report, the JSON report and the editor;
- the `trust-*` and `lsp-*` mutation entries.

The reports now identify checked evidence and record possible external
boundaries (`TRUST.md` 36.2). Trusted memory propositions remain visible
as unused assumptions. No proof statement consumes them.

## V1 closure: kernel assurance, mechanized model (G13)

`IMPLEMENTED`; the gate is met. `kernel_sound` (`Linear.v`) is the pass
condition: for every context of definitions as the kernel admits them and every
model of it, evidence the checker of all nineteen rules accepts establishes a
proposition that holds in that model. Its only premise is that the checker
accepted. A model is an interpretation of the context, one that gives every
observation, element and call a value of its type and every definition the
meaning of its body; those conditions are what a model is, not premises about
the checker, and `check_sound_closed` states the same theorem with them
written out. `kernel_consistent`: no evidence establishes `False`. Both are
audited closed under the global context, with no axiom and no admitted proof,
by `tools/formal/check.sh`.

The checking judgment is mechanized in Coq, and `check_sound` is
proven relative to two hypotheses (`KERNEL.md` 17): that normalization
preserves meaning (M2), and that the arithmetic translation is sound (M3).
Both are discharged for models of the kernel's procedures:

- M2: `Normalize.v` models the kernel's normalization, `nf_sound` proves that
  it keeps the meaning of every typed term, and `check_sound_normalized`
  instantiates `check_sound` with it.
- M3: `Linear.v` models the translation of arithmetic facts into constraints,
  and `lin_sound_model` proves, with `check_certificate_sound` (`Certificate.v`),
  that an accepted arithmetic step's facts entail its goal.

`check_sound_closed` (`Linear.v`) is `check_sound` with reflexivity deciding
by the modeled normalization and linear arithmetic by the modeled translation
and certificate checker. It has no premise about the checker. Its premises are
conditions on the interpretation and the definitions: that the interpretation
gives every observation, element and call a value of its type and every
admitted definition the meaning of its body (`proj_ok`, `elem_ok`, `call_ok`,
`call_body`), and that every definition has a supported result type and a body
of that type (`sig_ok`, `body_typed`). `check_consistent_closed`: no evidence
establishes `False` in that checker. `syntactic_consistency` is unconditional
for rules 2 to 8 and 10 to 15. Each of these covers `@Z`, the integer type of
width 0 whose domain is every integer, with no new premise: `z_exact` states
that the ring operations and a conversion into it are exact there, and
`z_typing` that representability is ill typed there and width 0 unsigned is no
type. `Domains.v` states `@N`, which is `@Z` at its nonnegative values, as the
obligations generator does, and proves what its statements mean:
`nat_member_sound` and `nat_quantifiers` (the membership is `0 <= n`, and a
quantifier over `@N` ranges over the naturals), `nat_closed` (`+`, `*`, `/`
and `%` owe nothing), `nat_sub_defined` and `nat_of_defined` (the obligations of
`a - b` and `@N(x)` hold exactly where the result is natural), `z_embedding`
(`@Z(x)` of a machine integer is its value, and converts back to it),
`z_narrow` (a value of `@Z` survives a conversion into a machine type exactly
within its range) and `z_no_induction` (no induction at `@Z`, so none over
`@N`). That the generator states what `Domains.v` names rests on reading.
`Derived.v` states the compositions of rules proof statements elaborate to as
the rules they are used as, and proves each accepted exactly when its parts
are and sound: proof `let` is accepted exactly when its evidence proves its
proposition without naming `h` and its rest proves the goal with the
proposition supposed (`chk_let`, `chk_quantify`, `chk_let_quantified`,
`check_let`, `kernel_let`, `let_sound`, `kernel_let_sound`); `assume` adds
exactly the premise the goal supposes and `rewrite` checks the rest against the
motive at the equality's right side (`chk_assume`, `chk_rewrite`); a split of
`cases` is accepted exactly when each case proves the goal with its
discriminator's truth or falsity supposed (`chk_split`, `split_sound`); a
contradiction's verdict does not depend on the goal, and what it is accepted
for is that the context cannot occur (`chk_contradiction`,
`contradiction_goal_free`, `contradiction_sound`); and induction with written
arms is accepted exactly when its zero arm proves the base and its successor
arm the step (`chk_induction`, `induction_sound`); `apply` and proof
instantiation are accepted exactly when the evidence proves the chain or the
quantified proposition and each premise's evidence, or each argument's type,
fits (`chk_apply`, `chk_instantiate`); evidence for one equality offered for
another of the same normal forms is accepted exactly when the evidence is
(`chk_convert`, `convert_sound`). Automation's compositions are stated too:
symmetry (`chk_symmetry`), a contract's theorem linked to its body
(`chk_linkage`), definitional evidence (`chk_definitional`), case analysis
on a boolean (`chk_cases_on`), a rewrite through the motive it builds, which
the goal is the instance of (`rewrite_context_inst`, `chk_rewrite_context`,
`chk_rewrite_context_back`), and a split on a selection inside a premise
(`chk_premise_split`). So are a proof's closure over its trusted laws
(`chk_relative`), their discharge where a relative proof is used
(`chk_discharge`) and an omitted case's closure, accepted whatever the goal
(`chk_intros`, `chk_omitted_case`, `omitted_case_goal_free`). The descents
termination measures owe are obligations of their own, not a composition; the
lexicographic order of unsigned values they state is proven well founded
(`holds_plex`, `unsigned_nonneg`, `descent_wf`, `no_infinite_descent`), a
proven descent is a step of it (`descent_of_obligation`), and a recursion
group's establishment is well-founded induction in it over any descending
relation of calls (`calls_wf`, `group_induction`, `group_terminates`); which
calls a body makes and what its contract means of them need an execution
semantics of VIR the model lacks. That the generator builds those
compositions rests on reading too; `kernel_derived_rules_test` checks the same
equations of the C++ kernel, and `unit_automation_compositions_test` the
compositions automation builds.

Evidence: `formal/rocq/Linear.v`; `formal/rocq/Audit.v` prints the assumptions
of `lin_sound_model`, `check_sound_closed`, `check_consistent_closed`,
`kernel_sound` and `kernel_consistent` with the earlier theorems, and
`tools/formal/check.sh` requires each to be closed under the global context (CTest `formal_kernel_model`, CI job *Formal model*).

The C++ kernel corresponds to the model by transcription and stays in the
logical TCB (`TRUST.md` 41).

Beside the kernel's model is the IEEE 754 binary arithmetic that floating
point rests on (RFC 0030; `SPEC.md` 30, COVERAGE-012). It uses
`Z` and the standard library alone:

- `FloatRound.v`: correct rounding to nearest, ties to even, of an exact
  quotient, with overflow (`round_pos_correct`, `round_pos_unique`,
  `round_pos_none`, `round_pos_monotone`, `round_pos_exact`).
- `FloatOps.v`: the values (signed zeros, signed infinities, NaN, finite
  values) and the operations. Each operation is a relation and an evaluator
  proven to agree (`eval_holds`, `fadd_correct`, `fmul_correct`,
  `fdiv_correct`, `of_int_correct`, `fconvert_correct`). Also here: the
  special cases, comparisons with NaN unordered, truncation to an integer
  with its definedness, monotonicity, exactness and commutativity.
- `FloatEncode.v`: the kernel's literal of a float, the IEEE 754
  interchange encoding with a single NaN. Every encoding denotes a value, and
  canonical encodings and values correspond one to one (`decode_valid`,
  `encode_decode`, `encode_canonical`, `decode_encode`).
- `FloatCell.v`: rounding from a bounded summary of the exact value, with
  guard and sticky bits. Rounding is constant between consecutive midpoints
  (`round_pos_stable`), and the summary's rounding is the model's
  (`round_cell_correct`).
- `FloatKernel.v`: the kernel's evaluation of each primitive on encodings,
  with integers below 2^128. Each primitive gives the encoding of the model's
  value (`kadd_correct`, `ksub_correct`, `kmul_correct`, `kdiv_correct`,
  `kof_int_correct`, `kconvert_correct`, `kneg_correct`, `kcompare_correct`,
  `classify_correct`, `ktrunc_correct`), and the widths are proven
  (`kadd_width`, `kmul_width`, `kdiv_width`, `norm_width`).
- `FloatExamples.v`: binary64 and binary32 evaluated by computation, with the
  encodings of IEEE 754's bit patterns, the kernel's evaluation on bit
  patterns against the values IEEE 754 hardware gives, and the model's
  normalization folding them (0.1 + 0.2 == 0.3 is false).
- `FloatOrder.v`: the facts of order and classification the rows of
  `float_fact` from 23 on transcribe: a finite value is neither NaN nor
  infinite, a value between finite bounds is finite (`finite_between`),
  negation keeps the class and reverses the order (`fneg_antitone`), `fle`
  and `flt` are transitive together (`fle_trans`, `fle_flt_trans`,
  `flt_fle_trans`), `fadd`, `fsub`, `fmul` and `fdiv` are monotone in each
  finite operand under the sign premises that make it so (`fadd_monotone_r`
  to `fdiv_monotone_r_neg`), and a converted integer below the overflow
  threshold is finite (`of_int_finite`).
- The model's core has the float sort: the type
  `float(F)`, the literal `flit`, sixteen float primitives and the rule
  `float_fact`. `Normalize.v` folds a float primitive on literals with
  `FloatKernel.v`'s evaluation and orders the operands of `fadd` and `fmul`
  (`nfprim_sound`). `FloatFacts.v` states the rule's 59 rows and proves each
  in every interpretation (`float_row_sound`), and that no other row exists
  (`float_row_beyond`). `check_sound` and `nf_sound`
  are proven of the extended core.

Its 88 audited theorems are among those `tools/formal/check.sh` requires to
be closed. The C++ kernel has the float sort
and the integer lemma table as well, and `tests/architecture/formal_model.sh`
checks that its formers, primitives, float primitives, float and integer lemma
rows and evidence formers are the model's. The bridge lowers `float` and `double` onto the float sort where the
target is established, so claims of programs rest on it.

The integer lemma table of rule 19 (RFC 0033) is `IntFacts.v`. Its ten rows
use the properties of `Z.quot` and `Z.rem` (`quot_in_range`, `mul_quot_in_range`,
`quot_antitone_nonneg`, `quot_antitone_nonpos`, `quot_rem_wrap`). Each holds
in every interpretation (`int_row_sound`). The table has no other row
(`int_row_beyond`). The theorem `check_sound` covers rule 19 with them,
and `Audit.v` requires each closed.

M5 and M6 extend this gate with optional replay, whole-suite observation and
explicit build-plan capture and verification. Their implementation status and
separate closure conditions are recorded under the mechanized soundness model
above. A pass of G13 alone does not close either milestone.

Pass condition: `check_sound` with no hypothesis, audited closed by
`tools/formal/check.sh`. The replay gate additionally audits `ReplayAudit.v`
and builds the extracted executable from that audited model.

### Native kernel refinement (M7)

Rocq proves refinement, termination, soundness and consistency for the
interpreter running the captured kernel. All 24 obligations in
`tools/formal/audit/obligations.tsv` have proofs against their registered
statements. The proof of `check_holds` supplies the simulation of `check`
used by the four final theorems. M7 remains `PARTIAL` because interpreting
the source still relies on the correspondence boundaries below. M5 and
M6 have separate release checks. See
[KERNEL.md](KERNEL.md#source-bound-native-kernel-verification) and
[TRUST.md](TRUST.md#55-native-kernel-correspondence-m7).

| Link | State (`STATUS.md` legend or `obligations.tsv`) |
| --- | --- |
| Whole-file capture into `NativeKernelText.v`, 32 pinned identities | `IMPLEMENTED`, checked by `verify_native_source.sh` |
| Parse and overload resolution of the captured text, entry point `check` | `PROVEN` (`source-is-parsed`, `entry-point`) |
| Formal C++ execution (`NativeCxx*.v`) | `IMPLEMENTED`; adequacy for ISO C++ tested, trusted |
| Clang 22 x86-64 execution in `Builder::subtract` | `PARTIAL`. `constant_method_complete_inputs` covers every signed 128-bit pair with empty tables on one System V AMD64 layout. Execution includes the call to `clone` and the normal return. Overflow reaches the error handler. On success the interpreted method returns the same value without an exception. `coefficient_bytes` covers the inlined coefficient subtraction under its register and field conditions. The [object check](CI.md#native-kernel-refinement-checks-m7) matched 293 bytes and one relocation in the fresh and development builds. Nonempty trees, error construction and the path from the public entry remain open. |
| Refinement implies native soundness | `PROVEN` (`refinement-suffices`) |
| Model soundness and consistency | `PROVEN` |
| `refinement`, `termination` | `PROVEN` for every admitted call in the interpreter (`source_refinement`, `source_termination`) |
| `native-sound`, `native-consistent` | `PROVEN` in the same semantics (`source_soundness`, `source_consistency`) |
| Storage on return and unwinding | `PROVEN` for the four caller arguments (`source_preserves_storage`) |
| Interleaved buffers | `PROVEN` for the operations and disjoint storage described by `shared_history` |
| Shared container heaps | `PROVEN` in `container_replay` for sequences of buffer edits and borrowed-key erasures on two represented tables with a steady strict weak comparator. `fault_at` identifies the same first failing edit and matching earlier replies. |
| Linear fact storage | `PROVEN` in `published_facts` and `published_exits` for reservation, range-based copies from proof subobjects, live spans, translation, refutation and cleanup on fresh heaps for a linear step at the root or below matching universal introductions. |
| Linear root decision | `PROVEN` in `linear_root_sound` for the fresh heap projection starting from a callable input with linear root evidence. It validates the goal and checks each fact before copying it. A true decision implies model acceptance and semantic truth. Nine concrete comparisons with `check` cover decisions and final storage. |
| Linear evidence in caller storage | `PROVEN` in `linear_public_sound` for a callable input with linear root evidence, including aliases permitted by `callable`. It validates the goal, checks facts before copying and preserves the caller heap on return and unwind. For a publication, `published_linear_policies` aligns the argument bindings and guard state with the captured execution under allocator replay. Equality of both decisions for every input remains open. |
| Scope changes before checking evidence | `PROVEN` for the two pops in `pop_then_check` and the matching introduction in `enter_universal`, under their representation and input conditions |
| Matching universal prefixes | `PROVEN` in `published_stacks` for the two buffer passes constructed from a published goal and its evidence |
| Binder storage | `PROVEN` in `published_capacity` for the bound from the actual validator and in `published_buffers` for the full sequence of binder edits replayed through the evidence prefix |
| Allocation counters | `PROVEN` in `published_intervals` for the validation traversal and the matching evidence pushes on the guard heaps, with disjoint intervals and unchanged requests outside them |
| Public call and allocation | `PROVEN` in `published_execution` for the original parameter bindings, guards and construction, in `published_policy` for a common prefix schedule and in `replay_public` for rescheduling a returning call with fixed operand trials |
| Builder lookup | `PROVEN` in `compared_builder` for the three typed maps and represented trees when both searches return normally |
| Argument expressions in the two calls guarding publication | `PROVEN` for all permutations in `entry_argument_order` |
| Parameter initialization at the two guards | `PROVEN` in `validation_bindings` and `evidence_bindings` for every defined outcome after argument evaluation, and in `published_parameters` on both original guard stores |
| Arithmetic table construction | `PROVEN` in `float_order_sound` and `int_order_sound` for selected argument orders within the three builders, including the exact optional result on return, truth of each supplied row and storage-only exceptions |
| Arithmetic evidence at the public entry | `PROVEN` in `table_publication` for `NEFloat` and `NEInt` with selected orders in the outer checker frame, the dispatcher and the three builders. Type lists outside the decoding domain cannot supply a row. This theorem keeps the interpreter order inside the helpers. |
| Recursive argument evaluation | `PROVEN` in `recursive_publication` for the checker postcondition with any selected permutation at the 23 recursive calls, for all 19 evidence forms |
| Recursive arithmetic evidence | `PROVEN` in `nested_publication` from the public entry through the 23 recursive sites and all 19 evidence forms with a second order selection for the dispatcher, all three builders, twenty helpers and the three forwarding functions |
| Substitution in recursive evidence | `PROVEN` in `routed_publication` for the three premise constructors and all four traversal overloads with a third selection. `traversal_inventory` covers 43 direct calls, eight from the checker, four from the premise constructors and 31 from the traversals. |
| Argument evaluation with parameter initialization | `PROVEN` in `published_initializers` on both guard stores and in `combined_publication` with independent orders at the two public guards and all three recursive selections |
| Conditional elimination and induction | `PROVEN` in `branch_publication` with the selections from `combined_publication` and an additional selection at both rules. It covers both implications, extraction of the motive, recursive guard removal and predicate construction in both induction ranges. |
| Recursive type queries | `PROVEN` in `query_publication` at the three direct calls in `check_under` and during initial validation of the goal. The five indexed calls in `type_of_impl` use the term in the caller’s store to bound recursion. `live_publication` allows a separate order for nested validation across all nine evidence branches that invoke it. The three direct type queries in the linear system still use interpreter order. |

| Area | Results and remaining work |
| --- | --- |
| Checker and publication | The proof follows the captured `check_under` cases, including conditional elimination, linear arithmetic and induction. A published Acceptance contains the proposition checked in the caller's context. Invalidated handles and mismatched context revisions are refused. |
| Arithmetic | Integer and floating normalization, polynomial reading, multiplication and rendering, the linear Builder and certificate checks feed the checker proof. The two fact tables cover 10 integer and 59 floating rules. |
| Storage and unwinding | Copying, moves, lifetimes and storage requests use the platform's limits. Allocator refusal, excessive length and excessive array size have separate outcomes. Witnesses reach acceptance, rejection, exhaustion and a length failure. |
| Frame buffers | The captured methods and the checker agree on individual operations, including the result, updated elements, capacity bound and failures of reserve and push. A push that grows the array before copying an element uses ordered allocation counters within that call, including on failure. Successive reservations on one buffer share one allocator schedule through success or the first exception. Copying an indexed element into the same buffer and then popping it restores the contents and keeps the resulting capacity. One allocator schedule covers reservations, nonempty pops, clears and indexed copies across disjoint buffers, including failure of an element copy after array growth. The binder and premise stacks can feed `check_under` after both scopes close. A removed hypothesis cannot prove falsity in the empty context. For a matching sequence of universal introductions, validation starts with empty buffers, pops the binders and retains capacity through `clear`. Checking reuses this space without growing the array and restores the caller's context on normal return. One schedule covers both sequences of pushes and the intervening validation in the prefix replay. For the entire formula, a separate replay follows all binder paths, including existentials and siblings. It stops at the first exception or passes the retained array to the matching evidence prefix. The validator fixes the generation at `clear`. Both projections use one schedule with gaps for parameter cells and other work. Separate reruns of the public entry and its guards on that schedule agree with their original normal outcomes or report storage failure. The first failing operation in the complete run, other evidence paths, spans across mutations and other external arguments remain open. |
| Ordered tables | The heap proofs cover successor traversal, key cleanup on a throwing mapped constructor, insertion, removal and copy. Disjoint node storage gives the row bound and excludes sharing between owning tables. Rocq relates lookup, iterator endpoints, comparison, dereference and repeated erasure to checker operations on a represented map. Erasing keys borrowed from a second table preserves its nodes and references. For a key borrowed from a second table, `subscript_borrowed` preserves that table. On normal returns, both references name the same mapped value. A successful insertion invalidates stale checker references. A failed row request preserves the checker map. `borrowed_replay` derives the checker row grant from a successful node request. `subscript_write` relates writes of a supplied value and `paired_write` preserves joint placement. `subscript_placement` extends it given a disjoint block large enough for the new node. `paired_subtract` executes `subtract_wide` on both mapped references and `erase_zero` removes a zero row by borrowed key. `copy_then_subtract` runs the copy constructor and checks proposed blocks for the new cells. `grant_iff` characterizes the two-table allocator. `subtract_composed` derives the operands, replays the loop and proves the difference for every valuation. Allocation failure and coefficient or constant overflow discard the local table. `copy_then_report` includes the resolved overflow calls and return conversion. The earlier row decisions survive replay of the diagnostic request. If the string allocation fails, the local table is destroyed during unwinding. The physical allocator, storage outside the two tables and the enclosing call remain open. The three typed Builder maps and their trees use the captured comparator and agree on the row if both lookups return. Each search unwinds on a storage failure. Connecting their allocation histories, deriving the enclosing layout and composing mutations at all checker call sites remain open. |
| Evaluation order | `inventory` and `guard_counts` cover 950 direct call sites with at least two explicit arguments in resolved function bodies outside the heap interpreter. At 749 sites, `permuted_return` reproduces a normal interpreter return in every argument order when all live cells lie below the counter. This includes 227 sites with full outcome equality, 333 with at most one effectful argument and a failure classification, 36 involving moves, 96 using arithmetic `var` helpers, 19 reading through places with `*` or `->` and 38 additional sites using literal arithmetic or the captured falsity factory. All 19 calls to `validate_proposition` and 21 of the 24 to `check_under` are covered. `recursive_publication` proves the checker postcondition at every recursive call, including the three that build the induction base, induction step or existential premise and can throw. The general normal-return result remains open at these three and 198 other sites. `remaining_by_source` and `declaration_scope` locate these 201 sites in 46 callers across 12 files. `builder_groups` places 84 in `float_row_at`, 3 in `float_row_from` and 15 in `int_row`. `arities_and_counts` and `table_caller_covered` account for 136 of the 201 sites in 24 callers in the two arithmetic files. The dispatcher adds one site and twenty helpers add 33 to the 102 in the builders. `substitution_sites` and `premise_groups` account for 20 more in the substitution overloads and three in the premise constructors. Of the remaining 42, three are recursive. `branch_inventory` counts nine of the other 39 in the checker, the recursive natural guard and the predicate. `branch_publication` includes those nine. `sites_with_typing` counts 14 of the 39 when the five indexed calls in recursive typing are included. `scheduled_exit` preserves the replay in every compatible context. `mixed_publications` proves equality of the entire Acceptance when both runs publish. `live_publication` derives recursion bounds from the live evidence and propositions and selects the type-query order in all nine evidence cases with nested validation. `completed_live_check` excludes `Undefined` and `Terminated` at completion. The three direct typing calls in the linear system retain interpreter order. The remaining 25 have local contracts. These include four integer comparison sites and one site shared by floating addition and multiplication. These safety proofs permit storage failures when the order changes, so the general normal-return count stays at 749. The counts exclude member dispatch, default arguments and constructor initializer lists. Interleaving argument evaluation with binding outside the two public guards and the remaining exception orders are open. |
| External trust | The compiler, host ABI, standard library and adequacy of the source interpreter remain explicit in [the trust inventory](../tools/formal/audit/residual_trust.tsv). The release commit and its gate results remain to be recorded. |

Earlier evidence collected on `dev` at
`48ddae372c541bb81f3e4124782ed33519fefb42` includes isolated native builds
with GCC 14/C++23, ASan/UBSan and optimized builds. The recorded regressions
include 200,419 valid signed quotient/remainder pairs, 33,409 lookup
pointer/null comparisons, 19,360 integer/float typing configurations
(7,968/11,392), 5,374 substitution cases, 64,009 term and 2,916 type
comparisons, 530 recursive allocation-failure prefixes, 499 variant
comparisons, 41 allocation-free moves, 24 map insertion permutations and
four context admission allocation-failure prefixes. These are counts of
cases in separate fixtures, not a count of independent formal proofs or a
coverage percentage. Some fixtures use exact pinned complete sources, others
verified source excerpts and reconstructed declarations; unused normalizer
sections were discarded in the isolated typing/lookup builds. The native
typing snapshots were byte-identical across optimized and sanitizer builds.
The 480 unknown-float normalization checks still require the complete kernel
build.

The complete implementation scope is in `KERNEL.md` section 17.1. For closure,
require the actual-checkout evidence specified in
[CI.md](CI.md#native-kernel-refinement-checks-m7), together with the universal
native correspondence obligation in `TRUST.md` 5.5. Neither passing a finite
suite nor adding an entry to `Audit.v` is a completion certificate.

## V1 closure: adversarial testing (G14)

`IMPLEMENTED`. Every kernel rule, primitive and verifier check named in
`TRUST.md` 36.3 has adversarial tests and a mutation entry; there are 473
entries (`MUTATION_TESTING.md`). Persistent fuzz targets exist for kernel
proofs, terms, certificates and arithmetic, and for the recognizer, the
verification-interface decoder and the language server.

The audit's edges are tested exhaustively rather than by example, each refusal
attributed to its own case by source location and each accepted twin run:

- the sequence subset: every storage event against every view kind, every
  bound, alias, call form, unmodeled member and content invariant
  (`negative_sequence_generations`, `negative_sequence_boundaries` and their
  e2e twins; 328 refusals and 404 accepted twins, each proven and run);
- runtime validation: every admitted position, every route, write, call, alias
  and loop after which a validation's fact no longer holds, and every position
  and predicate no program can run (`e2e_runtime_validation_matrix`,
  `negative_runtime_validation_matrix`; 46 refusals and 21 twins run on valid,
  invalid and boundary input);
- trust reporting: the exact closure of 52 claims across every dependency kind
  and path, agreeing in the text report, the JSON report and the editor
  (`e2e_provenance_matrix`);
- normalization: 141 edge terms the kernel and the Coq model's normalizer both
  compute (`kernel_normalization_edges_test`, `formal_kernel_model`);
- arithmetic translation: 82 steps over every path of the translation, for
  which the kernel and the Coq model's translation build the same system,
  constraint for constraint and in order (`kernel_translation_edges_test`,
  `formal_kernel_model`);
- the checking rules: 106 verdicts, an acceptance and its near misses for each
  of the seventeen rules, on which the kernel and the Coq model's checker agree
  (`kernel_check_edges_test`, `formal_kernel_model`).

The matrices found one soundness defect, fixed with permanent regressions and a
mutation entry (`TRUST.md` 36.3: a span passed by value was not followed to the
storage it views).

The V1 closure audit (`TRUST.md` 36.4) then attacked the verified subset for
claims reported PROVEN and false at runtime, and attacked each fix again with
variants its regressions did not cover. Every defect it found is fixed with a
regression and a mutation entry.

The final cross-feature sweep (`e2e_v1_sweep`, `negative_v1_sweep`,
`fixtures/v1_sweep/`) runs every mechanism of the release together in one
three-unit program, verified, linked, run and erased in c++17, c++20 and c++23
with each unit's trust closure pinned exactly, beside 40 refused twins, each
one change from it that makes a claim false and each refused for the reason
and at the line it states, and it found the `std::array` trust-report defect
`TRUST.md` 36.4 lists last.

On the release candidate the full mutation suite catches all 349 entries, none
equivalent, and `ci-asan`, `ci-ubsan` and `ci-fuzz` are green ("Profiles on the
release candidate" lists the runs).

## V1 closure: correspondence TCB (G15)

`IMPLEMENTED` as a stated boundary. The Clang bridge, elaboration, obligation
construction and the erasure checker are trusted (`TRUST.md` 7 to 17, 29). They
are tested by positive tests, refused twins and mutation entries, and none of
them is verified. V1 states them as TCB wherever a PROVEN claim is described:

- the text trust report's `Trusted translation` line;
- the JSON report's `trusted_translation`;
- the editor's hover;
- `INSTALL.md`, "What a release claims".

Guarded by `e2e_trust_report_json`, `unit_trust_report_test` and
`lsp_verification_test`, and by `trust-translation-stated-text`,
`trust-translation-stated-json` and `lsp-hover-states-translation`.
Mechanizing the translation is not started, and it is not a V1 criterion.

## V1 closure: artifact provenance (G16)

`IMPLEMENTED` as a stated boundary. Verification interfaces are checked for
integrity, compatibility and staleness (`TRUST.md` 31.1). Every text and JSON
report that imports one states its provenance as unauthenticated. No claim
through a record is assumption-free (TCB-XTU-010).

Guarded by `e2e_cross_tu`, `negative_cross_tu` and `lsp_interfaces_test`, and
by `xtu-provenance-stated` and `xtu-import-not-assumption-free`. The checks
themselves are audited exhaustively on real interfaces whose records rest on
every kind of dependency: every line edited without its checksum, every cut at
a line and within one (`negative_interface_integrity`), and 61 edits of every
field with the checksum recomputed, each refused exactly where the field is
part of what was verified or of the configuration and staleness checks, and
accepted where it is provenance only (`negative_interface_fields`).

Interface provenance stays TCB: authentication is not implemented
(`TRUST.md` 32.2), and no ad hoc scheme stands in for it.

## V1 closure: stability (G17)

G17 applies to released versions. The [specification](SPEC.md) and
[grammar](GRAMMAR.md) for unreleased C++L 1.2.0 are drafts. Both can change
without a version bump. Kernel changes retain the semantic review and
versioning requirements of `KERNEL.md` 18.

The kernel and formal-core versions change only with the calculus
(`KERNEL.md` 18): 1.0.0 froze `cppl-kernel-0.9.0` and `cppl-core-0.9.0`,
existential quantification (RFC 0023) moves them to `cppl-kernel-0.10.0`
and `cppl-core-0.10.0`, the mathematical integers `@Z` (RFC 0026) to
`cppl-kernel-0.11.0` and `cppl-core-0.11.0`, floating point (RFC 0030) to
`cppl-kernel-0.12.0` and `cppl-core-0.12.0`, and its float lemma rows 23 to 50
to `cppl-kernel-0.13.0` and `cppl-core-0.13.0`, which 1.1.0 froze. 1.2.0 moves
them by the integer lemma table (RFC 0033) to 0.14.0, and by guarded natural
induction and the keyed observation (RFC 0036) to `cppl-kernel-0.17.0` and
`cppl-core-0.17.0`.

At release, remove the unreleased marker in `CHANGELOG.md`, mark both
documents frozen at the release version, update the freeze status above
and record both LF-normalized SHA-256 digests here. Changes to released
text require an RFC and a new version. The [CI check](CI.md) also checks
the kernel and core version names against the version header during development.

The release history and RFCs remain recorded in `CHANGELOG.md`. The M5/M6
mechanization record and M7 native refinement extend the kernel documentation
without redefining the source language or its grammar.

RFC 0037 introduced function invariants. [RFC 0039](rfcs/0039-specification-consistency.md)
reconciles the contract, arithmetic, storage and erasure rules in 1.2.0 without
changing the proof system or the interface format.
The verification semantics of 1.0.0 is `cppl-verification-9`, that of 1.1.0 is
`cppl-verification-12` and that of 1.2.0 is `cppl-verification-21`. The compiler
reads format 4 and rejects interfaces from builds with different verification
semantics (`SPEC.md` TUBOUND-005, TUBOUND-013).

## V1 closure: delivery

`PARTIAL`. On the release candidate, the release archive is built, tested and
installed on the one platform a release claims ("Profiles on the release
candidate"), and no ABI is guaranteed. Open: an archive that `release.yml` has
built, tested and attested from a pushed, signed tag at the release version checked by G17.

### Tested platform

What has been built and tested, and nothing else, is supported (`INSTALL.md`).

| Component | Tested |
| --- | --- |
| OS and architecture | Linux x86_64 (Ubuntu 24.04) |
| LLVM / Clang | 22.1.8 from apt.llvm.org, as CI and the release workflow install it |
| C++ standard library of compiled programs | libstdc++ of GCC 13.3, which that Clang selects |
| Compiler of C++L itself | Clang 22.1.8, and GCC 13.3 (`ci-linux-gcc`) |
| Standard modes verified | `c++17`, `c++20`, `c++23` (the suite names each) |
| Build | CMake 3.28, Ninja 1.11 |
| Formal model | Coq 8.18.0 |

| Not tested | Note |
| --- | --- |
| macOS, Windows | CI configurations exist (`CI.md`); no run of them has been validated, and no release archive is produced for them |
| Linux AArch64 and other architectures | never built |
| Other LLVM majors | not supported: the build accepts only LLVM 22 unless `LibClang_PREFERRED_MAJOR` is overridden (`cmake/FindLibClang.cmake`) |
| libc++ as the standard library of compiled programs | the sequence subset names no library's layout, but no libc++ run has been recorded on this platform |
| `-std=c++98` to `c++14` | `NOT STARTED` (see "C++ standard compatibility") |

### Profiles on the release candidate

The release candidate of 1.0.0 was `e2611d7`. Each run started from a clean clone of it,
in its own build tree.

| Profile | Where | Result |
| --- | --- | --- |
| `ci-linux-clang` | Ubuntu 24.04 image (`tools/ci/linux.sh clang`), Clang 22.1.8 | 200 of 200 tests pass |
| `ci-linux-gcc` | Ubuntu 24.04 image, GCC 13.3.0 | 200 of 200 tests pass |
| Release workflow | Ubuntu 24.04 image: `cmake --workflow --preset release`, then the record and checksum checks of `release.yml` | 200 of 200 tests pass; `cppl-0.0.1-Linux-x86_64.tar.gz` is packaged and matches its checksum; the record names `e2611d7` and a clean tree. Attestation and publication run only from a pushed tag, and have not run |
| `ci-quality` | native (below) | the format check and lint report nothing |
| `ci-asan` | native | 200 of 200 tests pass |
| `ci-ubsan` | native | 200 of 200 tests pass |
| `ci-fuzz` | native | all 9 searches of 200000 inputs pass with no finding; `kernel_terms` took 593 s and `kernel_proof` 265 s |
| Full mutation suite | native | all 349 entries caught, none equivalent, on `113c15a`. The candidate differs from it only in the fuzz searches' time limit and test preset, `CI.md` and the GitHub workflow, which no mutation build configures or runs |
| Formal model | Ubuntu 24.04 image, Coq 8.18.0 (`tools/formal/check.sh`) | 171 theorems checked, none resting on an axiom; 197 normalization edges, 83 float edges, 96 translations and 178 verdicts computed; 2 rows at the kernel's limits not stated. Run on the model and edge tables of `@Z` and `@N` (RFC 0026, `Domains.v`), of the derived rules of proof statements and automation (`Derived.v`) and of IEEE 754 binary arithmetic, its literal encoding, the kernel's evaluation and the float sort of the core (RFC 0030, `FloatRound.v`, `FloatOps.v`, `FloatEncode.v`, `FloatCell.v`, `FloatKernel.v`, `FloatFacts.v`, `FloatExamples.v`); at 1.0.0, 12 theorems and 85 verdicts |

The native runs are on Fedora 44 x86_64 with Homebrew's LLVM 22.1.8, whose
compiled programs use the libstdc++ of GCC 16.2. On the same host, GCC 16.2
built the sources of `20fdcf2` with the `ci-linux-gcc` settings, and all 201
tests passed. Neither is part of the tested platform.

### ABI

No ABI guarantee beyond Clang's own is made (**ABI guarantees: No**).
`e2e_abi_equivalence` shows, on the tested platform and in each standard mode,
three things. C++L metadata changes no mangled name, layout or calling
convention. Erased output links with ordinary C++ compiled by the same Clang.
Its code is identical to its hand erasure. That is evidence for this platform,
not a guarantee for others (`COMPATIBILITY.md`).

### Release

`INSTALL.md` covers two things:

- what a release archive contains, how to check its `.sha256` and its build
  attestation, and the release record;
- "What a release claims", which covers what a release guarantees, the trust
  closure a user inherits, and what it does not claim.

`tools/release.sh` and `.github/workflows/release.yml` build, test, package and
attest Linux x86_64 only. The release and every Linux CI job run on
`ubuntu-24.04`, the tested platform, rather than on whatever `ubuntu-latest`
names, so an archive never needs a newer C library or C++ runtime than the
platform it claims has.

---

# Definition of `PROVEN`

A Law may be reported as:

```text
PROVEN
```

only when:

1. its proposition is well-formed;
2. all required proof obligations have been discharged;
3. proof evidence is accepted by the trusted kernel or equivalent trusted foundation;
4. all dependencies and assumptions are known;
5. relevant unsafe dependencies are visible;
6. runtime semantics used by the proof are compatible with the executable semantics;
7. no unresolved obligation is being silently ignored.

A proven theorem may still depend on explicit trusted assumptions.

Those assumptions must remain visible.

---

# Example future status report

A mature build may eventually produce:

```text
C++L Verification Status

Source files:                  142

Laws:
  proven:                      518
  trusted:                       1
  unresolved:                    0

Proof dependencies:
  fully assumption-free:       503
  depend on trusted axioms:     15

Runtime:
  unsafe regions:                4
  runtime validation sites:     11
  unverified FFI boundaries:     0

Kernel:
  status: VERIFIED

Erasure:
  status: VERIFIED

C++ mode:
  c++23

Native backend:
  Clang / LLVM
```

That is the level of transparency C++L should eventually provide.

---

# Guiding rule

C++L must never confuse:

```text
designed
```

with:

```text
implemented
```

or:

```text
implemented
```

with:

```text
proven sound
```

The credibility of a proof-oriented language depends on maintaining those distinctions precisely.

## Abstract observation core

The core supports nominal abstract values and typed logical projections, with
independent malformed-evidence and substitution tests. The source decomposition
providers built on it are implemented and listed above, over proof parameters
and, through case splits on a runtime path, over values read from storage. The
language server offers only what
[Developer tooling status](#developer-tooling-status) lists.
