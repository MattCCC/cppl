# Proofs and quantifiers

[Implementation status](../STATUS.md#proof-system-status)

## Laws and proof declarations

The verified fragment is deliberately small: a Law states a modeled proposition
over built-in integer expressions, optionally under `expects`
preconditions, universally quantified over its parameters, over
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
A proof of the class names such a Law of its own object: `exact single(x);`
supplies the members, and only `x` is written (`e2e_class_law_evidence`).

## Universal and existential quantification

A proposition may also state explicit universal quantification,
`forall (T x, ...) { P }`, and implication, `P ==> Q`, in any of those same
places. The binders are ordinary C++ parameters Clang resolves, and they name the
innermost variables: a binder that shadows a parameter denotes the binder. A
statement written under such a binder means what it would anywhere else, so
`assume` and `rewrite` reach a goal however deeply it quantifies. An unnamed
binder cannot be spelled as an argument.

An equality available in the current scope can rewrite a whole `forall`,
including the index in a refinement guard. For example, given `n = m`,
`rewrite` can turn a goal over `Slot<n>` into one over `Slot<m>`. A following
`exact` can supply that universal proposition directly. The compiler checks
a named proof's arguments and premises before using its equality. If the
evidence needs a local binder, the compiler resolves it under that binder.
See the [checked derivations and regression cases](foundations.md).

`apply` can infer arguments by matching the conclusion against the goal.
An argument occurring only in a premise still needs an explicit value. `forall` and `exists` are formal only in that complete form,
so a program that spells its own `forall` keeps its own meaning. Implication is
`==>` and equivalence is `<==>`; `->` is always C++ pointer member access, so
`p != nullptr ==> p->ready` reads a member under its guard. A
parenthesized operand of a proposition's `&&` or `||` is a proposition of its
own, so `(x == 0u ==> r == 0u) && (x > 0u ==> r == 1u)` is a conjunction of
implications. A loop invariant
states a condition, or an implication, an equivalence, a conjunction or a
disjunction of them (`invariant (i <= n && (found ==> i < n))`), each lowered as a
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
`==>` lower onto the quantifier and implication the kernel already had, and added no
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
`h` proving `P ==> forall (unsigned i) { Q(i) }`, `exact h(3u);` can establish
`P ==> Q(3u)`. To establish `Q(3u)`, `apply h(3u);` leaves `P` as a subgoal.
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
logical equivalence `<==>` lowers to both implications, using those same rules.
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
`&&`, `||`, `==>` or `?:` whose operands owe definedness states each operand's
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
than finds as stated, such as a callee's `(s == 0 && e != button) ==> r == 0`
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

## Local evidence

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

C++L 1.2.0 adds two forms, in proof bodies and in the bodies of mathematical
Laws alike (`GRAMMAR.md` 5.10, RFC 0061). `let h = e;` writes no
proposition: `h` names the one the checked evidence `e` establishes at its
arguments, and the binding is then checked exactly as `let h : P = e;` is for
that `P`, with the same obligation and evidence (`PROOF-018`, `SCHEMA-077`).
`let h = { ... }` is refused, because a body proves a written proposition.
`let s : D = init;`, `D` a mathematical type, binds a value: the statements
after it read `s` as `init`, substituted without capture; it states nothing,
adds no rule, has no runtime storage and leaves no trace in the program, the
VIR or the certificate except through the propositions that mention `s`
(`PROOF-019`, `SCHEMA-078`). `e2e_proof_bindings`, `negative_proof_bindings`,
`e2e_math_proof_bindings` and `e2e_math_value_bindings` drive them.
`const` keeps its C++ meaning and begins no proof statement.

## Contradiction and case omission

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

## Decomposition providers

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

## Induction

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
checks erasure in C++17, C++20, C++23 and C++26. `negative_induction` rejects the same
proof without its step, a supposed machine upper bound on the predecessor and
induction on `@Z`. The short form with another parameter in scope is covered
by `e2e_integer_domains`.

## Mathematical domains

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

`domain_literal_signs.cpp` checks machine negation before explicit lifts,
the boundary at 2^63, the largest unsigned 64-bit literal and a natural
map key in C++17, C++20, C++23 and C++26. `negative_integer_domains_adversarial`
rejects the opposite claims, a false postcondition and a negative natural
key. The compiler and standalone Clang both run the positive program.

The mathematical collections `@Seq<T>`, `@Set<T>` and `@Map<K, V>` are `IMPLEMENTED`
for the observations and equality in RFC 0036 and `SPEC.md` CXXTYPE-005, CXXTYPE-006,
CXXTYPE-015 and CXXTYPE-016. Clang identifies the declarations of `size`, `at` and
`contains`. A sequence read needs an index within bounds. A map read needs evidence
that the key is present. Every argument must satisfy its declared type, including
refinements and nested domains.

## Collection observations

A sequence binder supplies a nonnegative length and the membership of each element
in bounds. A set or map binder supplies a finite enumeration that covers every present
key and lists only valid, present keys. A map also supplies the membership of values at
those keys. `unit/collection_membership_test.cpp` checks the generated propositions
in both directions, including their quantifier scopes. These checks do not prove a
correspondence with a concrete container. A witness may list a key more than once.
Its length therefore cannot supply a set or map cardinality. The test
`e2e/finite_support.sh` checks ordinary and parametric witnesses, numerical
bounds and attempts to cover an entire infinite domain. Typed Laws can also
construct collection values under SCHEMA-085 and COLLECTION-002. The test
`e2e/collection_constructions.sh` checks their observations.

Equality compares observations, including those inside records, arrays, pairs, tuples
and the active alternative of a sum. Equal keys give equal results. Equal sequence
lengths alone do not suffice. The compiler refuses a type with no defined equality or
an expansion exceeding depth 32 or size 4096. A written proof can use `rewrite` on
observations and must establish the membership of its arguments. Collections have
no cases, components or induction principle. See `fixtures/mathematical_collections.cpp`,
`fixtures/collection_laws.cpp`, `fixtures/refinement_collection_membership.cpp`,
`fixtures/collection_proofs.cpp` and the refusals in `negative/integer_domains.sh`.
