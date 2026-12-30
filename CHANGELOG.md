# Changelog

All notable changes to CPPL, including the C++L language, are recorded here. A release's guarantees are
stated in [`docs/INSTALL.md`](docs/INSTALL.md), "What a release claims", and its
evidence in [`docs/STATUS.md`](docs/STATUS.md), "V1 closure".

## 1.2.0 (unreleased)

"Production-Ready Mathematical Foundation", in development
([`docs/ROADMAP.md`](docs/ROADMAP.md#120---production-ready-mathematical-foundation)).
It extends 1.1.0's verified subset and its proof system, and amends the language
specification and the kernel calculus through the RFCs below. The specification
and grammar remain open to changes until release. The
kernel is `cppl-kernel-0.19.0`, the formal core `cppl-core-0.19.0` and the verification
semantics `cppl-verification-29`. The compiler rejects older interfaces and
ignores older proof-cache entries. Interface format 6 records definitions
for comparison across translation units. Rebuild interfaces before linking.
It preserves the originating
function and physical call offset for each runtime validation. Distinct calls
that share a location through `#line` remain distinct in imported contracts.

The project is now presented as CPPL, the verification platform, while C++L
remains the name of its C++ language extension. Executables, flags, file
extensions, APIs and formats are unchanged.

For negative variable divisors the kernel now bounds the signed remainder
strictly between the divisor and its mathematical negation. Rebuild evidence
because the two additional disjunctions change certificate positions.

A value divided by itself is now proven to leave the remainder 0 and, where
the value is not zero, the quotient 1 (`v % v == 0`, `v / v == 1`). The
integer lemma table gains rows 10 and 11 for it, each proven in
`formal/rocq/IntFacts.v`, so the kernel and the formal core are now 0.19.0.
The division itself still owes its nonzero divisor.

Verification interfaces now distinguish Clang's effective RTTI and C++
exception modes independently in C++ and Objective-C++. Rebuild producers
and consumers with matching settings. The RTTI model
covers class identity and pointer cast outcomes for known complete objects.
The Linux integration tests
exercise JNI, Node-API v8 and freestanding WebAssembly. Trust reports list
native entry points separately from the contracts checked on their bodies.

The [C++ source profile](docs/STATUS.md#c-standard-compatibility) now covers
C++98/03, C++11, C++14 and Clang 22's C++26 mode alongside C++17/20/23.
Simple proofs no longer generate unused case templates. Formal names
such as `nullptr` follow the selected language mode. The Linux profile
tests native linking, object equivalence, proof erasure and interface
isolation across the matrix. C++26 also joins the verification matrix,
`cppl-dev doctor --matrix` and MCP. Memory profile reports and certificate
replay distinguish C++26 models from C++23 models under [RFC 0044](docs/rfcs/0044-cxx26-model-configuration.md).

Native C builds accept a C standard on `.c` and `.i` inputs. Shared
header erasure accepts separate C and C++ standards. A native C input
alone can no longer produce C++ verification metadata through a `.cpp`
filename or silently ignore a contract import during compilation. The
C ABI suite runs Clang and GCC
clients against static and shared libraries on Linux x86-64.

The supported Objective-C++ profile
uses Clang 22 and GNU libobjc on Linux x86-64 in C++17, C++20, C++23 and C++26.
Text and JSON reports identify the units and restrict checking to verified
functions, laws and proof declarations. Native Objective-C and ARC remain
unchecked. Apple targets use Clang's deployment triple for analysis and
interface identity. Release validation still requires Foundation and Swift
on macOS and Swift on an iOS simulator.

The verifier now rejects unmodeled assembly exits and possible changes
to untracked parameters across unsafe boundaries. Rebuild verification
interfaces before reuse. The [FFI contract checker](tools/cppl-vir/README.md#check-an-ffi-contract)
matches C17 and C++20 scalar prototypes and contracts against definitions,
replayed evidence and reproduced native objects.

[RFC 0039](docs/rfcs/0039-specification-consistency.md) clarifies function invariants,
result contracts, pure definitions, storage reuse, explicit validation and
erasure. The revision preserves existing rule identifiers and proof semantics.

The compiler now enforces the operand positions for `validate<R>(value)`
in RUNTIMECHECK-019. For example, assigning the result to an existing
variable or discarding it as a statement is refused. Initialize a Boolean
local or use the validation as a condition.

Verified bodies can throw from a conditional expression, including in
initializers, assignments, arguments and control conditions. The verifier
tracks writes made while computing the exception object, recognizes typed
handlers that catch a local scalar throw and reads computed `noexcept`
specifications from Clang's canonical function type. Verified handlers
can catch floating-point exceptions by type. Reading the parameter now
produces the diagnostic required by EXCEPTCONCUR-008.

Full memory safety (RFC 0031) is 1.3.0. The concurrency model, casts and
`typeid` tests with unknown dynamic types, `long double`, unsupported math functions and `<cfenv>` stay refused by
name. 1.2.0 is ready for evaluation and for proofs alongside existing tests, not yet as
the only assurance for production code (`README.md`, "Status").

### Language and proof system

- A typed Law read in numeric form keeps a scalar choice with total arms in
  place, selected by its decided guard, so `min` and `max` written with `?:`
  or `branch` prove as meet and join (SCHEMA-032, SCHEMA-068). A universal
  premise kept beside its instances is read as truth there; past an
  observation bound the Law is read as before. A finite `@Set<T>` over a
  rigid element type keeps the element's level, and a guard testing
  membership in it needs the explicit equality decision (SCHEMA-028,
  SCHEMA-031).
- `expects` and `ensures` may each be written several times (CONTRACT-024,
  RFC 0065), in the order every `expects`, `invariant`, every `ensures`,
  `decreases`. The clauses of one kind mean their conjunction in source order;
  each is read and checked at its own location, a caller owes each
  precondition as its own obligation whose diagnostic names the clause, and a
  Law's premise conjoins all of its `expects` clauses. `invariant`, `proves`
  and `decreases` stay single, and a clause out of order is refused with the
  order named.
- A proposition written as a comma expression is refused at the comma
  (SPECEXPR-009): in `expects`, `ensures`, `proves`, `invariant`, the `where`
  of a refinement, the body of a quantifier, `assume` and `let`, however many
  parentheses enclose it. This refuses programs that release 1.1.0 accepted.
  It read `expects (P, Q)` as the value C++ gives the expression, so it stated
  `Q` alone: nothing false was proven, but `P` was neither required nor
  shown. Write `expects (P && Q)`, or `expects (P) expects (Q)`. A comma in an
  operand, `(a, b) == c`, an overloaded `operator,`, and the commas between
  arguments, binders, the components of `decreases` and the premises of a
  mathematical Law are read as before (`negative_comma_propositions`).
- A proof statement or an omitted case refused for the premise of a Law names
  each `expects` clause of that Law it does not establish, by its place, and
  `apply` with no statement after it says whose premise the open goal is
  (CONTRACT-024, PROOF-016). A Law proven by its own body is called a law in
  every diagnostic and report, never a proof, and is refused once; a circular
  proof is told the cycle, and one that only waits for it is not called
  circular (LAW-001, PROOFSRC-007). `let h = L;` of such a Law with a premise
  states the premise too; it stated the conclusion alone, which `L` does not
  prove, and was refused (PROOF-018). Verification results change: such
  bindings are accepted, and a case omitted in the body of a Law has a new
  obligation identity.
- In contracts and concrete Laws the members of a mathematical collection,
  `s.size()`, `s[i]`, `s.at(i)`, `set.contains(x)`, `map.contains(k)`,
  `map[k]` and `map.at(k)`, are the intrinsics `size`, `at` and `contains`
  written on the collection: the same requirement, obligations and
  certificate as the functional spelling; any other member is refused by name
  (CXXTYPE-006, `e2e_collection_member_calls`).
- A concrete Law owes its premise well defined before it is assumed, each
  `expects` clause under the clauses before it (CONTRACT-024, SPECEXPR-007).
  An existential whose binder is no integer, such as a sequence, is defined
  where its body is defined at every value or at some value of the binder
  (SPECEXPR-008): no term names a sequence, so the "some value" form alone
  refused well-defined premises of the shipped library for want of a witness.
- `__builtin_expect(e, c)` in a verified body or clause is the value of `e`
  (ARITH-019), where `c` is an integer constant expression that does in the
  call what it does as a constant; the call was refused as an unmodeled
  function before (`e2e_builtin_expect`).
- `verified` on a friend declaration, `friend verified int f(...)` or
  `verified friend int f(...)`, is refused by name: the contract stands on the
  function's declaration in its namespace (SPEC D.5). The first form reached
  Clang as a type named `verified`, the second as a member function it could
  not resolve. Contract clauses on every other declarator form are verified
  in C++17/20/23 (`e2e_clause_placement`).
- A verified function is read past what the brackets of its declaration hold.
  Parentheses, braces or a comparison in the template arguments of a return
  type or of an explicit specialization, `Is<(2)>::type f(int x)`, parentheses
  around the name, `int (f)(int x)`, an attribute after it, a condition of
  `explicit`, and brackets in the head of a class or a namespace,
  `struct alignas(8) S`, made the declaration be refused, mostly by an error of
  C++ in the text left over (`negative_bracketed_declarators`).
- An explicit instantiation of a verified template may leave its arguments to be
  deduced, `template int f(int);`, name one of several overloads, and have its
  name in parentheses; each was refused, by an error that named a generated
  variable or as "not instantiated". A refinement among written arguments is
  refused where it is written, also in parentheses (STDMODEL-020). One in the
  type that is declared, `template Small f<int>(int);`, is owed by the body.
  Still refused is a qualified name with arguments that two templates of the
  namespace fit, `template int n::f<int>(int);`: write it inside the namespace,
  or without the arguments.
- A comma between template arguments, `f<a, b>(c)`, separates neither two
  components of `decreases` nor two arguments of a proof; such text was cut in
  two there and refused.
- A Boolean `b` is known from a comparison of the converted `!b` with a
  constant. `if (__builtin_expect(!!(!b), 1))` and
  `expects (static_cast<int>(!b) != 0)` said nothing of `b`, so a contract that
  rests on it was refused (`e2e_builtin_expect`).
- A clause that a proof or a Law does not take is refused once, where it stands:
  a second `proves` was reported as a missing body, and `invariant` on a Law by
  Clang as an unknown name. A second `decreases` is told to list the components
  of its measure in one clause, no longer to join them by `&&`.
- An override that requires more or guarantees less than the function it
  overrides is explained over its own parameter names, `result` and the
  values a written parameter holds after the call, not "binder 1".
- Proof automation reads `T(a) == T(b)` of two Booleans converted to one
  integer type as their equivalence, and `T(a) != T(b)` as their opposition:
  where one side's value is known, the other's follows, with evidence the
  kernel checks (case analysis, equality elimination and linear arithmetic).
  The shipped Law `getElem?` injectivity, whose premise compares two bounds
  as `int`s, is well defined again. Verification results change: more
  contracts and Laws are proven.
- A refused existential goal now says which witnesses were tried: the
  binder's type, the closed values, the number of terms the goal and its
  premises name, and the search bounds (24 candidates for one existential, 48
  in all); for a type with no closed term and none in scope, that nothing
  could be tried.
- A clause that reads a `const` pointer parameter, `p == nullptr` or
  `p != nullptr ==> readable(p)` with `const T* const p`, is verified: the
  read that drops the top-level `const` is no longer refused as an implicit
  conversion (`e2e_pointer_clauses`). A member read through the pointer in a
  clause, `p->ready`, stays refused by name.
- `let h = e;` binds the proposition `e` establishes at its arguments,
  computed from the evidence and checked as a written one (PROOF-017,
  PROOF-018, RFC 0061); `let h = { ... }` is refused. Its obligations and
  evidence are those of `let h : P = e;`. A `let` annotation now ends at the
  first `=` that is no part of `<==>`, and a name already bound in the proof
  is refused (`e2e_proof_bindings`, `negative_proof_bindings`).
- `let s : D = init;` with a domain written with `@` names a term in the proof
  of a C++ proposition: the statements after it in its block read `s` as
  `init`, which must have the type `D` itself (PROOF-019). It emits no step,
  so the evidence is that of the proof with `init` written in place of `s`,
  and every statement that reads `s` owes the definedness of `init` where it
  stands. It replaces the refusal "the value binding is not supported in this
  proof yet".
- A comparison of two integers and its complement are one proposition when a
  proof statement converts evidence: `assume h : !(x >= 5u);` closes the goal
  `x < 5u`, and `a > b` reads as `b < a` (PROOF-020). The conversion is a
  linear-arithmetic lemma the kernel checks, instantiated at the operands; a
  floating-point comparison is not its complement
  (`e2e_complementary_orders`). Verification results change: proofs refused
  before are proven.
- `cases b { true => { ... } false => { ... } }` splits a `bool`, or any
  Boolean expression, into its two values: the `true` arm has the subject as
  its fact and the `false` arm its negation; a label twice or a missing label
  is refused (SPEC 20.1, GRAMMAR 5.9, `e2e_bool_cases`). It was refused as an
  unqualified label before.
- `<cppl/algebra.hpp>` states algebraic properties, structures from semigroups
  to rings, lattices and Boolean algebras, and preorders, partial, total and
  equivalence orders over explicit operations. Their Laws (cancellation,
  unique inverses and units, ring sign rules, lattice idempotence and order,
  complement uniqueness and more) are proven once, with no trusted premise,
  and apply at any carrier by an ordinary call; integer and natural instances
  are included.
- `<cppl/algebra.hpp>` also derives the lattice of an order. A partial order
  with least upper and greatest lower bounds (`join_of`, `meet_of`) has an
  associative, commutative and absorptive join and meet, a least element is
  the identity of the join, and meet Laws are the join Laws of the converse
  order. `order_lattice`, `order_join_monoid` and `order_bounded_lattice` are
  proven once for every carrier.
- `<cppl/algebra.hpp>` adds fields and ordered rings. In a field the inverse
  of a nonzero value is unique and involutive, the inverse of a product is
  the product of the inverses, a nonzero factor cancels and a product of
  nonzero values is nonzero. In an ordered ring every square and one are
  nonnegative, a sum of nonnegative values is nonnegative, negation reverses
  the order and a nonnegative factor preserves it. The integers are proven an
  ordered ring.
- `<cppl/collection_algebra.hpp>` adds collection Laws. Finite sets of
  integers are equal when they have the same members. The subset order is a
  partial order, and union, intersection and difference are specified by
  membership. Any union and intersection form a distributive lattice, and
  union with the empty set forms a commutative monoid. Both results come from
  the abstract order Laws. The header also proves difference laws and subset
  characterizations. Sequences are equal by length and elements. A client
  reaches set and sequence statements through the same abstract Law.
- `<cppl/vector_algebra.hpp>` lets vectors inherit the algebra of their
  elements. For sized vectors under operations specified by their reads, a
  semigroup, monoid, group, ring, lattice or distributive lattice of the
  elements gives the same structure of the vectors, for every dimension.
  Integer vectors form a ring by one call, and abstract Laws such as
  `group_cancel_left` and `ring_zero_absorbing` then apply to them.
- `<cppl/multiset_algebra.hpp>` states multisets as finite maps to their
  counts. The sub-multiset order is a preorder, antisymmetric up to the same
  counts, and the same counts form an equivalence. A sum specified by its
  counts is commutative, associative, has the empty multiset as identity, is
  monotone and cancels, all up to the same counts.
- `<cppl/sequence_algebra.hpp>` states the Laws of the sequence
  constructions for every element type: the sizes of `concat`, `update`,
  `reverse` and `transform`, the reads of `update` and `transform`, `update`
  twice and at its own read, `reverse` as an involution, and `transform`
  over `concat`, `reverse` and `update`.
- `<cppl/matrix_algebra.hpp>` lets matrices `@Sized<@Sized<T,m>,n>` inherit
  the abelian group, commutative monoid and ring of their elements under
  pointwise operations, by invoking the vector Laws at the elements and at
  the rows.
- `<cppl/set_algebra.hpp>` states the Laws of the finite set constructions
  for every element type: membership of `set_union`, `set_intersection`,
  `set_difference`, `insert`, `erase` and `filter`, union and intersection
  commutative, associative, idempotent, absorptive and distributive, the
  difference of a union, and `insert`, `erase` and `filter` over the others.
- `<cppl/map_algebra.hpp>` states the Laws of `put`, `erase` and `keys` for
  maps of counts over every key type with an equality decision; integer
  keys take `lambda(@Z p, @Z q){decide(p == q)}`.
- `<cppl/rational.hpp>` defines the rational numbers as the quotient
  `Rational` of fractions, with `rational(n)` for an integer and
  `rational_fraction(n, d)` for `n / (d + 1)`. Its Laws state a dense
  Archimedean ordered field: sum and product with their identities, inverses
  and distributivity, no zero divisors, cancellation, the existence of every
  quotient by a value other than zero, a strict total order kept by sums and
  positive factors, and the integers inside with their order and arithmetic.
  All are proven without assumptions. `@Q` stays refused; the header gives the
  type an ordinary name (RFC 0064, SCHEMA-086 to SCHEMA-088, SCHEMA-096).
- The mathematical library renders implication as `==>`. Its Laws and their
  evidence are otherwise unchanged.
- `<==>` no longer associates: `a <==> b <==> c` is refused at the second
  `<==>` and needs parentheses, in contracts, Laws and mathematical units
  alike. When a formal connective joins two operands, an operand holding the
  C++ conditional operator or an assignment outside brackets is refused at
  that operator until its C++ expression is parenthesized, because C++ binds
  those more loosely than `||` and the two readings differ (FORALL-003,
  GRAMMAR 33). A refused proposition is now reported at the token it is about.
- A clause in C++ syntax reports an equivalence chain, a loose C++ operand of
  a connective, an empty or repeated quantifier binder, an empty proposition
  and unbalanced delimiters as
  syntax errors (`cppl-syntax`), the category a mathematical unit gives the
  same defects; they were reported as unsupported semantics.
- Mathematical units read `e[i]`, `m[i][j]`, `m[i, j]`, `e.m` and `e.m(args)`
  on any postfix receiver, and a mathematical Law may write several `expects`
  clauses, whose premises form one list in source order (GRAMMAR 3.1).
- `==>` and `<==>` are the only spellings of implication and equivalence.
  1.1.0 spelled them `->` and `<->`, so a program verified by it that states
  either has to be rewritten. In every clause `->` is C++ member access, also
  unparenthesized beside a connective (`p != nullptr ==> p->ready`), and a
  mathematical unit has neither token. The rules that took both spellings
  during development, the member-group test of GRAMMAR 29 and the rule against
  mixing them in one clause, are gone (FORALL-002, FORALL-003, RFC 0060).
- Schema units convert the value of any expression with `@N(e)` and `@Z(e)`,
  as in `@Z(n) == toInt(n)`; a numeral keeps its literal (GRAMMAR 3.1).
- Two finite indices with equal values give equal results of one function in
  a numeric Law, because each index is its natural value (SCHEMA-029). Such
  laws used to fail with no relation between the two calls. A subtype binder
  may now have any ordinary value type or a rigid carrier, not only a scalar
  one (SCHEMA-031); propositions, functions, sorts, pairs and nested subtypes
  are still refused (`unit_math_domain_test`, `e2e_math_domains`).
  Verification results change: more Laws are proven.
- An existential over a natural or finite index may observe the index through
  a call, such as `exists(@Fin<n> i){f(i) <= f(i)}`. The observation stands for
  any value of its type, bound and congruent with other calls of the same
  function, under the witness (SCHEMA-068). Such Laws used to stop at
  "expected scalar finite index property" (`e2e_math_types`). Verification
  results change: more Laws are proven.
- A Law over a quotient may bind functions over `bool`, `@N` and `@Z`
  (SCHEMA-031), such as `law l(Q a,Q b,@Fn<@Z,@Z> f) expects(a == b)
  proves(f(lift(a)) == f(lift(b)));`. Each call is observed, related to the
  other calls of the same function only by congruence. Such Laws used to stop
  at "expected earlier quotient"; other binders beside a quotient are now
  refused by name (`e2e_math_types`). Verification results change: more Laws
  are proven.
- Equality at a rigid type now follows congruence: equal arguments give equal
  results of one function, below further applications and at either end of a
  chain of premises (SCHEMA-029). `law twice(@Type T,@Fn<T,T> f,T x)
  expects(f(x) == x) proves(f(f(x)) == x);` used to stay unproven. Injectivity,
  another function and other arguments still prove nothing (`e2e_math_types`).
  Verification results change: more Laws are proven.
- Scalar Laws, quotient relations and lifts convert any value with `@Z(e)` and
  `@N(e)` (SCHEMA-027): `@Z(e)` of a natural is `toInt(e)` with the same
  certificate, `@Z(e)` of an integer and `@N(e)` of a natural are `e`. The
  partial `@N(e)` of an integer is refused there by name, as the scalar
  certificate cannot carry its bound (`e2e_math_types`). The scalar encoder no
  longer maps the withdrawn `->`.
- Typed Law units declare quotients over pairs, functions and subtypes, and
  over scalars with a quantified relation (SCHEMA-086 to SCHEMA-088, RFC
  0064). Equality at a quotient is its relation, a value of it is observed
  only by equality and its lifts, and the declaration proves the relation an
  equivalence and each lift independent of the representative as Laws of the
  unit. `pair(a, b)` constructs a pair (`e2e_typed_quotients`). Verification
  results change: more Laws are proven.
- An earlier Law with a written proof proves a claim of a typed quotient or
  lift when it has exactly the statement of the claim (SCHEMA-096, RFC 0064).
  Fractions, whose equality is transitive only by cancelling a denominator, are
  now a quotient with addition and order as lifts. The refusal of an unproven
  claim describes the Law that would prove it, and later Laws cite the claims
  by name. The names of all claims are taken: a definition named
  `twiceIndependent` beside a definition `twice` over a quotient, or an
  ordinary Law named `plusIndependent2` beside a lift `plus` of two quotient
  parameters, used to be accepted and is now refused (SCHEMA-040,
  `e2e_typed_quotients`, `negative_typed_quotients`). Verification results
  change: more Laws are proven, and such names are refused.
- A refusal in a mathematical declaration names a construct without a
  spelling of its own by its kind, such as "at the index expression", instead
  of "at ''".
- Two finite indices with equal values are one index in every typed Law, not
  only in a numeric one: `value(i) == value(j)` proves `f(i) == f(j)` for any
  result type, `p(j)` from `p(i)`, and `value(g(i)) == value(g(j))` for a
  dependent `g`, also when the chain of value equations passes through an
  index of another bound (SCHEMA-029). Such Laws used to stop at "typed Law
  is not proven" (`unit_evidence_test`, `e2e_typed_laws`). Verification
  results change: more Laws are proven.
- Typed Laws with strict order, literals or `toInt`, such as transitivity of
  `<`, `i < n ==> i != n` or `value(i) != n` for a finite index, are proven
  through the first-order reading when the structural one does not prove
  them (SCHEMA-068, `e2e_typed_laws`). Verification results change: more
  Laws are proven.
- A Law over `@N`, `@Z` or `bool` parameters reads `expects(a < b, b < c)`
  as two premises even when neither is named. It used to be read as the C++
  comma operator, which kept only `b < c`, so such a Law was refused or
  stated less than written (SCHEMA-015, `e2e_typed_laws`). Verification
  results change: such Laws are proven.
- A typed Law over a `bool` parameter is proven by its two cases, the
  decisions of true and of false, when no other reading proves it: `P(b)`
  follows from `P(decide(true))` and `P(decide(false))`, and every Law over
  several `bool` parameters from all their combinations (SCHEMA-007,
  `unit_evidence_test`, `e2e_typed_laws`). Verification results change: more
  Laws are proven.
- The extracted reference checker no longer takes three typed readings from
  the C++ reader alone. It splits a `bool` Law over propositions and
  predicates into its cases again and matches them with the proven goal
  (`case_split_check`), recomputes the guards in scope at every read with a
  guard witness (`gcheck`), and decides again a Law over finite indices
  linked by the equations of their values (`index_check`), each proven sound
  in `TypedLawReplay.v` (SCHEMA-007, SCHEMA-076, SCHEMA-029,
  `formal_coq_typed_replay_boundary`). The witness of a read whose collection
  or index is itself read, as in `m[i][j]`, stays with the C++ reader.
  Verification results are unchanged; the reference checker refuses evidence
  whose declaration does not state what was proven.
- The evidence reader checks the `induction` and `instance` edges. An
  induction over `@N` or over an inductive type with one constant and one
  self-typed successor closes `forall x, P(x)` only from its base case and
  its step among the premises in force; a premise instance closes the goal
  only when the premise at the written terms, each of its binder's type, is
  the goal. The extracted reference checker decides both edges again
  (`terminal_check`, proven sound in `TypedLawReplay.v`), a premise at a
  literal included (SCHEMA-089, SCHEMA-091, `unit_evidence_test`,
  `formal_coq_typed_replay_boundary`, `formal_coq_math_selected_facts`).
  Verification results change: Laws proven by `induction` and by a written
  instance of a premise are proven.
- The extracted reference checker decides a typed Law over a quotient again
  (`quotient_check`, proven sound in `TypedLawReplay.v` over the reading of a
  quotient as its carrier). It refuses such a Law unless earlier claims, in
  either reading of a typed Law, state the relation an equivalence and each
  lift used independent of the representative, and refuses a quotient value
  observed other than by equality or a lift, also in a node that it otherwise
  leaves to the C++ reader such as a `match`, a quotient type inside another
  type and a written `quotient_eq` (SCHEMA-086 to SCHEMA-088,
  `formal_coq_typed_replay_boundary`, `formal_coq_typed_quotients`).
  The evidence reader reads a quotient Law's definitions before its
  statement and types `pair(a, b)`. Verification results are unchanged.
- The extracted reference checker decides a typed Law again that concludes
  the equality of two sequences from equations and universal premises
  (`sequence_check`, proven sound in `TypedLawReplay.v`). It refuses the Law
  unless the sizes and the reads below both sizes are equal by its premises,
  whatever goal the evidence proves (SCHEMA-060,
  `formal_coq_typed_replay_boundary`, `formal_coq_math_sequence_equality`).
- The automation instantiates a universal premise for a conjunct that does
  not read all of its binders: an unread binder takes a parameter of its
  type, and none is invented when no parameter has that type (FORALL-001,
  SCHEMA-009, `e2e_typed_laws`). Verification results change: more Laws
  with such premises are proven without a body.
- `exact` accepts evidence that concludes the goal behind premises, such as a
  Law with an `expects` clause, and establishes each premise where it stands,
  exactly as `let` does with the same evidence (PROOF-012, PROOF-016). It used
  to refuse such evidence even with every premise named in scope, while `let`
  and the refinement membership of an argument were accepted. A premise not
  established there is refused by name (`e2e_exact_premises`,
  `negative_exact_premises`). Proofs accepted before are unchanged.
- An integer or `bool` element read at a term of a local array, a local
  `std::array` or an array a reference designates now holds the element its
  index selects, and a write at a term keeps every other element's value where
  the indices differ (STORAGE-010). Such a read was an unconstrained value, so
  contracts such as `result == a[i]` or `result == j + 1` after `a[i] = 7` went
  unproven (`e2e_element_values`, `negative_element_values`). The index still
  owes its bound. Verification results change: more contracts are proven.
- Statements and labels marked `[[likely]]` or `[[unlikely]]` are verified as
  the statements and labels they mark (DECLCOVER-021); they were refused. Any
  other statement attribute is refused by the attribute it names
  (`e2e_likelihood_attributes`, `negative_likelihood_attributes`).
- Qualified proof references and unqualified evidence lookup respect
  namespace and class scope. An inaccessible proof or trusted Law can
  no longer supply evidence merely because its name is unique in the unit.
- Variant case labels use the value of the integer literal. Spelling
  the same index twice in different bases is a duplicate case.
- Quantifiers retain refinements on nested record fields. Existential
  proofs can use whole records, projections and solutions of linked
  arithmetic equations. Automatic induction can prove a quantified
  property of a selected witness. Dependent record parameters and
  results carry their bounds across verified calls and interfaces.
- Mathematical collections keep the indices of refined elements, keys
  and values, including earlier integral binders and different applications
  of one family in a map. A symbolic bound can call a total pure scalar
  definition, including a static member or an unguarded verified function.
- Guarded pure calls in collection bounds owe their preconditions at the
  selected arguments. Refined parameters also impose their domains on
  direct specification calls. Regenerate verification interfaces and caches.
- Fixed the scope of quantified variables in contracts that bind pure
  application results. These results can supply dependent collection
  bounds in contract clauses at fixed arguments.
- Verified code can use local closure aliases, named lambda calls and
  chained RTTI observations on known live objects. Named modules can
  export verified definitions directly and exchange checked contracts and
  Law evidence through object-bound verification interfaces.
- Earlier development builds could accept a refinement index containing
  a `constexpr` call that violated a precondition. The compiler now checks
  the selected evaluation path through aliases, defaults and helper calls.
  Regenerate verification interfaces, cached proofs and evidence.
- Substituted constant indices support `if` initializers, loop condition
  variables and compound updates with integral promotions and conversion
  back to storage. A dependent quantifier
  that shadows an enclosing variable resolves its index before binding
  the new name.

- Function invariants (RFC 0037, CONTRACT-016) contribute to both entry
  and normal return. Equivalent explicit conjunctions match across units.
  A shared weakest-precondition calculation handles stateful paths and
  composed returns. Virtual overrides must respect memory capabilities.
  The Clang bridge tracks direct virtual base initialization and cleanup
  in final classes, base pointer field accesses and type comparisons for
  known complete objects.

- Extended the public library models for scalar comparisons, unsigned bit
  queries, complete array ranges, nested sum equality, floating fallbacks
  and local smart pointers. Claims using libc++ models also carry the
  selected library release and ABI. Regression tests exercise refusal of
  invalid calls, model dependencies across translation units and execution
  of the erased programs.

- Verified calls can initialize local vectors and strings. The string
  fill constructor evaluates both arguments even at length zero.
  Converting a span to a view of const elements preserves the caller's
  access requirements. Assignment rejects potentially identical owners.
  Cross-unit checks distinguish a library storage constructor's dependent
  `noexcept` condition from the point at which Clang instantiates it.
- `std::variant` keeps cv-qualifiers when resolving an alternative named
  by type. An earlier build could accept a read of `const int` when the
  active alternative was `int`. Indexed emplacement distinguishes repeated
  types, including through a reference (STDMODEL-004).
- Contracts can read a `std::array` member by a constant or symbolic index,
  including in `old`. An embedded subscript must satisfy its bound on the
  path that evaluates it, even for an array of one element.
- Zero-length `std::array` locals support initialization, copying and
  equality. No subscript of an empty array can be verified.
- Refined bit-fields keep their predicate across reads, writes and
  structured bindings. A store must also fit the field width.
- Constructors and aggregates use the literal default of a bit-field.
  A constructor could previously treat its width as the initial value.
- Bit-fields may be wider than their declared type. Padding leaves the
  value range unchanged through methods and structured bindings.
- Floating ghost initializers can select values with `?:`. Each arm
  owes the operations it evaluates, and both must be free of observable
  effects before erasure (FLOAT-003, GHOST-001, GHOST-002).
- A built-in bitvector solver can prove claims about up to eight input
  bits, including high and low fields of wider words. Its certificates
  replay in `cppl-recheck` (EQ-009, EQ-010).
- `cppl::Saturating<T>` in `<cppl/saturating.hpp>` clamps the exact
  sum, difference or product to the range of the requested type (ARITH-015).
- `cppl::Checked<T>` in `<cppl/checked.hpp>` returns the overflow flag
  and writes the residue of addition, subtraction and multiplication.
  The caller can use the flag to prove signed arithmetic safe (ARITH-015).
- `<cppl/wrapping.hpp>` provides `cppl::Wrapping<T>::add`, `sub` and `mul`
  for explicit signed and unsigned wrapping. Static pure members of class
  templates contribute definitions when instantiated (ARITH-015, TEMPLATE-001).
- A local closure with references, scalars or records copied memberwise
  can be copied into another local. The copy keeps independent mutable
  values and shares the original reference bindings (EXPR-029, CONSTRUCT-078).
- Direct lambda calls in scalar `&&`, `||` and `?:` initializers, assignments
  and returns are checked on the paths where they run (EXPR-015, EXPR-029).
- C++23 static lambdas can be called directly or through a local, including
  generic operators that write through a reference (EXPR-029, CLASS-012).
- An immediately invoked lambda can initialize its captures. A `mutable`
  lambda keeps its own copies between calls, including calls of different
  specializations. Writes through references reach the caller. Calls that
  could update the same closure in unspecified order are refused (EXPR-029).
- Arithmetic automation orders bounded products with a nonpositive common
  factor and compares quotients against positive literal divisors found in
  the conclusion (ARITH-006, ARITH-007).
- From C++17 the verifier evaluates a writing call on the right of an
  assignment before selecting the destination or reading it for a compound
  update. In `a[i] = replace(i)`, the bound now uses the index left by
  `replace`. Comma operands and successive braced initializers also carry
  call effects forward. This moves the verification semantics to
  `cppl-verification-15` (EXPR-019, STORAGE-010, VERIFIED-040).
- Automatic induction can prove either side of a disjunction, including
  nested alternatives over `@N` and unsigned integers (INDUCT-005).
- The Clang bridge distinguishes checked arithmetic builtins from ordinary
  functions with the same spelling (`ARITH-015` to `ARITH-017`). This moves
  the verification semantics to `cppl-verification-14`.
- Domain tokens keep their spelling across macros, including a macro
  that consumes a token while choosing another argument (CXXTYPE-008).
  Protection follows Clang's trigraph mode and preserves literal header
  names in directives and header queries. Verification refuses file
  remappings that could make the proof refer to different source bytes.
- Both operands of a comma in a specification must be defined. A discarded
  division by zero can no longer make an unconditional claim pass.
- A braced scalar initializer such as `Slot<8u>{3u}` uses the value in
  braces. A refined member still owes its own declared bound.
- Construction now accounts for implicit calls, effects in member
  initializers and unwinding before function-try-block handlers.
- Range loops can bind or copy records and arrays. Member writes through
  references and pointers must reestablish the enclosing refinement.
- Proof search can use nested bit bounds. The library models include
  floating classification, magnitude and ordered selection.
- Member templates and members of class templates are checked at
  instantiation. Verified functions support abbreviated parameters, and
  non-template definitions can use deduced return types.
- Called lambdas can use loops and switches, pass and return objects,
  capture packs, copy the receiver and bind references at creation.
- Ghost state now includes modeled objects, arrays and enumerations.
  Verification checks implicit initialization and cleanup before erasure.

- Laws and proofs can refer to their object at class scope. An application
  states the Law under connectives and quantifiers. Proof commands can
  use an established Law by name, and `apply` infers arguments from the goal.

- Verified code can select a struct value with a condition, bind a reference
  to an array element at a computed index or to a pointee with a capability,
  and use pairs and tuples component by component. It can compare modeled
  products and arrays, and track writes to optional, variant and expected
  members across calls.

- Mathematical collections `@Seq<T>`, `@Set<T>` and `@Map<K, V>` with `size`,
  `at` and `contains`, finiteness, membership of their elements and extensional
  equality (`SPEC.md` CXXTYPE-006, CXXTYPE-015, CXXTYPE-016). Symmetry, transitivity, transfer of
  elements and values, and other consequences of several quantified equalities are found
  automatically.
- A law over `@N` that states `Eq<@N>(a, b)` is no longer refused as an internal
  coverage mismatch.
- Induction over `@N`, in both forms, and measures of `@N` (INDUCT-001,
  TERMINATION-008). The kernel gains the guarded form of its induction rule and the
  observation at a key (RFC 0036): `cppl-kernel-0.17.0` and `cppl-core-0.17.0`. Evidence,
  interfaces and cache entries of earlier cores are refused.
- Refinement indices may be symbolic: binders, parameters of Laws and proofs, and
  `const` value parameters of verified functions (DEP-006, DEP-007). Equality at a
  refinement type, and evidence over refined parameters in `rewrite`, `let` and
  `contradiction`, owe the membership of each value (PROOF-016).
- Written proofs over parameters of `@N`, collections and refinements name the premises their
  declaration writes, `exact` and `apply` establish the memberships their arguments owe, `refl` closes
  an equality of partial operations that are defined there, and `rewrite` with an equality of
  collections rewrites every reading of the left one (PROOF-008, PROOF-011, PROOF-016).
- `induction` applies to a variable an earlier statement introduced and to the predecessor of an
  enclosing induction: the goal and the premises that mention it are stated again of every value,
  and each arm supposes them of the value it proves (INDUCT-001 to INDUCT-003).
- Signed quotients by unknown divisors are related further (ARITH-006, ARITH-007): a quotient times
  a factor between zero and its divisor fits, `x / d + 1` and `x / d - 1` fit where `d >= 2` whatever
  the sign of `x`, and a quotient keeps its dividend's side of zero.
- A contract stating one case per range of a value, and cases whose premises `&&` and `||` connect,
  are used where the path decides none of them (VERIFIED-008, CASE-015).
- Counterexamples are found for goals over objects and arrays, for nested quantifiers over few
  values and for premises that meet only away from the edges of their types (CEX-001, CEX-002).
  They name members, call results and loop variables as the source does, such as
  `counted(limit) = 4` or `i at line 9 = 4`. They are also found for goals over `@Seq`, `@Set`
  and `@Map`, as `size(s) = 1, at(s, 0) = 0`.
- A failed proof also states its goal in the words of the source: `assuming: x <= 10` for each
  fact that may be used, then `to prove: f(x) > x`. `cppl explain` prints the same lines.
- `cppl explain` walks a written proof: what is given and what is left to prove before each
  statement, each arm of a split, and the statement that was refused. Hover over a proof
  statement in an editor shows the same.
- `cppl check`, `cppl prove` and `cppl explain` print their results as JSON with `--json`.
  `cppl prove` lists obligations under their law, proof or contract, says what became of each
  contract, and says `not complete:` where something refused is missing from the list.
- Evidence named by `exact`, `apply`, `let` or `assume` is accepted when it and the goal are the
  same once `pure` functions are unfolded, at any depth of the proposition (`SPEC.md` 15.6.2).
- `!` may negate `Eq<T>`, `forall`, `exists`, an implication and any combination of them, in laws,
  proofs, contracts and loop invariants: `ensures (!(exists (unsigned i) { i < n && i == result }))`.
  A memory capability under `!` is refused (GRAMMAR.md 25 to 33, MEM-028).
- A loop invariant may be any proposition about values, and a carried value owes the
  membership of its type at entry and on each continuing path (LOOP-008, LOOP-009).
- An index and an extent of different integer types are compared as exact integers,
  and a stated count owes that it is defined and nonnegative (VERIFIED-047).
  `readable(s)` of a span without a count covers the span's own elements.
- Compound assignment, `++` and `--` of every modeled integer type narrower than the type
  C++ computes at: character types, `wchar_t`, enumerations and bit-fields included, with
  a right operand of any width, through a name, a pointer or an element (ARITH-013).
- Verified virtual functions may write their object and state measures; overrides are
  compared by effects and measure, and recursion through dispatch is verified when
  every override has a measure; one that states none is refused (CLASS-021).
- Verified constructors may delegate and may initialize bases, members of nonvirtual
  polymorphic bases are tracked, and objects whose members, elements or
  bases have verified destructors are destroyed in C++ order (CLASS-019, CLASS-020).
  An argument of a delegating or base call, default arguments included, may read constants
  and call functions that write nothing.
- A base may be polymorphic and have members, a verified constructor and a virtual
  destructor; a verified virtual destructor is checked against the one it overrides. A
  virtual call in a constructor or a destructor, and one on a variable, a parameter or a
  member, is verified whatever another unit declares (CLASS-016, CLASS-017, CLASS-019).
- A reference local may name an object: a local, a parameter, the implicit object, or a
  member or an element of one, or a temporary it keeps alive (SPEC 12.9). A constructor
  may give a member its value through one.
- A call may write a base of a derived object it is handed, implicitly or by a cast, and
  a derived object may be copied into an object of a base's class by initialization,
  assignment, argument or return; the other members keep their values (CLASS-015,
  CLASS-021).
- A function template may state `decreases`. Each specialization must descend at its own
  arguments (TERMINATION-007, TEMPLATE-001).
- A verified constructor may throw, catch and call what may throw: an exception leaving its
  body destroys the members and bases it constructed, each destructor proven there
  (CLASS-004, CLASS-020, EXCEPT-001).
- A verified constructor takes records, arrays, enumerations and library sums, by value or by
  reference to const, and a member of class type may be initialized from an object of its
  type or a call; a value a condition chooses between two objects initializes or is assigned
  to a third (CLASS-004, CLASS-015, STORAGE-007).
- A verified constructor may make a temporary, `T(a)` or `T{a}`: passed, returned, assigned,
  thrown, called on, or made by converting an argument (CONTRACT-011, CLASS-004).
- An object whose class has private members is copied and passed as any other
  (CLASS-008, VERIFIED-030).
- An element selected at a term is followed into its members, into arrays it holds and whole:
  `items[i].count = v`, `table[i][j]`, `items[i] = item`, `items[i].raise(v)`, and the same of
  `p[i]` under a capability with a count. Each subscript owes its own bound (STORAGE-005,
  CLASS-011).
- `std::optional`, `std::variant` and `std::expected` may be compared, moved, swapped, built in
  place and read by `value_or`, `error_or` and `->`. What one holds may be written, as in
  `++*count` or `at->x = 7`, and may be an array or another such value; `std::expected<void, E>`
  works too (STDMODEL-003 to STDMODEL-005).
- A member of type `std::variant<int, bool>` and other variants of modeled
  built-in scalars can be destroyed in verified code even when a standard
  library implementation declares destructors in its internal base classes.
  Every alternative must qualify for this treatment (CLASS-020).
- A verified function declared not to throw, and a verified destructor, may throw or call
  what may throw inside a `try` block whose `catch (...)` catches it (EXCEPTCONCUR-002).
  It may also call a verified function of the unit that is not declared `noexcept`, where that
  function's own body shows that no exception leaves it.
- `float` and `double` values work where integers do: default member values, verified
  constructors, named constants, `thread_local` variables, lambdas, handlers, ghosts, range-based
  `for`, and the elements of `std::vector` and payloads of `std::optional`. `f += 0.1` and
  `n *= 1.5` are computed as C++ computes them, a floating value converts to `bool`, and `a <=> b`
  may be tested against 0 (FLOAT-003, CONSTRUCT-044). Branches and `?:` may choose between
  floating values, `-x` is defined of every `x`, and comparisons follow from a chain of
  others, as `x < z` from `x < y && y <= z`.
- A verified function may take by value an object whose class has a verified destructor: it
  owes the destructor's precondition wherever it ends (CLASS-020). A parameter of a
  standard library class whose destruction runs none of the program's code is admitted.
- The body of a verified function may be a function-try-block, whose handlers are held to
  the contract (EXCEPT-001).
- `std::min` and `std::max` of two integers or of a braced list, and `std::midpoint`, may be called
  in a verified body. `std::min` and `std::max` may also stand in its contract and loop clauses.
  Each claim names the library model it rests on (STDOBL-043).
- A condition or an unsafe block may throw inside a `try` block or while a local with a verified
  destructor is alive: the destructor runs, and the handler is entered (EXCEPT-001, CLASS-005).
- A `switch` may begin with an init-statement, whose objects are destroyed where the
  statement is left (STMT-003, CLASS-020). One in the head of a range-based `for` stays
  refused by name.
- Refinement indices in the signatures of member functions, beside default arguments,
  over families of equal spelling and past a name a later parameter hides (DEP-006).

Each is `PROTOTYPE` or `PARTIAL`; `docs/STATUS.md` states the exact limits.
- Memory safety profile: activation, policy, runtime domain and claim (RFC
  0031 workstream A; `SPEC.md` 32.9, MEM-034 to MEM-046; MSP-001 to MSP-005,
  MSP-025 to MSP-027, MSP-038 to MSP-044, MSP-052 to MSP-054). `cppl --cppl-profile=memory-safe` and
  `--cppl-profile=memory-safe-strict` put every unit a command compiles,
  ordinary C++ as much as C++L, in a runtime domain, read from the program
  Clang compiles for it: each function definition, each variable of static or
  thread storage duration whose initialization or destruction runs code, each
  explicit instantiation definition and each namespace-scope `asm`. Templates
  no one instantiates, `consteval` functions, constants, variables the program
  image initializes and a system header's inline functions run nothing and are
  not listed. Of several profiles named, the strongest governs in either order.
  The claim is Checked memory safety, Conditional, Unchecked or Rejected, and is
  never stronger than any part of it; only an executable is closed, and an
  external function of a modular claim or a shared library is an open entry
  point that keeps it Conditional. A runtime-bearing definition outside the
  standalone scalar slice is refused by name as not modeled,
  which is not a finding that it is unsafe, and the compile fails with the
  claim Rejected; a unit whose declarations run nothing is Checked. A function declared `unsafe`
  is Unchecked under `memory-safe` and refused under `memory-safe-strict`,
  which admits no unchecked execution, trusted law, manually asserted library
  model or contract of another unit that no validated link binds. What the closure cannot account for is refused:
  a link input, a link option and a command that only links, until library
  evidence binds them (RFC 0032 CLI-030); an instrumentation option, a forced
  include, a precompiled header or module, a response file, a configuration
  file, arguments the environment edits, a unit compiled as another language
  and a header compiled on its own; and a command that hands its arguments to
  Clang unread, rather than run without the profile. The text trust report adds a
  "Memory safety profile" section naming the policy, scope, claim, each
  definition, open entry points, declared dependencies and the versioned
  baseline (version 1, nine assumptions); the JSON report is version 2 with a
  `memory_safety` member. Without a profile nothing changes: the report stays
  version 1, and Clang's own `--profile` is Clang's. `source::MemoryProfile`
  carries the policy to the bridge and the projection. Not yet: checked
  coverage beyond that slice, and link closure over bound libraries
  (`STATUS.md`, "Memory model status").
- Memory safety profile: the verification interface records what a profile
  compile decided (`SPEC.md` 32.11, MEM-053, MEM-054; MSP-042, MSP-043). An
  interface written under a profile carries, after its binding section, the
  policy, the claim, its scope, the baseline version, each runtime-bearing
  definition with its outcome and whether it is an entry point, and each
  program-specific dependency; one written without a profile is unchanged. The
  reader refuses a field unknown, missing, repeated or out of place, a record
  naming the ordinary rules, and a claim stronger than its parts. A compile
  under a profile refuses by name an imported interface written under a weaker
  policy, one with no record counting as ordinary, so no artifact weakens the
  policy that governs; one written under the same or a stronger policy is a
  declared dependency, which `memory-safe-strict` now admits where nothing
  rests on it.
- Stack unwinding through verified destructors (RFC 0031 workstream C1,
  MSP-020, MSP-022; `SPEC.md` Annex K.2): a `throw`, and a call not shown not
  to end by an exception, while a local whose destructor is verified was alive
  were refused by name, since unwinding would run that destructor unmodeled.
  Such a statement now has an exceptional continuation beside its normal one:
  each place it may have written before the exception holds a value no fact
  describes, then the destructor of every local alive there runs, the latest
  declared first, owing its precondition at what its object holds, and the
  exception leaves the function. A callee's postcondition, which holds only
  where it returns, is no fact there. The continuation is dropped only where
  every site is a call of a unit function shown not to end by an exception, or
  of one declared not to throw, which ends in `std::terminate` rather than
  leave by one. A site in a condition, a `throw` or a site in an unsafe block,
  handlers, and constructors an exception may leave stay refused by name. No
  kernel change; the verification semantics stays `cppl-verification-13`
  (`e2e_exceptional_flow`, `negative_exceptional_flow`; `docs/TRUST.md`
  TCB-OBJ-012, TCB-EXCEPT-003).
- Exception handlers (RFC 0031 workstream C1, MSP-020, MSP-022; `SPEC.md`
  Annex K.3, EXCEPTCONCUR-007 to EXCEPTCONCUR-009): a `try` statement in a
  verified body was refused by name. It is now lowered: an exception thrown
  inside its block, by a `throw`, a rethrow or a statement that may end by
  one, runs the destructor of each local the block declared and enters the
  first handler whose type catches it, with what was written before the
  exception, then what follows the `try` statement, owing what any path owes.
  A handler naming the thrown type catches it, one of another arithmetic or
  enumeration type is passed, and where the types decide neither way, as for
  a call's exception, the handler and those after it are each a route. A
  handler's integer or `bool` parameter holds the value thrown where it names
  the thrown type; `break`, `continue` and `return` in a handler go where they
  would outside the `try`; a rethrow `throw;` in a handler throws its
  exception again. A class object caught by value, a handler's parameter read
  through a reference or of another type, inside a `try` block a call in a
  condition and a `throw` in an unsafe block, and more than 64 routes into one
  statement's handlers are refused by name. A verified body with a `try`
  statement, refused by 1.1.0, may now be proven, and Annex X's try-block and
  catch-handler constructs are verified in the subset matrix. No kernel
  change; the verification semantics stays `cppl-verification-13`
  (`e2e_exception_handlers`, `negative_exception_handlers`,
  `negative_exceptions`, `e2e_safety_subset`; `docs/TRUST.md`
  TCB-EXCEPT-005).
- Resource evidence contract of the memory safety profile (RFC 0031 workstream
  B; `SPEC.md` 32.7, MEM-008 to MEM-023): the resource state the storage model
  of `SPEC.md` 12.10 tracks, written out so an independent checker can check
  it. A region is one allocation, never an address; its places are intervals of
  its leaves, so subobjects and ranges split and recombine by one rule; a chunk
  holds a place at a lifetime generation with a dyadic permission (1 exclusive,
  less shared read), an object state and a content version; release authority
  names its one form; provenance and resources guarded by a null test
  (VERIFIED-046) complete it. The modeled program, the judgment's shapes, the
  certificate binding operations, edges, states, rule applications, logical
  evidence, summaries, identities and configuration, and the verdicts are in
  `resource/include/cppl/resource`, and the same shapes in
  `formal/rocq/Resource.v` (calculus `cppl-resource-0.4.0`).
- Independent resource certificate checker of the memory safety profile (RFC
  0031 MSP-048; `SPEC.md` MEM-016 to MEM-022; `TRUST.md` 15.1): it chooses each
  node's rule by its operation, derives every proposition owed, replays every
  ghost step, requires every node and edge to be covered once, checks calls
  against checked, imported and asserted summaries with library models held to
  a reviewed catalog, meets each owed proposition by the context or by
  kernel-proven evidence whose goal is its closure, and refuses by name
  whatever is missing, malformed, stale, contradictory or past a bound. It links
  the kernel and nothing of the compiler, and producers build certificates
  against its own rules (`derive_node`, `derive_edge`). A certificate is
  written as canonical text (`cppl-resource-certificate 1`, spelled with the
  evidence format's own writer and reader), and `cppl-recheck <evidence>
  --resource <certificate>` checks it against the evidence it binds, by the
  SHA-256 of its bytes, as the kernel rechecked it, reporting CHECKED,
  CONDITIONAL with every assumption, or REJECTED with the rule. It compares an
  asserted library model with the reviewed one of the configuration the
  certificate's binding names. Not yet proven sound in Coq, and nothing the
  compiler accepts rests on it (`STATUS.md`, "Memory model status"). `SPEC.md` MEM-009 now
  counts a base or `[[no_unique_address]]` member by its own leaves, none for
  an empty one, and refuses a class with a virtual base by name.
- Resource specification intrinsics and resource contracts of the memory
  safety profile (RFC 0031 MSP-045, MSP-046, MSP-047, MSP-056; `SPEC.md` 32.8,
  MEM-024 to MEM-033; `GRAMMAR.md` 1 and 32): `owns(p)`, `alive(p)`,
  `aliases(p, q)`, `disjoint(p, n, q, m)` and `borrows(result, source)` are
  intrinsics only in the profile, only as unqualified calls of their arity in
  `expects` and `ensures`, after ordinary C++ lookup has been considered, and
  never reserved words or runtime functions. Resource clauses stand only as
  top-level conjuncts, except the guarded nullable capability; each intrinsic's
  meaning is stated in the resource state of 32.7; a contract transfers,
  retains or consumes exactly what its clauses state, and no clause
  manufactures authority. A contract's resource clauses lower, in the
  obligations layer, to the summary the resource calculus checks calls
  against, and a call to the instantiation of that summary by what the caller
  holds, refusing by name a clause the calculus has no form for and a call
  whose caller does not hold what the callee requires. Under
  `--cppl-profile=` each intrinsic is read where it may stand and refused by
  the rule it breaks elsewhere, and every contract stating one is refused by
  name, so no verdict rests on one until a certificate for it is checked;
  outside the profile the five names are ordinary C++. A call ordinary lookup
  also finds, or argument-dependent lookup might, is refused as ambiguous,
  and one whose operands no intrinsic takes is refused by name (MEM-026,
  MEM-027). Nothing calls the lowering yet (`STATUS.md`, "Memory model
  status").
- Library models of the memory safety profile (RFC 0031 workstream D;
  `SPEC.md` Y.44, STDOBL-044 to STDOBL-063; `TRUST.md` TCB-LIB-016 to 019):
  one reviewed table, in `resource/models`, of what `std::unique_ptr` with
  `std::make_unique`, `std::vector`, `std::string`, `std::span`, `std::array`
  and their iterators do to memory: each operation's effect on the storage it
  owns or views (keeps, replaces, ends the last element, ends from a position,
  transfers, destroys, relinquishes, acquires, views), its precondition and
  what holds where it exits by an exception, whose possibility is read from its
  declaration. Each model is bound to the C++ standard and the standard library
  release the compile's own macros name: libstdc++ 11 to 16 and libc++ 16 to 22
  on its stable ABI, anything else refused by name, `std::span` in C++17
  included. Every model is an asserted summary, never a checked one. Each row
  is made a resource summary for one call, from a key the producer reads from
  Clang: an operation that may replace a container's storage takes every
  element and its pin and gives back storage in a fresh region, so an iterator,
  pointer or reference formed before reaches nothing; an iterator requires its
  range held alive wherever it is used; a string's characters are never
  addressed. The identity a producer asserts is exactly what the catalog
  writes, and the catalog the checker is given holds only the binding's
  configuration, failing closed. Under `--cppl-profile=` each unit's
  configuration is read from the unit's own preprocessed macros and stated in
  the trust report (text, and `library_models` in the JSON member
  `memory_safety`), with the binding component its certificates are checked
  under or the refusal by name. Put to the resource checker in programs lowered
  by hand, RFC 0031 6.2 and 6.5 and a use after each operation that may
  replace a vector's storage or end a unique_ptr's object are refused by name.
  Nothing the compiler accepts rests on a summary yet: no producer emits one
  (`STATUS.md`, "Memory model status").
- Modeled program of a body under the memory safety profile (RFC 0031
  workstream C2; `SPEC.md` 32.10, MEM-047 to MEM-052; `TRUST.md` TCB-MEM-006):
  the Clang bridge lowers a body to the resource program's operations, an
  allow-list that refuses by name every form it does not admit. This revision
  admits integer, enumeration and `bool` objects of automatic storage, with
  their storage acquired, their objects begun, ended at every exit of their
  scope and released; reads and writes at their contents' versions; `if`,
  loops, `break`, `continue` and `return`, `&&`, `||` and `!` as routes, and
  join versions where routes meet. A producer builds each program's
  certificate through the resource checker's own rules, and the checker
  accepts every memory-defined one and refuses a read of an object with no
  value, a local released as if deleted, released twice, read after its end
  or left unreleased. It runs only under a profile, nothing in the compile
  produces a certificate yet, and no verdict rests on it (`STATUS.md`, "Memory
  model status"). Local lvalue references and pointers to those objects are
  admitted (MEM-055): neither is an object of the program, an access through
  one is made to the object it designates at its contents' version, and one
  that designates no live object is refused by the checker; a pointer must
  designate the same object, or be null, on every route that meets. Pointer
  parameters, pointer arithmetic and every other use of a pointer stay
  refused by name.
- Dynamic storage under the memory safety profile (`SPEC.md` MEM-056): `new T`
  in its default, value and direct initializing forms, as the whole initializer
  of a local pointer or assigned to one, and `delete p;` are lowered as a region
  of dynamic storage released only by the scalar `delete`; a use after `delete`
  and a second `delete` are refused by the checker (`e2e_memory_safety_profile`).
- Local arrays of scalars and pointer arithmetic within them (MEM-057):
  subscripts, the array converted to a pointer, `p + i`, `p - i`, steps of a
  local pointer and one past the end formed but not accessed; an index the
  kernel cannot bound, an access one past the end and an offset beyond it are
  refused by the checker (`unit_resource_arrays_test`).
- Direct calls between functions a unit defines (MEM-058), each checked against
  the callee's summary (MEM-019), and pointer parameters whose resource
  contract states `readable(p)` or `writable(p)`, guarded or not (MEM-059): an
  executable whose every caller is checked makes a closed Checked claim.
- Loops whose termination the ordinary verification proves are covered
  (MEM-060); a loop's head holds each object at one state and version, and a
  value invariant the certificate producer infers is kept only where the kernel
  proves every route brings it (MEM-061).
- The contents of a version are named by a logical variable (MEM-062), so a
  bound tested on an unchanged object holds where it is read again, as an
  array index; a write between the test and the use, directly, through a
  pointer or a reference, leaves the bound unproven (`unit_resource_contents_test`).
- Signed arithmetic, division, remainder and conversions to a narrower signed
  type owe their definedness by a `require` node (MEM-063), which the
  kernel proves from the tests before it; an unproven one names the operation.
- Dynamic arrays (MEM-064): `new T[N]` in its initializing forms, `new
  (std::nothrow)` among them, and `delete[] p;`; a `delete` of the other form
  is refused with MEM-012.
- Local objects of trivial classes (MEM-066), of classes whose constructors and
  destructors the unit defines (MEM-067), and calls of their non-static member
  functions with `this` as a pointer parameter (MEM-065). Owning classes stay
  refused by name (MEM-068).
- Lvalue reference parameters `T&` and `const T&` (MEM-069), summarized by
  type: a `const T&` takes a share of the object, a `T&` the whole object, given
  back at a new version.
- A refused access through a pointer names where the access stands and the
  `End` or `Release` that ended what it designates (`TRUST.md` TCB-RES-007);
  the text is diagnostic and decides nothing.
- The plain Rocq development of the resource calculus proves, with no axiom,
  the soundness of each operation's rule and ghost step and of their
  composition over every finite execution prefix, calls of checked functions
  included (`TRUST.md` TCB-RES-005), a pointer stored in a leaf and the
  storage it owns among them (TCB-RES-011). It transcribes the checking
  procedure, its tests of scopes, types and freshness included, and proves
  that what the transcription accepts is derived by those rules. The kernel's
  evidence speaks only of the values of the variables' types; from it the
  development proves that every execution over such values of a program the
  transcription accepts is memory-defined, and that each step leaves every
  variable at a value of its type. It assumes there that a read gives a value
  of the type it is read at, except for two kinds of read it proves this of
  (`TRUST.md` TCB-RES-010, which is wider by that assumption). That the C++
  checker decides as the transcription does is not proven, and no claim rests
  on it.
- A reference resource checker extracted from that transcription
  (`resource/reference`; `TRUST.md` TCB-RES-005). A compile under the profile
  whose environment names a file in `CPPL_CAPTURE_RESOURCE` appends to it one
  record of each resource check: the evidence, the certificate and the
  checker's verdict. With the variable unset nothing is written and nothing
  changes, and a record that cannot be written refuses the compile. The
  reference checker decides each record by the model's
  `ResourceCheckProgram.check_program`, and takes a discharge by evidence only
  where the model's kernel procedure accepts the proof of the closure of the
  context and the proposition. `formal_resource_reference`, built where the
  Rocq replay is, gives it the records of the memory-safety fixtures' compiles
  and fails on a certificate the checker accepted and the procedure refuses.
  This checks each recorded certificate. It is not a proof about the checker,
  and no ordinary compile runs it.
- A resource summary that gives back less than it takes (`SPEC.md` MEM-059). A
  function that takes an object `writable` and gives back only `readable` was
  refused: it holds the whole object where it exits, and its outcome states a
  share. The certificate now halves the permission on the edge into each exit
  and gives up the other half, so the function is `Checked` and its caller
  holds the share: it reads the object and lends the share on, and its write,
  a second call that takes the whole and the end of a local's lifetime are
  refused by the checker. No rule of the checker or of the calculus changes,
  and a compile derives no such summary (`unit_resource_contract_calls_test`,
  `tests/fixtures/negative/resource_contract_calls`).
- The value of a class member under the memory safety profile (`SPEC.md`
  MEM-062, MEM-066). A division by `t.b` was refused although a test of `t.b`
  stood before it: no member's contents were named, so its two reads were not
  known to be equal and the definedness MEM-063 owes was not proven. What `=`,
  a compound assignment, an increment or a decrement stores in a scalar member
  of an automatic class object is now named, the member being split from its
  run at the write, so such a division is `Checked`, through a local pointer
  to the object and in a member of class type too. The checker's rules are
  unchanged. Still refused, since nothing names the contents: a member only an
  initialization, a constructor or a copy wrote, an element of an array
  member, a member of the object `this` designates, a member that routes
  arrive with different versions of or that a loop's head joins, and every
  member of an object that is live where a call is given a pointer
  (`unit_resource_contents_test`, `unit_resource_contract_calls_test`,
  `unit_resource_member_functions_test`, `e2e_memory_safety_profile` with
  `member_values.cpp`, `tests/fixtures/negative/resource_member_contents`).
- Checked arithmetic builtins (RFC 0034; `SPEC.md` 29.8, ARITH-015 to
  ARITH-017): `__builtin_add_overflow(a, b, &x)`, `__builtin_sub_overflow` and
  `__builtin_mul_overflow` were refused, since `&` is not modeled, so a
  program checking its sums and products for overflow with them could not be
  verified. A call is now admitted where its third argument is `&x` of a local
  or a parameter of a standard integer type its operands' types fit in, and
  where C++ evaluates it with the full-expression or as an operand of an `if`
  condition's `&&` or `||`, which is lowered on its own route. It stores the
  core's wrapping operation at that type and returns the negation of its
  representability test, so a contract reading the stored value where the flag
  is false is proven and one reading it where the flag may be true is refused
  with its counterexample. Proof search splits cases on a representability test
  as on a comparison; every proof is the kernel's, and no kernel rule or
  primitive is added. Any other address-of stays refused (CONSTRUCT-022), as do
  the builtin in an arm of `?:`, on some paths of `&&` or `||` outside an `if`
  condition, into a global, a member, a pointer, a `volatile`, `static` or
  `bool` object, with a wider operand, and the typed variants
  (`e2e_overflow_builtins`, `negative_overflow_builtins`; `docs/TRUST.md`
  TCB-EFFECT-008). A disjunctive goal is also split on the comparisons its
  sides state to hold, so `result == true ==> ((r > 0 && a > M - r) ||
  (r < 0 && a < m - r))` is proven by taking `r > 0` as cases; a comparison a
  side states to fail is not split on, so `x == 0 || x != 0` stays refused.
- Capabilities of a pointer that may be null (RFC 0035; `SPEC.md`
  VERIFIED-046): an out-parameter written only where the caller passed storage,
  as `if (out != nullptr) *out = r;`, could not be verified, since
  `writable(p)` owes storage at every call. A precondition may now state
  `p == nullptr || writable(p)`, or `p != nullptr -> writable(p)`, and the body
  holds the capability only on the routes a test of `p` against `nullptr`
  selects where it is not null. A caller holding it may hand the pointer to a
  callee stating the same; a write with no test,
  on the null route or after a test of another pointer, and a nullable
  capability handed to a callee owing it whatever the pointer is are refused by
  name (`e2e_nullable_capabilities`, `negative_nullable_capabilities`;
  `docs/TRUST.md` TCB-EFFECT-009).
- Bounds through a quotient by an unknown divisor (RFC 0033; `SPEC.md`
  ARITH-006, ARITH-007, LOOP-001; `KERNEL.md` 11, rule 19): linear arithmetic
  reads `x / d` for an unknown `d` as an unknown, so a product guarded by
  `a <= INT64_MAX / b`, a quotient by at least 2 moved one further from zero,
  and a value a loop invariant states as a table of the step were refused
  though C++ defines each. The kernel gains rule 19, `int_fact`, which concludes one of
  six rows at a signed machine type: a quotient times its divisor fits unless
  the dividend is the least value or the divisor -1, a factor between zero and
  another keeps a product within the type, and a quotient moves toward zero as
  a positive divisor grows. `formal/rocq/IntFacts.v` proves each row in every
  interpretation (`int_row_sound`), with no axiom. Automation instantiates the
  rows at the quotients a goal mentions, takes cases on a value a table of
  implications is premised on, such as `(step == k ==> power == 10^k)`, for a
  goal that mentions what the table states, and gives back the splits a use of
  an implication whose premise it could not prove spent, so a selection in a
  premise is still taken apart for the goal. Before a table's cases each side
  of a conjunction in scope is supposed on its own and cited by that
  hypothesis, which keeps the evidence of the 19-row power-of-ten table at
  6.4 MB rather than 41.7 MB, past what `cppl-recheck` reads. The kernel
  checks every step. `docs/TRUST.md` TCB-META-001, TCB-META-002; STATUS
  "Machine arithmetic status" (`e2e_quotient_bounds`,
  `negative_quotient_bounds`, `kernel_int_facts_test`, `unit_table_cases_test`,
  `e2e_proof_evidence`).
- Claims that follow from several equalities (`SPEC.md` EQ-010, CASE-015;
  `KERNEL.md` 13): the refutation search eliminated each unknown by combining
  every row bounding it from above with every row bounding it from below, which
  multiplies the rows at each step, so three equalities among four bounded
  unknowns already passed its bound on rows and a claim that followed from them
  stayed unresolved. It now substitutes each equality a system states for one
  of its unknowns first, the same projection, which leaves no more rows than it
  was given, and combines every pair as before only where a substitution would
  leave the core's integers or the rows still outgrow the bound. The search
  stays untrusted and the kernel checks every certificate; no kernel change.
  The verification semantics moves to `cppl-verification-13`
  (`e2e_linear_equalities`, `negative_linear_equalities`,
  `unit_refutation_test`; `docs/TRUST.md` TCB-PRODUCER-001).
- Claims a comparison's wrap decides (`SPEC.md` EQ-010, CASE-015): each
  comparison of two machine integers wraps their difference, so a premise that
  two differ is a disjunction over that wrap, and the refutation search splits
  disjunctions in the order the system states them and reaches the wraps last.
  A `switch` whose default path the contract bounds by a list of its labels
  stated one such premise per label, splitting them passed the search's bound
  on nodes, and the claim stayed unresolved. Where that search refutes nothing,
  it now searches again pinning first each wrap the rows leave a single
  integer, bounding it by the rows that name it alone and by each row's bound
  given theirs; the rows refute every other value, so a pin adds no case. A
  claim refuted before is refuted exactly as before. The search stays
  untrusted and the kernel checks every certificate; no kernel change
  (`e2e_settled_refutation`; `docs/TRUST.md` TCB-PRODUCER-001).
- Contracts a callee's implications decide (`SPEC.md` CALL-001, CONTRACT-002,
  PROOF-002): a caller whose contract restates as nested `?:` choices the
  groups of arguments a callee's postcondition gives a value each, as
  `a == 1 || a == 4 ==> result == 50`, stayed unresolved where it returns a
  comparison with the callee's result. Every implication in scope was tried in
  each case of the choices, and the group the choices reach only by excluding
  the others is a disjunction C++ associates to the left, which no case
  analysis took apart, and whose sides, each searched in full, spent the
  search's bounds before its cases were reached. The pass that takes decided
  selections first now also takes the outermost selection whole where none is
  decided; tries only an implication concluding that two terms the goal names
  are equal; and takes a disjunction of distinct values of one machine term
  apart by cases in either association, trying each side by arithmetic alone
  and joining the cases by disjunction elimination. The passes before it are
  unchanged, so a goal they prove is proven exactly as before. The search stays
  untrusted and the kernel checks every proof; no kernel change
  (`e2e_called_implications`; `docs/TRUST.md` TCB-PRODUCER-001).
- Contracts decided by early returns (`SPEC.md` PROOF-002, CONTRACT-002): the
  automatic search splits a goal on its innermost selection first, so a
  contract stated as one `&&` chain of bounds over nested `?:` choices, at a
  return whose path already refutes an outer bound, split every choice nested
  under that bound first and passed `kMaxCaseSplits` before reaching the one
  that decides it, and the contract stayed unresolved. Where that search
  leaves a goal concluding with a selection unproven, it now runs again taking
  first, outermost first, each selection whose condition holds none and one of
  whose cases linear arithmetic over the premises refutes, keeping the other.
  A goal proven before is proven exactly as before. The search stays untrusted and the
  kernel checks every proof; no kernel change (`e2e_decided_selections`;
  `docs/TRUST.md` TCB-PRODUCER-001).
- Specializations a class completes, in proof-only text (`SPEC.md` ERASE-019):
  a contract comparing an enumeration was refused wherever the unit declared an
  operator taking a class that holds a specialization of a template of the
  program's with a member function, a friend function or a data member
  initialized by a literal, since overload resolution considers that operator
  and the specialization's template is not of data alone. A base or data member
  declared outside proof-only text, in a class nested in no function, of an
  implicit specialization of a class template, is now judged by what its
  template defines on demand: the class's definition completes the
  specialization in the program run as well, before any use of the class, and
  a template declaring besides what one of data alone may only data members
  initialized by literals, member functions neither virtual nor assignments,
  and friends that are functions and no templates completes nothing more where
  the class is used. Its arguments and the types it holds its data members at
  are checked as any other use's; a use naming the specialization or a member
  of it is held to the rule as before, and a template with a constructor, a
  virtual function, an assignment, a friend template or an initializer beyond
  a literal is refused as before. `ERASE-019`'s statement of what this
  implementation refuses says so; the rule itself is unchanged. No kernel
  change (`negative_proof_instantiation`; `docs/TRUST.md` TCB-SOURCE-010).
- Claims that need the integers (`SPEC.md` ARITH-002, ARITH-007, CASE-015;
  `KERNEL.md` 13): the refutation search decided over the rationals, where a
  quotient by a constant may be a fraction, so `n % 400 == 0` did not give
  `n % 4 == 0`, a nonzero multiple of ten divided by ten was not shown nonzero,
  and a switch over twelve labels exhausted its nodes. It now rounds a row whose
  unknowns' coefficients share a factor `g >= 2` that its constant does not,
  `g·f + c <= 0` giving `f <= floor(-c / g)`, after substituting each equality
  for an unknown of coefficient 1, which is exact over the integers; each
  rounding is an `IntegerSplit` whose other case contradicts the row, and the
  search makes a bounded number of such passes. A loop invariant guarded by
  where the loop stands, `(i == first ==> v == 0) && (i > first ==> 0 <= v <=
  cap)`, was not used, because proving each guard alone spent the case
  analyses the split on that guard needed, so `v * 10 + d` was not shown to fit
  under a cap: automation now establishes an implication's premise without
  case analyses and leaves them to the split on the guard around the goal. The
  search and automation stay untrusted and the kernel checks every
  certificate; no kernel change, and the verification semantics stays
  `cppl-verification-13` (`e2e_integer_divisibility`,
  `negative_integer_divisibility`, `unit_refutation_test`; `docs/TRUST.md`
  TCB-PRODUCER-001).
- Cases stated under a guard (`SPEC.md` VERIFIED-008, LOOP-002): a loop
  invariant or a postcondition stating one case per step count under a guard,
  `value != 0 ==> (steps == k ==> value == rest * 2^k)` for each `k`, was not
  proven, because the search tried the implications in scope in their written
  order, proving each premise by a full search, and spent its bound on the
  cases that did not apply before reaching the one that did. Automation now
  takes first the implications whose premise arithmetic settles as the path
  stands. Before a goal is split into its conjuncts, a fact in scope that four
  or more eliminations reach is supposed once as a premise of its own, so the
  arithmetic of each conjunct cites it by its hypothesis; and arithmetic is
  attempted first on the facts that share a variable, or a member of one, with
  the goal. The search and automation stay untrusted and the kernel checks
  every step, the cuts included; no kernel change, and the verification
  semantics stays `cppl-verification-13` (`e2e_guarded_cases`,
  `negative_guarded_cases`; `docs/TRUST.md` TCB-PRODUCER-001).
- Contract-characterized applications (`SPEC.md` SPECEXPR-006): a contract
  clause could apply a `verified pure` function only where the formal core
  unfolds its body, so one that runs a loop was refused. A clause may now
  apply a verified pure function characterized by its contract: established
  earlier in the unit, writing no parameter, stating no capability, calling
  only definitions or characterized functions, never ending by an exception,
  with its termination established and a postcondition naming `result`. The
  application stands for the function's value at its arguments, of which only
  the normal-return contract is known; applications and calls at equal
  arguments denote one value, and the application owes the preconditions
  where it is evaluated. A claim resting on one rests on that contract as a
  call does. Any other application, and one inside a quantifier's body, is
  refused with the reason. No kernel change (`e2e_characterized_applications`,
  `negative_characterized_applications`).
- Cases bounded by their last case (`SPEC.md` VERIFIED-008, LOOP-002): a loop
  invariant stating one case per count of trailing zeros, up to the nine an
  `int` can have, was not proven to keep the count at most nine, since only
  the case at nine rules out a tenth and the search never took that case. A
  table's case analysis began only for a goal mentioning what a case
  concludes, not for one bounding the count itself, and only for cases stated
  as premises, not for cases an invariant states under a premise,
  `m != 0 ==> (cases)`, which arithmetic concludes once `m != 0` is supposed
  but no analysis took apart. Automation now begins the analysis for a goal
  bounding what the cases are taken on, unless the goal equates a term with a
  literal as a case's premise does, and finds a table among the conclusions of
  implications whose premise is in scope as stated, supposing each such
  conclusion that states a case before taking cases. The search stays
  untrusted and the kernel checks every case; no kernel change, and the
  verification semantics stays `cppl-verification-13`
  (`e2e_trailing_zeros`, `negative_trailing_zeros`; `docs/TRUST.md`
  TCB-PRODUCER-001).
- Static and thread storage (`SPEC.md` E.19, E.20, CONCUR-002, CONSTRUCT-106,
  CONSTRUCT-107, CONSTRUCT-108): a local declared `static constexpr`, or
  `static const` with a literal, a negated literal or an enumerator for its
  initializer, of an integer, `bool` or enumeration type, is a constant whose
  declaration runs nothing and whose reads are its value, in a verified body
  and in a lambda the body calls; its initializer passes the check a
  namespace-scope constant's does. Every other variable of static or thread
  storage that is not a constant is still refused, now by name and with the
  reason: any code with access to it, another thread's included, may change
  it, so without a thread model no value read from it is stable. A `static
  const` local with any other initializer, which C++ does not check is a
  constant expression, and a constant of class type are refused by name. A
  `thread_local` local of an integer, `bool` or enumeration type, with no
  initializer or one that passes the same check, in a body that makes no call,
  has no lambda, `new`, `delete` or `throw`, uses no value or local of class
  type and declares no class or local array, and named only to read, assign or
  update it, is verified as this thread's own instance holding, where it is
  declared, an arbitrary value of its type; every other thread-local local is
  refused by name, and so is a `pure` function that declares one, whose value
  would not be one of its arguments alone (`SPEC.md` PURE-002). RFC 0022's row
  `CONSTRUCT-107` moves to verified, with a refused twin that reads the
  counter as if each call found it at its initializer; `CONSTRUCT-106` and
  `CONSTRUCT-108` stay refused with the new diagnostics. No kernel change.
  `docs/TRUST.md` "Static and thread storage, as implemented"
  (`e2e_static_storage`, `negative_static_storage`).
- Floats in verified code (RFC 0030; `SPEC.md` FLOAT-001 to FLOAT-004,
  COVERAGE-012, CONSTRUCT-002): `float` and `double` are binary32 and binary64
  where the driver establishes the target, its options, configuration files
  and pragmas (`-ffp-contract=off` or `-ffp-model=strict` is required, since
  Clang contracts by default), and are refused otherwise, naming what was not
  established. Literals, `+`, `-`, `*`, `/`, unary `-`, comparisons,
  conversions and updates are lowered onto the float primitives; each
  operation owes a nonzero divisor, no overflow or invalid result, and a
  truncation its integer type holds, decided on literals by the kernel's
  evaluation and on unknown values from the `float_fact` rows, which bound an
  operation from literal bounds in scope (a product of factors of either sign
  by cases on one's sign), leaving it unproven where the bounds admit an
  undefined evaluation. The default
  floating-point environment is reported beside each claim resting on it, in
  the text and JSON trust reports and through calls and interfaces, and never
  as a fact. `long double`, `<cmath>` and `<cfenv>` are refused by name. RFC 0022's row
  CONSTRUCT-002 moves from refused to verified. Verification semantics
  `cppl-verification-13`: an interface an earlier build wrote is refused, not
  read, and a proof-cache entry it wrote is not reused; `TRUST.md` TCB-ARITH-007 to TCB-ARITH-010;
  STATUS "Machine arithmetic status" (`e2e_floating_values`,
  `negative_floating_values`).
- A call that writes as an `if` condition (`SPEC.md` EXPR-002, VERIFIED-019):
  an `if` whose whole condition, or the operand of its `!`, is a call of the
  program's own functions that writes what it is handed by mutable reference
  or its object, as in `if (!align(a, b, range)) return -1;`, was refused as a
  mutating call outside a statement, initializer or assignment of its own. C++
  sequences the call, its arguments and its writes before either branch, so it
  is now evaluated as a call statement is: once, as a step of its own, with
  both branches continuing from what it wrote. It stays refused by name as an
  operand of `&&` or `||`, beside another call in one comparison, inside an
  arithmetic expression, under a conversion that changes its value, as the
  condition of a loop or of `?:`, and where it may write through a pointer or
  through unsafe code (`TRUST.md` TCB-UNSAFE-004). No kernel change
  (`e2e_condition_calls`, `negative_condition_calls`,
  `negative_conditions_adversarial`).
- The standard library's templates after `<cmath>` (`SPEC.md` STDMODEL-010;
  `TRUST.md` TCB-LIB-001): libstdc++'s `<cmath>` first declares
  `std::char_traits` inside an `extern "C++"` block, and a declaration's
  canonical declaration is its first, so a unit that included `<cmath>` before
  `<string>` saw `std::string` as a type of a namespace that was not the
  translation unit's `std` and refused it as unmodeled. A linkage
  specification declares what it holds into the scope enclosing it (C++
  [dcl.link]), and every check of a declaration's being in `std` now looks
  through one. A namespace named `std` that is not the translation unit's,
  inside a linkage specification or not, is still not the library. No kernel
  change (`e2e_include_orders`, `negative_include_orders`).
- Struct payloads and payload reads in contracts (`SPEC.md` Annex J.3-J.5,
  STDMODEL-003 to STDMODEL-005, SPECEXPR-002, ARITH-010): a `std::optional`,
  `std::variant` or `std::expected` may now hold a struct whose members are
  all modeled payloads, scalars or structs of them, which C++ copies
  memberwise and destroys without running code of the program's. The `get`
  and `emplace` summaries state such a payload member by member, one integer
  equality per scalar member, so no equality of two struct values is ever
  supposed. Such a value is constructed from a struct, from `std::nullopt` and
  by `return T{a, b};` from a braced list whose members are each bound and owe
  their refinements as a local's do, and a payload is read into a struct or
  member by member, as `(*o).count`. A contract clause, a loop invariant and a
  refinement predicate may now read a payload, where they were refused: the
  read is the payload's projection and owes the state that holds it where the
  clause evaluates it, under the operands of `==>`, `&&`, `||` and `?:` that
  select it, so `result.has_value() ==> (*result).count == u` is provable and
  the same read on a path that may return an empty value is not. A braced
  list's element is converted to its member's integer type as C++ does, so
  `Reading{0, s}` initializes an `std::int64_t` member where it was refused,
  and an optional's construction, assignment and `emplace` from a value of
  another integer type, as `return 0;` from a function returning
  `std::optional<std::int64_t>`, store it converted as C++ converts it
  (C++ [optional.ctor]), a narrowing one owing that the value fits.
  The proof search also uses an implication it reaches by modus ponens whose
  own premise it proves, as a callee's `o.has_value() ==> (t >= v ==> *o == v)`
  called with `t` and `v` equal, and searches each side of a conjunction
  within the bounds the side alone would have; it stays untrusted and the
  kernel checks every step. Each claim reading or establishing a payload rests on its
  type's model, as before. No kernel change (`e2e_sum_type_operations`,
  `negative_sum_type_operations`; `docs/TRUST.md` TCB-LIB-012, TCB-LIB-014).
- `std::clamp` over one integer type (`SPEC.md` STDOBL-043, STDMODEL-010):
  every algorithm of `<algorithm>` was refused by name, so a body bounding a
  value with `std::clamp(v, lo, hi)` could not be verified. A call without a
  comparison, over one standard integer type other than `bool` and the
  character types of a stated encoding, is now a trusted summary of the value
  C++ [alg.clamp] states: `lo` where `v < lo`, else `hi` where `hi < v`, else
  `v`. Its precondition `!(hi < lo)` is owed where each call is evaluated, so a
  call in a contract clause is refused, and every claim resting on it is
  reported as resting on the std::clamp model, never assumption-free, across
  translation units included. The function is recognized by its resolved
  identity in the translation unit's `std`; a `clamp` elsewhere, the overload
  taking a comparison, a clamp over any other type and a reference bound to
  its result stay refused, and the arguments of a modeled clamp are searched
  for every other unmodeled use as before. No kernel change; the verification
  semantics stays `cppl-verification-13` (`e2e_clamped_values`,
  `negative_clamped_values`; `docs/TRUST.md` TCB-LIB-015).
- A mathematical Law can be proven by a written body
  ([RFC 0055](docs/rfcs/0055-written-proofs-of-mathematical-laws.md),
  SCHEMA-070 to SCHEMA-075). Proof bindings, `assume`, `exact`, `apply` and
  `refl` work over typed binders, so a proof can state an intermediate term
  that no search would find, apply a quantified premise at written terms and
  reuse earlier Laws as lemmas. Each statement is a claim checked on its own,
  and the Law's claim is the cut over them; a body that ends without a
  closing statement leaves its goal to the automation. The reader gains the
  step rules `intro`, `lemma` and `assumption` and the kernel gains nothing.
  `TypedLawReplay.written_sound` and `pure_cut_sound` prove the steps, and the
  extracted checker checks propositional cuts again. Bodies of one `exact`
  keep their certificates (`e2e_typed_laws`, `formal_coq_typed_laws`,
  `unit_evidence_test`).
- A mathematical Law can write collection observations in member and index
  notation (SCHEMA-076): `s[i]`, `m[i][j]`, `m[i, j]`, `s.size()`,
  `S.contains(x)` and `m.at(k)` are `at`, `size` and `contains` on any postfix
  receiver, with one check and a byte-identical certificate. A read written
  without its witness, `at(s, i)` or `s[i]`, takes the innermost `branch` case
  or the first named premise that proves exactly its bound or key membership,
  and is refused by name without one. A dictionary binder keeps its field
  projection. No reader, kernel or verification-semantics change
  (`e2e_collection_notation`).
- A collection read in a mathematical Law is also well defined under the
  guards of short-circuit evaluation (SCHEMA-076): `i < size(s) ==> s[i] == x`,
  `i < size(s) && s[i] == x`, `!(i < size(s)) || s[i] == x` and
  `i < size(s) ? s[i] : x` take the guard as the read's witness, a conjunctive
  guard supplies each conjunct, and the reader resolves and checks that guard
  like any other witness. Laws that verified before keep their certificates
  (`e2e_collection_notation`).
- A mathematical Law can construct collections (SCHEMA-085): `concat`,
  `update`, `reverse` and `transform` of sequences, `insert`, `erase`,
  `set_union`, `set_intersection`, `set_difference` and `filter` of sets, and
  `put`, `erase` and `keys` of maps. A construction is observed through
  `size`, `at`, `contains` and an extensional `==`; the compiler writes each
  observation as its meaning over the operands, so the reader checks only the
  observations it already knows. A read of a construction needs its bound
  stated exactly in scope around the comparison that holds it. No reader,
  kernel or certificate change (`e2e_collection_constructions`, RFC 0062).
- A typed mathematical Law reads the membership of a sequence,
  `contains(s, x)` or `s.contains(x)`, as the existential over its indices
  with the same certificate, and takes the slice `slice(s, b, e)` where
  `b <= e <= size(s)` is evident or stated in scope (SCHEMA-093). A Law over
  collection parameters that calls a construction is a typed Law without a
  type parameter (`e2e_collection_constructions`, RFC 0062).
- A typed mathematical Law writes a collection by its elements,
  `@Seq<T>{a, b}`, `@Set<T>{a, b}` and `@Map<K,V>{}`, or `{}` where its
  context gives the type (COLLECTION-002). A construction or a literal that
  nothing observes is a value: `f(concat(s, t))`, the function literal
  `lambda(@Set<@Z> a){ insert(a, x) }` and an earlier Law applied at
  `transform(s, f)` are read as the collection they denote. The certificate
  holds that value as one of three collection terms, which the reader checks
  and computes (COLLTERM-001 to COLLTERM-012, RFC 0068); a certificate without
  one does not change (`e2e_collection_literals`,
  `e2e_collection_constructions`).
- In the body of a mathematical Law, a fact in scope is applied at a
  construction, `exact h(concat(s, t));`, like an earlier Law, and closes the
  goal that it computes to there: `forall(@Seq<T> x){ f(x) == size(x) }` gives
  `f(concat(s, t)) == size(s) + size(t)`, and a fact with a `match` on its
  variable, applied at a constructor, gives the arm of that constructor
  (SCHEMA-074, SCHEMA-091). An equation of numbers at a written term, such as
  `f(a + b) == g(a + b)` from `forall(@N x){ f(x) == g(x) }`, no longer stays
  unproven (`e2e_collection_terms`, `e2e_math_proof_induction`, RFC 0066,
  RFC 0068).
- A read of a collection that was itself read from a construction, such as
  `concat(m, n)[i][j]` or `s[concat(a, b)[i]]`, takes its bound as written
  from a premise, a branch case or a guard (COLLECTION-001,
  `e2e_collection_constructions`).
- In a typed mathematical Law, `true` and `false` written where a `bool` value
  is expected (an argument of a `bool` parameter, an operand of `==` with a
  `bool`, an arm, a `bool` definition body, a `bool` element or key) are the
  values `decide(true)` and `decide(false)`, so `P(true)` with
  `P : @Fn<bool, @Prop>` is no longer refused as an argument of another type
  (SCHEMA-007, `e2e_typed_conversions`).
- A typed mathematical Law converts the value of any natural or integer
  expression with `@Z(e)` and `@N(e)` (SCHEMA-027): `@Z` of an `@N` is `toInt`
  with the same certificate, a conversion into the value's own domain is the
  value, and `@N` of an `@Z`, which owes `@Z(0) <= e`, is refused by name in a
  typed Law (`e2e_typed_conversions`).
- In the body of a mathematical Law, `let s : D = init;` names a term of the
  type written (SCHEMA-078). Later statements read the name as the term, with
  bound variables renamed where the term mentions them; the reader checks the
  type, and the certificate is the one of the Law written with the term in
  place (`e2e_math_value_bindings`).
- In the body of a mathematical Law, `let h = evidence;` states the
  proposition its evidence establishes (SCHEMA-077): a quantified fact at the
  written terms, or the conclusion of an earlier Law at the written arguments
  with that Law's premises owed in scope. The reader computes the proposition
  from the statements it checked; the claim is the one a binding that writes
  the proposition yields. A fact used as evidence now closes a goal that is
  identical to its conclusion as the reader reads both, definitions unfolded
  (SCHEMA-074). No reader rule and no kernel change (`e2e_math_proof_bindings`).
- `let h = evidence;` in a mathematical Law body also accepts a proposition
  that reads an element under the guard of an implication, a conjunction or a
  disjunction: the read names that guard, as the reader resolves it
  (SCHEMA-076, SCHEMA-077, `e2e_math_proof_bindings`).
- The body of a mathematical Law accepts `contradiction e;`, `rewrite h;`,
  `cases` on a disjunction in scope (`alternative<i>` arms) or on a value of an
  inductive type (`Type::Constructor` arms, one name for a field), and
  `decompose h { components(names) => { ... } }` on a conjunction or an
  existential. Each is derived from claims and cuts the reader already checks:
  no reader rule, no trust, no kernel change (SCHEMA-079 to SCHEMA-084,
  `e2e_math_proof_statements`).
- The body of a mathematical Law accepts `induction v { Zero => { ... }
  Succ(k) => { ... } }` over a chain inductive type, and `zero`/`successor(k)`
  over `@N`, with the hypothesis as a fact of the successor arm; a fact applied
  at a `match`, a constructor, a choice or an element read; `rewrite` with an
  earlier Law or an inferred binding; and `cases` on a `bool` value. The
  typed-evidence reader gains two checked edges, `induction` and `instance`,
  each with a Rocq soundness theorem; `kernel/` is unchanged (RFC 0066,
  SCHEMA-089 to SCHEMA-092, `e2e_math_proof_induction`).
- A mathematical Law without a written proof whose statement needs the cases
  of a binder of an inductive type gets them whatever else it contains: a
  `match` on the binder is reduced in each case before it is read as an
  opaque scalar, an enumeration splits into its constructors and a chain
  into the arms of `induction`, also beside a `@Prop` parameter or a fact
  quantified over the successor (SCHEMA-007, `e2e_math_proof_induction`).
- The scalar reading of a typed Law has a congruent variant. A required
  equality of two reads of one collection, of two calls of one function
  parameter, or of a term with the other side of an instance of a universal
  equation in force becomes the equality of their operands, and falsity
  where nothing relates the two sides. The compiler keeps that reading only
  together with a proof that the kernel accepts, so a Law that does not hold
  is refused as before, by the reason of the plain reading. The trusted
  reader takes only exact instances, computed as the `instance` edge computes
  them, and bounds the search for the whole sequent (RFC 0067, SCHEMA-094,
  `e2e_math_sequence_algebra`, `unit_evidence_test`).
- A Law without a written proof gets the cases of a Boolean term that is
  no binder, such as a call of a `@Fn<T, bool>` parameter or a read of a
  `@Seq<bool>`: the statement generalized over the term is a claim that
  the reader splits like any `bool` binder, and the Law is that claim at
  the term. Nothing is added to the reader, the kernel or the trusted
  base. `cases t { ... }` on such a term states its exhaustiveness at the
  term when the automation does not find it (RFC 0070, SCHEMA-095,
  `e2e_math_proof_bool_cases`).
- A claim left to the automation is no longer refused because a fact
  beside it has no scalar reading. Arithmetic beside a quantified fact
  about an abstract predicate, such as `i < k || i == k` from `i < k + 1`
  beside `forall(@N j){j < k ==> P(j)}`, and the step of an induction over
  a recurrence, such as `s(n) == 2 * n` from `s(k + 1) == s(k) + 2`, are
  proven. The claim is made over those of its facts that the scalar
  reading states, a quantified fact as it stands or by its instances at
  the variables in scope and at zero, and the stated claim is that claim
  at its own variables. Each of these claims is read, reduced and checked
  by the kernel as any other: nothing is added to the reader, the kernel
  or the trusted base, and a false claim beside the same facts is refused
  as before (SCHEMA-097, `e2e_math_selected_facts`).
- The body of a mathematical Law cites any earlier Law over mathematical
  domains. Until now `exact`, `let` and `rewrite` took facts in scope and
  Laws that are typed claims, so a Law with a type parameter or a named
  premise could use neither the Laws of `<cppl/math/...>` nor a scalar Law.
  The statement of such a Law, with `/`, `%`, partial subtraction, reads
  without a witness and truth values as propositions, is read as a
  mathematical Law and proven as a claim of its own beside the Law's own
  obligation. A trusted Law, a member of a class, a Law over C++ types and
  one whose statement has no typed form or no proof there are refused by
  name. Nothing is added to the reader, the kernel or the trusted base
  (SCHEMA-098, SCHEMA-099, `e2e_math_cited_laws`).
- A Law over mathematical domains whose written proof names an earlier Law
  that is proven as a mathematical one is a mathematical Law itself, so its
  proof can pass types, as in `let e = same(@Seq<@Z>, q);`, and cite typed
  claims in a body of any length. Until now such a Law was read as C++
  unless it named a premise, and it was refused as an ill-formed expression
  or as naming nothing. A quotient inside another type is refused by its
  rule too, no longer as an undeclared C++ name. The refusals of a bare
  numeral, `/` and `%` in a mathematical Law say what to write instead
  (SCHEMA-008, SCHEMA-012, SCHEMA-027, SCHEMA-037, `e2e_math_law_reading`).
- A definition for mathematical Laws, `@def`, stands in a namespace and in a
  linkage specification, and so does an `@inductive` type, a `@structure`, a
  `@quotient` and a `@lift`. A Law, another definition and a written proof
  find those of their own namespace and of the namespaces around it. Naming
  one from outside is refused by its rule. Until now only the file scope held
  them, and one in a namespace was refused with the advice to write it after
  a `;` or `}` (SCOPE-001, SCOPE-002, SCHEMA-018, SCHEMA-040,
  `e2e_math_scopes`).
- `cppl -v` verifies the units it is given and checks the link it makes, and
  Clang prints the commands that preprocess, compile and link beside that.
  Until now the command was handed to Clang unread: a unit with C++L did not
  compile with `-v`, and a link that imports interfaces was made without the
  check that each is bound to an object it links. Every argument after `--`
  names an input, one spelled like an option too (BIND-004, ARITH-014,
  `negative_link_binding`, `negative_analysis_options`).
- A response file that stands behind an option (`-mllvm=@file`, `-I@file`)
  refuses a unit with C++L, as one named alone does. The Clang driver hands such
  a file on, and the compiler proper compiled the program with the options it
  holds, which the analysis never read (ARITH-014, `negative_analysis_options`).
- A unit states a mathematical Law of another one without its proof. With the
  interface of that unit the Law takes the claims of the proof, which are
  written anew at their places in this unit, read by the reader and checked by
  the kernel. Until now a record of an interface served only where the
  automation wrote the same certificate, so a Law with a written proof was
  proven again in each unit. The statement has to be the same with every
  definition unfolded, and a refusal says why a claim was not taken. Two Laws
  whose proofs give the same claim are each found under their own name. An
  interface holds at most 16 MiB of evidence of Laws. It records the Laws of
  its own source file before those of the headers, and a Law only with all that
  its proof names. It names each Law that it has no room for: a unit that states
  one without a proof is refused with that reason, and the unit that writes the
  interface is warned where the Law is one of its own source file. The interface
  of a library does the same with the Laws of the source files of its units, in
  whatever order the command names them (SCHEMA-100, `e2e_typed_law_exchange`).
- A binding without a proposition, such as `let r = LengthSymmetric(a, b);`,
  works in the body of a Law about quotient values, and so does a fact at a
  term that the automation does not try, as in `exact h(raised(q));`. The
  proposition that the reader computes there is over the carriers, and it was
  refused beside a value of the quotient as an observation of that value. The
  claims of the body that hold it are now stated over the carriers. The claim
  of the Law is the Law as written, and a proposition that the source writes
  still observes a quotient value only by a lift or by equality (SCHEMA-077,
  SCHEMA-086, `e2e_typed_quotients`).
- Two sequences are equal when their sizes are equal and their reads are equal
  at every index below both sizes: `expects (n : size(s) == size(t), h :
  forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]}) proves (s == t)`,
  over every element type. Until now the premise had to give a value for the
  reads outside, so the Law needed an element of the type and could not be
  stated of a type that may have none. Two sequences of one sized type need the
  reads alone (SCHEMA-060, CXXTYPE-016, `e2e_math_sequence_equality`).
- An equation of function values, sizes, reads or conditional values that a
  premise states under a condition proves itself once the condition holds. From
  `P` and `P ==> f(b) == f(a)` the Law `f(b) == f(a)` was refused, because the
  reader asked for `b == a`, which is sufficient and not necessary. It now
  requires either one, and as before `b == a` alone where no assumption in force
  states the equation. A fact in scope that is the goal closes it by `exact d;`
  also where the automation does not prove the claim (SCHEMA-029, SCHEMA-074,
  `e2e_math_stated_equations`).

### Fixes

- The resource checker of the memory safety profile refuses a certificate in
  which an assignment, a read or a call's result saves the value it replaces
  in a variable of another type (`SPEC.md` MEM-020). It did not compare the
  two types, and neither did its Rocq procedure. The proof evidence speaks
  only of the values of each variable's type, so where a byte's 5 was saved in
  a boolean the kernel proved, rightly, that no boolean is above one, and a
  certificate could state that control never reaches a write that an execution
  reaches, through a pointer that designates nothing. No program is affected:
  the lowering gives both variables one type, so only a certificate that no
  compile writes was accepted, and no release has the profile
  (`unit_resource_erasure_test`, `formal_resource_reference`,
  `tests/fixtures/negative/resource_reference`).
- The resource calculus of the memory safety profile is
  `cppl-resource-0.4.0`. A change to what a rule requires raises its version,
  and two rules had come to refuse more under `cppl-resource-0.3.0`: the one
  above, and giving up a stored leaf at a version whose contents a variable
  names (`SPEC.md` MEM-062, MEM-071). `cppl-resource-0.3.0` had itself taken in
  two others with stored pointers: a term that the execution evaluates mentions
  no ghost parameter (MEM-020), and a lifetime starts or ends over at least one
  leaf (MEM-011). A certificate of another version is refused (MEM-021), so one
  of `cppl-resource-0.3.0` has to be made again by a compile. No release has
  written one (`unit_resource_check_test`, `formal_resource_reference`).
- A unit compiled with `-mdaz-ftz` has its floating-point code refused, as
  with every other option that relaxes IEEE 754: the option makes the program
  flush subnormal results to zero and read subnormal operands as zero, which
  the model does not compute. Such a unit was verified before (FLOAT-004,
  `negative_floating_values`).
- Floating-point code is verified where Clang reads a configuration file, as
  the Clang of Homebrew does. The options of the file count as those of the
  command line do and come before them. A file that holds more than options
  written as plain words is still refused, and the message says so
  (FLOAT-004, `e2e_floating_values`, `negative_floating_values`).
- A message names a function of the standard library without the namespace
  that libc++ keeps for its version: `std::plus`, not `std::__1::plus`
  (`negative_operator_calls`, `negative_library_members`).
- A product of factors of different widths, such as a `long long` times an
  `int`, is proven to fit where the bounds of its factors show it. The bounds of
  a factor were not used once it was converted (ARITH-008,
  `scenario_arithmetic_bounded_products`).
- A function that returns a `std::expected` is accepted in C++23 with libc++.
  Its erased text was refused, as Clang had worked out only in one of the two
  texts whether a defaulted member of the library throws. A refusal of a
  function whose layout does change now says what differs (TUBOUND-004,
  `unit_abi_snapshot_test`, `e2e_library_values`).
- A unit in which OpenMP declares a variant of a function is refused at the
  variant. OpenMP calls the variant where a call names the function, so a
  contract could be proven of a function the program did not call
  (DECLCOVER-021, `negative_openmp_variants`).
- `__restrict` is refused on a verified function, its parameters and what its
  body uses. The compiler assumes by it that no other name reaches the object,
  so it could return what stood there before a write. Refused for the same
  reason are a pointer or a reference to an alias that is aligned better than
  its type, and the attributes `align_value`, `leaf` and `noescape`
  (DECLCOVER-021, `negative_assumed_storage`).
- A unit with C++L is refused under an option that has Clang call a hook where no
  call stands: `-finstrument-functions`, `-pg`, `-fxray-instrument` and the kinds
  of `-fsanitize-coverage=` that call one. The program may define the hook, so it
  could change what a verified function had read without the proof seeing it.
  Counters, profiles and sanitizers are accepted as before (UNSAFE-005,
  `negative_inserted_calls`).
- A reference or a pointer to a member of a packed class is refused, and so is a
  call of a member function on one and an object with a constructor of its own
  created there. What each does is compiled for the alignment of the type, which
  the member does not have, so the access was undefined where the proof said it
  was not. Reading, writing and copying such a member by its name is verified as
  before (DEFINEDBEHAVIOR-011, `negative_packed_members`).
- The init-statement of a range-based `for`, `for (init; x : range)`, is read
  where it stands: such a loop is verified, and in an unsafe block what the
  statement writes is no longer missed. A claim about a variable written only
  there was proven of its old value (UNSAFE-005, STDMODEL-019,
  `negative_head_initializers`, `scenario_unsafe_effects_range_for_initializer`).
- The body of a verified function may be written in digraphs, `<%` and `%>`
  (SRCCOMPAT-001, `scenario_lexical_digraphs`).
- A model of the standard library holds of what the library gives alone. A
  class that the program specializes or defines in `std`, such as its own
  `std::optional<T>`, and an overload that it adds there were taken for the
  library's, so what they do not do could be proven of them. They are now
  classes and functions of the program. An instantiation that the program names,
  `template class std::optional<T>;`, stays the library's (STDMODEL-001,
  `negative_own_specializations`, `negative_third_party_headers`).
- A unit that specializes one function or one member of the standard library's,
  `std::forward<T>` or `std::array<T, 3>::size`, is refused at it, since the
  library's other functions call it. `std::swap` of a class or an enumeration
  may be specialized (DECLCOVER-031, `negative_own_specializations`).
- A unit with C++L for an Apple system is compiled with the SDK that
  `-isysroot` names. With `-c` or `-S`, and in a link checked against imported
  records, 1.0.0 and 1.1.0 left the option out of that compile, as if it named
  headers alone. The object then said that it was built with the SDK of a Clang
  configuration file, such as Homebrew's, or with none, and where no option
  names the system, `-isysroot iPhoneOS.sdk` gave an object for macOS without
  an error. The analysis is now given the options the program is compiled with,
  so a unit is refused where an option that selects its target is lost
  (COMPAT-ARGS-001, `integration_sdk_options`, `unit_driver_arguments_test`).
- A unit with C++L gets the dependency file that Clang writes for its source
  with `-Wp,-MD,file` and `-Wp,-MMD,file`, the second of which the Linux kernel
  is built with, `-Wp,-MD`, `--write-dependencies` and
  `--write-user-dependencies` too. 1.0.0 and 1.1.0 named a temporary file of
  `cppl` as the target in it, or wrote none, and development builds since left
  out the source and its headers, so a build did not compile the unit again
  after a header had changed (COMPAT-ARGS-001, `integration_driver_inputs`,
  `unit_driver_options_test`).
- A unit with C++L is refused when `-Wp,` or `-Xpreprocessor` hands the compiler
  an option that its compile would lose, such as `-Wp,-fopenmp` or `-Wp,-O2`.
  1.0.0 and 1.1.0 compiled the program without the option and said nothing, so a
  parallel region ran on one thread. Macros, forced includes and header
  directories handed on are read as before, and `-Wp,-CC`, `-Wp,-dI`, `-Wp,-MP`
  and `-Wp,-MT,name` no longer change what `cppl` reads (COMPAT-ARGS-001,
  `integration_handed_options`, `unit_driver_options_test`).
- `-save-temps` and `-fembed-bitcode` compile a unit with C++L for an Apple
  system, and an Objective-C++ unit whose interface is written for any system.
  Clang splits such a compile into several jobs, and development builds since
  1.1.0 refused it: they read the deployment target and the Objective-C
  semantics from a single job. They are now read from every job, which have to
  agree (`TRUST.md` TCB-CLANG-006, `e2e_one_step_link`,
  `negative_analysis_target`, `negative_objective_cpp_interfaces`).
- A crash of the Linux x86-64 `cppl` under Rosetta, as in a container on an
  Apple machine, ends the process by its signal after one report. The report
  was repeated until the handler's own stack ran out (`unit_crash_report_test`).
- A call `__builtin_expect(e, c)` is refused where evaluating `c`, which the
  call does, is not shown to be defined and without effect. Development builds
  since 1.1.0 took every `c` Clang folds to a value, so undefined behavior such
  as `2147483647 + 1` was left out of the proof, and so was what a function
  does that asks where it is evaluated: one that writes only where
  `std::is_constant_evaluated` is false broke a contract that was proven. They
  also read a function of the program that overloads the name as the builtin.
  Each refusal names its reason, and a `constexpr` variable that holds the value
  is accepted in place of what computes it (ARITH-019,
  `negative_builtin_expect`, `unit_expectations_test`). No release accepted any
  of this: 1.1.0 refuses every call of the builtin.
- A unit that holds a refinement type, an instantiated verified template and a
  `cases` or `decompose` in a verified function is compiled again. Development
  builds since 1.1.0 crashed on it: they took a class template that the compiler
  declares for the split for a function to verify, whose missing result type
  libclang dereferences (`e2e_case_split`).
- A case split is verified in a function that has a specifier, an attribute or a
  linkage specification before `verified`, as in `static verified`, in a member
  of a class template with a parameter `T`, and, where an arm binds something,
  in a member of an ordinary class. 1.1.0 refuses these with errors about names
  the author has not written: the declarations that the split needs stood
  between the words of the function's own, took the name `T` again and counted
  as templates of the program's (CASE-017, CASE-021, ERASE-019, `e2e_case_split`,
  `negative_case_splits`).
- A write through a pointer or a reference owes the refinement that its type
  names, however that type is spelled. 1.1.0 accepts a write that breaks the
  refinement of a whole object through an alias of the pointer, `using Handle =
  Ordered*;`, and one that breaks any refinement through a reference spelled by an
  alias template that names it, `template <class> using Ref = Small&;`. It also
  takes a type that a using-declaration brings in for the base type where the
  refinement is called as that is, `using m::Pair;` for `type Pair = ::Pair where
  (...)`. Such a type is refused now, as every spelling that is not followed to
  its declaration (REFINE-004, REFINE-010, `negative_pointer_spellings`,
  `unit_written_types_test`).
- A pointer to a scalar whose type is an alias, a pointer to an array that an
  alias names, and a local reference whose type `decltype` computes are verified;
  1.1.0 refuses them as not modeled. Development builds since 1.1.0 crashed on a
  pointer whose type is an alias beside a refinement type, and took a pointer to
  arrays behind an alias for one to elements, so that `p[0][2]` and `(*p)[2]` were
  two objects and a false contract about them was proven (VERIFIED-038,
  `negative_pointer_spellings`).
- `delete p` in an unsafe block may leave the block by an exception of the
  destructor also where an alias names the type of `p`. 1.1.0 takes such an object
  for a scalar, so what the exception destroys on its way owes nothing
  (CLASS-005, EXCEPT-001, `negative_unsafe_exits_adversarial`).
- A parameter of a verified function that is written as an array is refused where
  the function or a clause of its contract names it. It is a pointer to storage of
  the caller's, but 1.1.0 reads it as an array of the function's own: `verified
  unsigned claims(unsigned values[4], unsigned other[4])` that writes 1 to
  `values[0]` and then 2 to `other[0]` is proven to leave 1 in `values[0]`, which
  `claims(shared, shared)` shows false. Write the pointer, and state the capability
  to reach what it designates in an `expects` clause. A parameter that neither
  names, and the binder of a Law or a proof, which stands for a value, an array's
  too, are accepted as before (VERIFIED-036, VERIFIED-038,
  `negative_pointer_spellings`).
- The elements of a sequence are those of the class its type names. With
  `template <class> using Words = std::vector<unsigned>;` 1.1.0 takes a
  `Words<int>` to hold values of type `int`, which is the argument of the alias
  template, and proves that each is at most 2147483647, which 4000000000 is not. It
  reads a span behind such a template so too, and refuses a body that writes an
  element over a conversion the body does not make (STDMODEL-010, STDMODEL-014,
  `negative_element_spellings`, `unit_written_types_test`).
- A refinement that an alias template hides is refused as STDMODEL-020 says: one
  its pattern names of the elements of an array or a sequence, one given to its
  second parameter where a member is such an array, and one of a component of the
  pair a pointer designates. A write to a local vector whose type `decltype` or
  `auto` takes from one with refined elements owes the refinement. 1.1.0 reads
  each as the base type, so that such a write owes nothing (STDMODEL-020,
  STDMODEL-027, `negative_element_spellings`).
- In a unit that declares no refinement type a sequence is verified however its
  type gives its elements: by a trait, `std::conditional_t`, a default argument
  or a member template of a class template. 1.1.0 refuses these
  (`negative_element_spellings`).
- A local whose type refines a whole vector, string or span owes the predicate
  where it is made and wherever it is changed, as a local of any other refined
  type does, also where `auto` or `decltype` takes the type from another. What
  reads it later relies on that, as at the head of a loop. With
  `type NonEmpty = std::vector<unsigned> where (self.size() > 0u);` 1.1.0
  accepts `NonEmpty values;`, `values.clear()`, a copy of any vector and a call
  that may empty it, and charges nothing (REFINE-003, REFINE-010, REFINE-042,
  `negative_container_refinements`, `unit_written_types_test`).
- A read of volatile storage is refused in braces and in an update too: what it
  yields may change by means no statement of the program shows, so two reads need
  not agree and what was written last need not be read back. With
  `volatile Registers* p`, 1.1.0 proves that the members of
  `Pair{p->status, p->status}` are equal and that `p->level = 1; p->level += 1;`
  does not overflow, which it does where the read yields the greatest `int`
  (SPEC.md E.21, EXPR-006, `negative_volatile_storage`).
- A proof of a class names a Law of that class of its own object:
  `exact single(x);` supplies the members of the object before `x`, as for a
  proof of the class (LAW-006, `e2e_class_law_evidence`). It was refused as
  instantiated at the wrong arguments before.
- `exact laws::base(y);` says "no proof named 'laws::base' is in scope here",
  with the note that a qualified name names a proof declaration and never a
  Law (LAW-008); the qualifier was dropped from the message before.
- A word that begins no proof statement is a `[cppl-syntax]` error, not
  `[unsupported-semantics]`, and the list of statements in its note includes
  `induction` (GRAMMAR 5.9).
- `let t : @Seq<int>= s;` and `let u : @Seq<@Seq<int>>= w;` end the
  annotation at the closing angle bracket of `>=` and `>>=`, and a comma
  inside the type arguments of a proof argument, as in
  `pointwise_ring(@Sized<T, m>, n, ...)`, no longer separates arguments.
- `proof f(...) expects (...)` and `trusted proof` are refused by name, as "a
  proof declaration has no 'expects' clause" and "a proof is never trusted",
  instead of reaching Clang; a `let` whose evidence the next statement follows
  without `;` is "a proof statement ends with ';'" (`negative_written_proofs`).
- An `@inductive` declaration that a mathematical Law does not mention no
  longer changes how that Law is proven: only a binder the Law reads is a
  case subject, so a Law over `@Z` or `@Seq` beside an unrelated inductive
  type is no longer refused with "missing constructor case subject"
  (SCHEMA-007, `e2e_math_proof_induction`).
- A binder of a mathematical declaration that shadows a binding in scope is
  refused as "binder 'x' shadows a binding in scope (SPEC.md SCHEMA-018)" at
  the binder, for every binder form (`negative_math_declaration_errors`).
- Each malformed declaration of a mathematical unit is refused once, at its
  own token, and the declarations after it are still read: the first syntax
  error no longer hides the others (GRAMMAR 3.1,
  `negative_math_declaration_errors`).
- `induction` in the body of a mathematical Law proves the goal of the place
  where it stands, in an arm of another induction or of `cases` and in the
  body of a binding, over any variable in scope there (SCHEMA-090). A
  constructor case split that exceeds its expansion bound leaves the
  claim unproven instead of refusing the unit, so the statement falls back
  to the other readings (PROOFFAIL-001).
- A goal that the body of a mathematical Law, a binding or an arm leaves open
  is refused at that Law, binding or arm, no longer at its last statement,
  which was accepted (SCHEMA-075). The refusal of a Law with a `@Prop`
  parameter says that the automatic case split decides no such parameter.
- SCHEMA-018 states its boundary: a concrete mathematical Law is a C++
  specification expression, where a more local binder hides an outer name as
  section 8 states; the same Law with a type parameter or a premise list
  refuses the binder (`negative_math_declaration_errors`).
- A mathematical declaration that no Law reaches is refused as "unused
  declaration (SCHEMA-018)" at that declaration, no longer at the last Law of
  the unit. A definition with a type or a term that only typed Laws state was
  refused for that, as in "unknown type constructor at '@Sigma'", and beside
  Laws that are all read as C++ the reason was that a Law is required
  (`negative_math_schemas`).
- A quantifier over a pair, a subtype or a function, or over a quotient of
  them, is refused as "a quantifier binds an ordinary value; ..."
  (SCHEMA-031), no longer as "invalid typed signature". SCHEMA-086 and its
  refusals now say where a quotient value may be quantified: in the statement
  of a Law, over a quotient with an ordinary carrier. They used to list a
  quantified variable without these limits, which SCHEMA-031 and the reader
  always had (`unit_quotient_reader_test`, `negative_typed_quotients`).
- A Law about a value of a typed quotient is refused where it calls the value,
  matches on it, takes it from an arm of a `match` or from a function, or names
  it in the type of a parameter or of a quantified variable, as in
  `@Fin<size(a)>`. SCHEMA-086 admits no such observation, and the reader let
  these pass: the Law was proven of every representative, as one of the
  carrier, and an equality in the predicate of a subtype compared the
  representatives (`unit_quotient_reader_test`, `negative_typed_quotients`).
- The body of a definition or lift, and a term of evidence, build a collection
  from a value of a typed quotient. `@lift joined(Length a, Length b) : Length =
  concat(a, b);` was refused with "'concat' builds a sequence from a sequence",
  and so were a literal `{}` or `false` that takes its type from a quotient,
  the conversion `@Z(a)` of such a value and `exact counted(concat(a, b));`.
  SCHEMA-087 gives the body the carrier values, and SCHEMA-077 the evidence.
  The statement of a Law builds no collection from a quotient value, and the
  refusal now names SCHEMA-086 (`e2e_typed_quotients`,
  `negative_typed_quotients`).
- A quotient as the type of a `let` in the body of a mathematical Law, or a type
  former that names one, is refused by SCHEMA-086 at the binding. `let s :
  Length = a;` was read as a binding of evidence and refused because `a` "is
  neither a fact in scope nor an earlier Law" (SCHEMA-078,
  `negative_typed_quotients`).
- The formal erasure check of a build replay reads every spelling the compiler
  accepts. It refused a unit with a claim by a qualified name, such as
  `contradiction facts::same(x);`, with a raw string holding a bracket or a
  quote in a clause, or with a digit separator after a hexadecimal letter
  (`0xFF'FFu`). It now also refuses a recorded proof span over a word that
  `::` follows, which begins a C++ qualified name (ERASE-016, WORD-014,
  `formal_coq_erasure`). Verification and generated code are unchanged.
- A build replay accepts a unit in which two scopes each declare a refinement
  type of one name and `validate<R>(e)` tests it. The formal erasure check
  looked the type up by its name alone and refused the unit. The erasure
  records now state where the type a test resolves to is declared
  (`ErasureUnit` and `ErasedExecution` version 2, `ErasureSource` version 3),
  and a bundle with older records has to be captured again
  (RUNTIMECHECK-018, ERASE-012, `formal_coq_erasure`).
- A verified function may read a local given a conditional in any order, in one
  branch only, or not at all. A body such as `unsigned lo = a < b ? a : b;
  unsigned hi = a < b ? b : a; return hi - lo;`, or one with a local
  `cond ? x : y` it never reads, was refused with "return path is not proven"
  although every path was proven (VERIFIED-027, `e2e_conditional_locals`).
  What such a local calls and what its type requires is owed as before
  (`negative_conditional_locals`).

- A function named `proves`, `ensures` or `expects` called inside an
  expression, as in `return f(1) + proves(0);` or `x = f(1) + ensures(0);`,
  is an ordinary C++ call. It is no longer read as a clause of a declaration
  of `f`, which reported a misplaced clause word (WORD-008).
- The clauses written on a function that is not `verified` are read, for
  layout and for the refusal of a shared header that would keep them, also
  when its declaration is led by attributes (`[[nodiscard]]`,
  `__attribute__((...))`), returns a qualified, pointer, reference or
  template type, or follows a template header; the formatter and the
  shared-header check skipped such clauses.
- A second `proves` clause of a Law, and a refused statement in a Law's
  proof body, each give one error at their own token. The Law no longer
  gets a second error at its keyword ("has 2 proves clauses", "must supply
  evidence closing its goal") for the same defect.
- A token where a Law's `;` or proof body belongs is refused at that token,
  not at the keyword `law`. A word after the clauses of a verified function,
  such as a misspelled `ensure (...)`, is refused at that word; it no longer
  reports the function as "declared but not defined here".
- Corrected unsigned negation inside `@Z(x)` and `@N(x)`. Affected
  1.2.0 development builds could accept false Laws and postconditions.
  Regenerate evidence involving these expressions. Direct mathematical
  literals and collection keys now preserve the full unsigned 64-bit
  magnitude (`negative_integer_domains_adversarial`).
- Fixed a soundness defect in 1.2.0 development builds. A quantified
  collection bound could refer to the wrong parameter after inserting
  a result or copying the entry state. For example, the compiler could
  prove that an element of `@Seq<Below<k>>` was less than an unrelated
  `n`. Regenerate evidence produced by affected builds. Version 1.1.0
  lacked this feature (DEP-009, `negative_quantified_propositions`).
- A record-valued refinement family could lose its predicate when Clang
  returned the underlying record declaration. The bridge now follows
  the alias and requires the predicate at each crossing (REFINE-015).
- A symbolic signature index reading a parameter with a mutable member
  is refused because the body can change its value (DEP-002, DEP-006).
  A constructor measure reading a member before initialization is also
  refused, including in a delegating constructor (TERMINATION-008).
- Calls that may write through pointers or views invalidate aliased
  observations. Entry values remain separate even for const references.
  Writes through array references retain the element refinement.
- Undefined arithmetic cannot justify a folded index or a static
  initializer. A failure constructing an exception message keeps the
  other possible handlers reachable.

Released 1.1.0 accepts the programs of each soundness entry below; 1.2.0 refuses them.

- Soundness: a third party's header was taken for the standard library's where the build
  names its directory with `-isystem` or the header says `#pragma GCC system_header`. What
  it declares was then trusted, or not seen, in seven ways: a class template that overrides
  a virtual function of its base; a destructor, provided or generated, that overrides a
  verified virtual one; a specialization of `std::tuple_size`, after which a structured
  binding names what `get` returns; a specialization of `std::default_delete`, whose deleter
  may write; an operator template that a comparison in a Law considers; a member template
  outside every namespace, or a specialization of a template of the library's, that a Law
  instantiates; and a verified function that writes what the same expression reads. Each let
  a false contract be proven, and each is refused now in such a header as it is in an
  ordinary one. What is the library's own is read from the names C++ keeps for it. In every
  header a Law no longer instantiates a class template of the library's that somebody else
  specializes partially, which an ordinary header hid as well (`SPEC.md` CLASS-016,
  CONSTRUCT-112, ERASE-019, EXPR-002; `negative_third_party_headers`).
- Soundness: a verified function with a loop that does not end returned. C++ lets a
  compiler assume that a loop without an observable effect ends, and from `-O1` on Clang
  deletes such a loop. A contract proven for partial correctness, of every return, then met
  a return the function never makes: `is_even(3)`, whose loop steps by two until it meets
  3, returned 1 where its contract states 0. This program 1.2.0 accepts as 1.1.0 does, and
  compiles it, as every unit with a contract that a loop makes partial, under
  `-fno-finite-loops`; a unit without one is compiled as before. Refused by name are the
  ways to bring the assumption back: `-ffinite-loops`, an LLVM option that forces an
  attribute on a function, and a module interface or an erased header that hands such a
  function, inline or a template, to other compiles. A `decreases` from which the loop is
  shown to end makes each of them right again (`SPEC.md` CORRECT-007; `e2e_unending_loops`,
  `negative_unending_loops`, `negative_erased_headers`).
- Soundness: a function or a variable of the program under a symbol that the compiler takes
  for the library's or its own was verified as it is written, and run as the library's. A
  verified `extern "C" int ffs(int x)` that returns `x` returned 4 for 8 from `-O1` on; a
  caller of `extern "C" int access(unsigned& state, int next)`, proven in another unit to
  write `state`, read the value from before the call; the program's own `bzero` ran for
  `Table t = {};`, and a variable `bzero` or `_Znwm` was called. What decides is the symbol,
  which an assembler label, `#pragma redefine_extname`, an alias or the attribute `used`
  gives too. A unit with C++L that defines one, verified or not, is refused with the name
  and the symbol, and so are a verified declaration and an imported contract under one, those
  that 1.1.0 recorded included; under `memory-safe-strict` so is the definition in a unit
  without C++L. A function that is `static`, a member or of C++ linkage has another symbol and
  keeps its name. The models of `std::abs`, `std::fabs`, `std::min`, `std::max`, `std::clamp`
  and `std::midpoint`, and of the C library's `abs` and its like, hold for the library's own
  functions alone, and no longer for one that the program declares or defines under the name
  (`SPEC.md` DECLCOVER-031; `negative_taken_symbols`, `e2e_own_symbols`,
  `unit_library_symbols_test`).
- Soundness: an expression that stands in a type, a qualifier or a template argument list
  was read as an operand of the construct that writes it. A function returning
  `static_cast<decltype(x)>(y)` was proven to return `x`, one returning `decltype(x)()`,
  which is 0, was proven to return `x` too, and a write through
  `static_cast<decltype(x)&&>(y)` was proven to leave `y` alone. No such expression is an
  operand now, and `T()` of a scalar type is its zero. A construct that holds an expression
  and is not modeled, such as a type trait or `__builtin_offsetof`, is refused by name
  (`SPEC.md` EXPR-031; `e2e_written_types`, `negative_written_types`). Development builds of
  the memory-safety profile certified divisions by zero and reads of uninitialized locals
  for the same reason (MEM-048, MEM-063; `e2e_memory_safety_profile`).
- Soundness: two declarations Clang gives one USR were one function to the verifier. A
  USR leaves out an `enable_if` attribute and a trailing requires-clause, and names two
  closure types of one scope alike, and two local classes of one name in one inline
  function. Of two such overloads, or of two specializations of one template for such
  types, one was proven and stood for both: a second body its contract is false of was
  never checked, and a call that runs an overload that is not verified was proven by the
  contract of the one that is, so a function proven to return 1 returned 2. Each
  declaration is now named apart, by its USR and where another of the unit carries that
  USR by the symbol it is linked as, in every proof, contract, call and interface record,
  and each is checked against its own contract (`SPEC.md` TEMPLATE-003, DECLCOVER-015,
  DECLCOVER-016; `e2e_declaration_names`, `negative_declaration_names`,
  `unit_declaration_names_test`). Released 1.1.0 accepts the overloads, the closure types
  and the local classes; a member of a class template it does not verify at all, so the
  two members told apart by a requires-clause were accepted by development builds only.
  Two verified overloads or members of that kind, which were refused or misproven, are
  now each proven.
- Soundness: an explicit specialization that is not `verified` was read as an
  instantiation of its verified template and counted as proven. libclang gives an integral
  template argument by its value without its type, so `width<2>` and the specialization
  the program writes for `width<'\2'>` carried one list of arguments, and the written body
  was checked against the contract instantiated for the other: a body returning 4 was
  proven to return `sizeof(V)`, which is 1 for it, and a verified caller was proven by
  that contract. A specialization the program writes is now the function it is. One marked
  `verified` is checked against the contract written on it. One that is not states no
  contract, so a verified function calling it is refused as one calling any other function
  that states none, whether an expression names the specialization or only an instantiated
  body does (`SPEC.md` TEMPLATE-003, DECLCOVER-027; `negative_specialization_arguments`,
  `e2e_specialization_arguments`, `unit_specialization_kinds_test`). Released 1.1.0
  accepts both false claims. Two specializations libclang reports with one list of
  arguments, `size<1>` beside `size<static_cast<char>(1)>` and one template for two local
  classes of one name, which were refused, are each checked against their own contract.
- Soundness: a declaration of another file was read as the declaration the unit marks at
  the same offset. The declarations a unit marks are named by their offsets in its text,
  and a header the unit imports as a module stays out of that text, so a declaration of it
  has an offset of its own file. A plain alias `Raw` of `int` in such a header, at the
  offset the unit declares the refinement `Positive` at, was read as that refinement: the
  contract `result > 0` of a function returning its `Raw` parameter was proven from a
  predicate no caller owes, and the program returned the -1 it was passed. An offset now
  names a declaration only in the unit's own text, and a declaration of another file is
  none of those the unit marks (`SPEC.md` REFINEOBL-001, MODULE-001;
  `negative_imported_offsets`, `e2e_imported_offsets`, `unit_imported_offsets_test`).
  Released 1.1.0 accepts the program.
- Soundness: an indexed refinement was read at the indices of another application, or not
  at all. Clang passes over an alias of a reference, and over one whose type carries an
  attribute, to the type behind it, and the indices were then taken from what the
  declaration writes first. With `template <unsigned N> using Slot = Below<10u - N>&`, a
  function writing 8 through a `Slot<9u>`, which refers to a value below 1, was proven, and
  one returning what a `Slot<1u>&` refers to was proven to return 0. The indices are now
  those of the application that names the refinement, wherever an alias, an alias template,
  a default or a scope leads to it, which also makes such a parameter usable at its own
  index. Where the declaration names the family in another place than its type has it in,
  it is refused (`SPEC.md` REFINE-015, DEP-002; `negative_index_spellings`,
  `unit_written_types_test`). A refinement whose base type is a reference or carries a type
  attribute, to which no use leads, lost its predicate without a word and is refused where
  it is declared (REFINE-001, REFINE-003). Released 1.1.0 accepts the write, the read
  through the second reference and those base types.
- Soundness: a call of a verified function that runs an unsafe block was taken to change
  only what the call hands over. The block may write a global a reference parameter of the
  caller names, a member of `*this`, the elements and the length of a container behind a
  reference, and a local whose address unsafe code kept earlier. With `tick` incrementing
  `counter` in a block, a function of `const unsigned& x` proven to read the same value
  before and after `tick()` read two for `counter`, and an index proven in bounds before
  such a call read past its array. Such a call now changes what an unsafe block at its
  place would, wherever it runs: in an expression, a condition, a loop, a default argument,
  a closure, an operator, a constructor or a destructor, and across units, where the
  interface says whether a contract rests on a block. An object handed to unsafe code by
  reference, pointer or view, or as the object of a member function, stays reachable for
  it; so does an object such a function returned, and from entry on a class object taken by
  value, which C++ may make where a caller's unsafe code knows it. The callee's contract
  still holds of the storage afterwards, a `const` object and a local no unsafe code was
  handed keep their values, and a container keeps its length where only an element of it was
  handed over. A capability of the contract ends at such a call as at a block, so a pointer
  is neither read through nor handed to a function that requires one afterwards. Where a
  claim now fails, a note names the call, the place it may change and the block
  (`SPEC.md` VERIFIED-042, VERIFIED-043, UNSAFE-005; `negative_unsafe_reach`). One
  expression that makes several such calls, one of which returns a class object whose
  address the callee kept, is refused. Released 1.1.0 accepts the false claims. A claim about
  storage that such a block does leave alone needs that said by the callee's contract, a copy
  taken before the call, or a check after it.
- Soundness: a lambda capturing by copy a class parameter the body writes read the
  parameter's current members as the copy, so a write between its creation and its call
  changed what the copy was taken to hold. Such a capture is refused (`SPEC.md`
  CONSTRUCT-078; `negative_lambdas`).
- Soundness: a parameter passed by value whose destructor the program provides was
  accepted when the body never read it, with nothing owed for that destructor. It is
  refused (`SPEC.md` CLASS-020; `negative_struct_values`).
- Soundness: a `const` access path was taken to write nothing. A function writing a
  `mutable` member through a `const` reference left the caller's fact about it standing:
  a caller proven to return 1 returned 9. A `const` reference, pointer or implicit
  object whose object holds a `mutable` member at any depth is now one that may write it
  (`SPEC.md` CLASS-009; `e2e_const_access_paths`, `negative_const_access_paths`).
- Soundness: `*p` and `p->m` under `readable(p, n)` or `writable(p, n)` owed nothing of
  `n`, so an access was proven where the count is 0. They owe `0 < n` (VERIFIED-038;
  `negative_memory_capabilities`).
- Soundness: an element one capability had reached was reached again under another
  without owing the bound of that one, so `p[i]` was written under `writable(p, m)`
  with only `i < n` known from `readable(p, n)` (VERIFIED-038;
  `negative_memory_capabilities`).
- Soundness: replacing the payload of a `std::variant` ran a destructor the program
  provides, with nothing owed and none of its effects stated. An operation of a
  `std::optional`, `std::variant` or `std::expected` that may destroy such a payload is
  refused (CLASS-020; `negative_sum_type_operations`).
- Soundness: `right = both;`, with `both` of a class deriving from that of `right`, took
  the first members of `both`, not those of the base assigned, so a function returning
  `right.right` was proven to return `both.left` (CLASS-015; `negative_base_objects`).
- Soundness: value-initializing an object of a class template's specialization ignored a
  constructor the template declares. With `Cell() : value(7) {}`, a function returning the member
  was proven to return 0. Such an object is refused, as one of an ordinary class is, and copies
  and destructors are read from the template too (CLASS-004; `negative_refused_twins`).
- Soundness: an `unsafe` block could change a parameter the body does not follow member by
  member through a cast, a conditional expression, a range `for`, a structured binding, a
  `const` reference whose `const` it casts away, a function pointer or a callee with
  unsafe code, and the parameter kept its value after it. Such a block is refused as one
  naming the member is (UNSAFE-005; `negative_unsafe_boundary`).
- Soundness: attributes Clang compiles a function by were accepted on verified
  functions with nothing proving them. With `[[gnu::pure]]` on a function that writes
  its argument, a caller proven to return 2 printed 1. `noreturn`, `const`, `pure`,
  `nonnull`, `returns_nonnull`, `malloc`, `assume_aligned`, `alloc_align` and
  `alloc_size` are refused, and so is `cleanup` on a local (DECLCOVER-021;
  `negative_verified_functions`).
- Soundness: a destructor's precondition that fails was reported proven. In
  a declaration of several locals, the refusal of a call that may end by an
  exception while a local with a verified destructor is alive looked only at
  the locals alive where the declaration began, never at those its earlier
  declarators had just declared, so the refusal was skipped. For a `Lock`
  whose verified destructor demands `held == 0u`, a function writing
  `Lock first{1u}, second{throwing(v) * 0u};` and then `first.held = 0u;`
  was verified, every obligation proven, although if `throwing` throws the
  destructor of `first` runs with `held == 1`. Each later declarator now has
  an exceptional continuation of its own, through the destructors of the
  locals declared before it, and the program is refused by that destructor's
  precondition. Released 1.1.0 accepts the program; 1.0.0 is not affected,
  since it verified no destructor (`SPEC.md` Annex K.2, CLASS-005;
  `docs/TRUST.md` TCB-OBJ-012; `negative_exceptional_flow`).
- Soundness: the unit's analysis of which functions may end by an exception
  took every standard-library operation to be one that never throws, whatever
  its declaration. A verified function running `push_back`, which may throw
  `std::bad_alloc`, was then shown not to end by an exception. A caller could
  call it while a local whose verified destructor demands `held == 0u` held
  1, and the caller's contract was proven, although that destructor runs
  with its precondition false if `push_back` throws. A constructor could call
  such a function or run `push_back` itself, and an exception escaping a
  constructor is not modeled. Each site of a body is now read as Clang
  resolved and declared it: a standard-library operation that is not declared
  not to throw is one that may, so each of these is refused by name. A
  function whose library operations are all declared not to throw, such as
  `size` and `clear`, or one declared `noexcept`, is still shown not to
  throw. Released 1.1.0 accepts all three refused programs; 1.0.0 is not
  affected, since it verified no constructor or destructor (`SPEC.md`
  EXCEPT-001, EXCEPTCONCUR-002, CLASS-004, CLASS-005; `docs/TRUST.md`
  TCB-EXCEPT-002, TCB-OBJ-012; `e2e_exceptional_flow`,
  `negative_exceptional_flow`).
- Soundness: a virtual `operator()` or `operator[]` called as an operator, `b(x)` or
  `b[i]`, was taken to run the function the call resolves to, whatever the dynamic type
  of `b`. An override no contract is checked for, in a class template, then ran in its
  place: a function proven to return at most 5 returned 50, and a subscript proven to be
  below 4 read past the end of an array. Nor was anything asked of an override that
  writes its object in unsafe code, of one that throws, or of a recursion that such a
  call closes. A call of a virtual function is now dispatched in every form but one, a
  member access that names the class, such as `b.Base::operator()(x)`, so the operator
  form is accepted and refused as the same call by name is. The trust report lists it
  as a dynamic call too (`SPEC.md` CLASS-016 to CLASS-018, TUBOUND-001; `docs/TRUST.md`
  TCB-DISPATCH-001; `e2e_virtual_functions`, `negative_virtual_functions`,
  `e2e_trust_report_json`). Released 1.1.0 accepts these programs.
- `cppl-format` read a `#define` continued by backslashes as its first line
  followed by code, so a verified declaration after a macro written over
  several lines was formatted as plain C++: its clauses were pulled onto the
  signature, `expects (` became `expects(`, and an implication `a -> b` was
  glued to `a->b` as member access; a macro's own body stating `->` was
  respaced the same way. The editor's reading of source now runs a directive
  on over each line a backslash splices to the next, as C++ does, and a
  directive spelling `->`, a quantifier or a word opening a C++L declaration
  or clause is left exactly as written, every byte of it. Verification is
  unchanged: it reads the program as preprocessed, where a macro stands
  expanded where it is used, so a clause or a verified function written in a
  continued macro is still checked there (`formatter_test`, `unit_lexer_test`,
  `negative_continued_macro_claims`).
- `cppl-format` indented a verified function inside an `extern "C" { ... }`
  block as if the block were a class's: its clauses went to column 8 and its
  opening brace to column 4, where clang-format leaves the block's other
  declarations at column 0. A linkage specification's block now takes the
  layout of namespace scope, so the README's C-linkage example is canonical
  (`formatter_test`).
- `cppl-format` laid out a declaration a macro leads, `EXPORT_API verified int
  f(int v) ...`, as plain C++, since it reads the source before the
  preprocessor expands the word that hides the declaration. It now reads such
  a declaration with its macros blanked and lays it out as C++L where the file
  defines each macro as something C++L reads past; where it cannot see that,
  the declaration is left exactly as written (`formatter_test`).
- A contract whose claims each needed cases on comparisons was proven claim
  by claim but not whole: the cases one claim of a conjunction took were
  charged to the claims after it, so a verdict stated beside other facts of a
  result, `(r.state == Verdict::Within) == (|s - w| <= a)` next to
  `r.gap == s - w`, ran out of the search's bound before its own analysis
  began. Each claim of a conjunction now takes its case analyses on
  comparisons, and the premises they restate, within the bound it has on its
  own; that is given back to at most 16 claims in one search, so the search
  stays bounded. No kernel change (`e2e_allowance_verdicts`,
  `negative_allowance_verdicts`).
- Long chains of guarded connectives (`SPEC.md` SPECEXPR-002, ARITH-010,
  EXPR-016, BOUNDARYEX-001): a specification's `||` or `->` restated its
  first operand whole, the definedness it owes included, both in what it
  states and in what it requires, so each level of a chain doubled it, and
  `&&` and `||` alternating grew alike. A postcondition of eighteen disjuncts
  each owing a subtraction's definedness made the compiler allocate until it
  aborted with `std::bad_alloc`. A connective now restates its first operand's
  truth and owes the operand's definedness once beside it, which states the
  same proposition, so every operand still owes its definedness exactly where
  C++ evaluates it, and such chains verify in moments. A connective that would
  state more than 2^20 nodes (`kMaxSpecificationNodes`) is refused by name
  before it is built, never by a crash; nested equivalences, which restate
  both operands, still double and meet that bound. A contract whose compound
  clause owes definedness is identified differently from before. No kernel
  change (`e2e_specification_chains`, `negative_specification_chains`;
  `docs/TRUST.md` section 18).
- `&&` and `||` as values in a specification's term (`SPEC.md` SPECEXPR-002,
  ARITH-010, EXPR-015): beneath `!`, or compared with a result, each owed its
  second operand's definedness wherever the clause was stated, so a
  postcondition such as `!(w < 0 && INT64_MAX + w < -1)`, which forms the sum
  only where it fits, was refused with a value that never reaches the sum as
  its counterexample, and a contract naming a subtraction's overflow by such
  sums could not be proven. The second operand now owes its definedness where
  the first selects it, as the arm of the `a ? b : false` or `a ? true : b` C++
  evaluates, exactly as a connective's operand does; one undefined where it is
  reached is still refused, and a pure function's definition evaluating such
  an operation anywhere still is (ARITH-011). A contract whose term holds such
  an operation is identified differently from before. No kernel change
  (`e2e_term_short_circuits`, `negative_term_short_circuits`; `docs/TRUST.md`
  section 18).
- A refinement family indexed by a qualified type, such as GRAMMAR's
  `type Index(std::size_t n) = std::size_t where (self < n);`, was not symbolic:
  the type names of its index declaration were taken for indices, so
  `forall (std::size_t n, Index<n> i) { i < n }` failed as a C++ constant
  expression. Only the declared index names count now, and an index without a
  name, `type Low(unsigned) = unsigned where (self < 5u);`, declares none. A base
  type that does name an index is refused by name at that index, where Clang's
  error at a column past the end of the line used to stand (REFINE-016, DEP-006,
  DEP-007, `conformance_grammar_productions`).
- An index of a refinement family may have a default argument, as in
  `type Least(unsigned n, unsigned m = 3u) = unsigned where (self < n && self < m);`,
  applied as `Least<9u>` in the type of a verified function's parameter or result.
  Clang refused the family for a "missing default argument on parameter 'self'".
  Proof-only text may not name a family that has one (REFINE-015, ERASE-019,
  `conformance_grammar_productions`).
- A verified function template whose header writes bounds behind a parameter's
  name, `template <const int Table[2]>`, was refused, its postcondition "not
  resolved". It is verified for each of its instantiations as any other
  (`conformance_grammar_productions`).
- `cppl-format` and LSP formatting split `==>` and `<==>` into `== >` and
  `<= =>`, and a match arm's `=>` into `= >`, when clang-format laid out a
  predicate or an ordinary line holding them: a formatted mathematical Law
  then failed to parse and a formatted contract changed meaning. An edit that
  would part a C++L connective is withheld, so layout changes only whitespace
  (GRAMMAR.md section 49, `format_check`).
- `cppl-format` left the header of a `let` without a body to clang-format,
  which spaced it as C++: `let t:@Z=a+a;` became `let t :@Z= a + a;`. Every
  binding without a body, also inside a binding's body or an arm, now gets the
  header `let h : P = ` or `let h = `, its annotation kept as written, and a
  `cases`, `decompose` or `induction` statement that begins its line is
  indented to its depth; formatting keeps the evidence of every binding
  (`formatter_test`, `conformance_format_bindings`).
- `cppl-format` laid out operators before a connective as declarators,
  `a < b&& b < c ==> a < c` and `x* y > 0 ==> ...`, because clang-format reads
  a clause on a declaration's line as a parameter list; in the body of a
  mathematical definition it took the `>` of `==>` for a closing template
  angle (`i<size(w) ==> ...`). Predicates are now laid out with `*`, `&` and
  `&&` spaced as the operators they are, a predicate that begins `x * y` is
  laid out instead of kept as written, and the connectives of a definition
  body are handed to clang-format as one operator; nine fixtures are respaced
  (`formatter_test`, `format_check`).
- `cppl-format` kept statements written on one line inside an arm or a
  binding's body on that line (`{ assume a : A; exact l; }`), where a proof's
  own body gives each statement a line. Each statement now begins a line of
  its own there too; comments keep their place (`formatter_test`).
- `cppl-format` laid out the braces of a dependent type as a block: a
  parameter became `@Sigma(@Z n) { @N } x`, and a definition whose result is a
  pair broke over three lines at the `@N`. They are now closed up as the
  type's parentheses are, `@Sigma(@Z n){@N} x`. A product or a mask after the
  name that begins a clause, a premise or an argument lost the space before a
  parenthesis and before a `*` that reads through a pointer (`a *(b + c)`,
  `a **p`); it is now spaced as the operator it is (GRAMMAR.md section 49,
  `formatter_test`, `format_check`).
- `cppl-format` damaged a split written behind the brace of its body:
  `{decompose s{` came out as `{decompose s ose s{`, in a build with GCC and,
  in a short file, in a build with Clang too. The tool put the formatter's
  edits in order by their place alone, and a line break and the statement's
  new header stood at one place. The formatter now returns no two edits that
  begin at one place, and the tool makes them in the order it returns them
  (`formatter_test`, `lsp_formatting_test`, `conformance_format_meaning`).
- `cppl-format` laid out the predicate of a clause at another column than the
  one the clause stands at: its further lines were not aligned with its first
  one, a clause that holds a quantifier kept the line breaks it was written
  with, and a comment of several lines in a predicate moved again with every
  run, so that such a file never passed `--check`. The further lines now stand
  behind the `(` of the clause wherever that comes to stand, a clause with a
  quantifier breaks after its commas where any other does, and a second run
  changes nothing (GRAMMAR.md section 49, `formatter_test`, `format_check`,
  `conformance_format_meaning`).
- `cppl-format` read two comparisons in a clause as the angle brackets of a
  template: `expects (v < 1000 && v > -1000)` came out as
  `expects (v<1000 && v> - 1000)`, and `v < a ==> v > (d)` lost its spaces in a
  clause and in a refinement. They are now spaced as the comparisons they are
  (`formatter_test`).
- `cppl-format --check` exited 1 without saying which of its files is not
  formatted. It now names each of them, a line each on standard error
  (`format_check`).
- `cppl-format` joined the two `>` of `vector<vector<int> >` and the `<` and
  `::` of `vector< ::std::string>`. C++98 reads the first as a shift and the
  second as a digraph, so a unit compiled with `-std=c++98` was refused once it
  was formatted. A space that parts them now stays (GRAMMAR.md section 49,
  `formatter_test`, `conformance_standard_modes`).
- `cppl-format` closed up the quantifiers in the body of a definition that joins
  several, `(forall(T a){P} && forall(T b){Q}) && R`, and gave the last one a
  block. Such a body is now kept as written; one that is a single quantified
  proposition is laid out as before (GRAMMAR.md section 49, `formatter_test`).
- `cppl-format` indented the clauses of a function in a namespace whose head has
  an attribute, `namespace [[deprecated]] a {`, a level too deep, put a member
  function template's `verified` at the first column, and joined a constructor's
  mem-initializers to its last clause and its body to these. The clauses now
  follow the line their declaration begins on, the declaration stands below its
  template header, and the initializers and the body begin a line each, as in
  the guide's examples (GRAMMAR.md section 49, `formatter_test`, `format_check`).
- `cppl-format` and LSP formatting set a comment below an assumption of several
  lines at a column where nothing stood. The comments of such lines now stand
  below each other (`formatter_test`).
- The refusals of the 1.2.0 syntax rules cite their rule: a clause out of
  order and a second `proves`, `invariant` or `decreases` name SPEC.md
  CONTRACT-003 and CONTRACT-024, and a `<==>` chain in a mathematical unit
  names FORALL-003 as the same chain in a C++ clause already did
  (`negative_single_syntax_errors`).
- Mathematical declarations follow GRAMMAR.md section 3.1 on closing angles.
  A closing `>` before a defining `=`, as in `@def pick(@N n, @Fin<n> i) :
  @Fin<n>= i;`, was lexed as `>=` and refused
  (`conformance_grammar_productions`, `negative_math_schemas`).
- Diagnostics name the C++L rule a spelling breaks instead of a C++ parse
  error standing in for it. A verified function's clause written without its
  parentheses, `expects x > 0`, is refused at its word (GRAMMAR.md section
  50); `pure verified` is refused at `verified` with the `verified pure`
  order (sections 7, 50), while a type named `verified` after `pure` stays
  C++; a mathematical at-word outside a mathematical declaration, a `@def` at
  block scope and `@instantiate` are refused by name; and a unit that writes
  a mathematical declaration but no Law reaches the mathematical checker,
  which refuses it under SCHEMA-018 (`conformance_grammar_productions`).
- `let every = L;`, for a Law with parameters or a premise whose proposition
  is a C++ condition, binds the statement `L` makes for every argument. It was
  refused with the internal error "malformed VIR" (PROOF-018,
  `e2e_proof_bindings`).
- An attribute of a function a header declares, such as `noreturn` of the C
  library's `abort`, is no longer refused as one of a verified function that
  begins at the same offset of the unit (DECLCOVER-021,
  `unit_resource_hardening_test`).

### Checks of each compile

- A compile rechecks its own recorded evidence, compares it with a separately
  generated inventory of claims, and requires a trust closure for each
  proven claim, whether or not evidence is emitted (`docs/ARCHITECTURE.md` 68.1).
- The ABI of each exported verified declaration is compared between the analysed and
  the erased program (`docs/TRUST.md` 30.1).
- The proof search asks each arithmetic question once for a goal, and ends where it
  finds values at which the premises hold and the goal fails, so a claim that is false
  is refused sooner. It proves goals on an operator over two `bool` values or
  comparisons, such as `x |= y`, by each of their values (`e2e_bool_integers`,
  `unit_refuter_test`).
- A value a premise states is used through a conversion at whatever type the goal reads
  it: `byte.value == 178` decides `byte.value &= mask` where the operand is an `unsigned`,
  and `flag.set == 1` decides it for a `bool`
  (`e2e_compound_integer_types`, `negative_compound_integer_types`).
- `cppl-format` and LSP formatting changed more than white space where the style
  asked clang-format for it: they sorted `#include`s, wrote `// namespace`
  comments and wrapped comments longer than the line, and a configuration could
  have them drop braces or rewrite literals. clang-format is now kept from
  whatever changes a token or a comment; every other setting applies as before
  (GRAMMAR.md section 49, `formatter_test`).
- The evidence of one goal is bounded while it is built. A goal that would need more is
  refused as not proven; it used to take the memory of the machine
  (`negative_bit_term_bound`).
- Refused and accepted claims that need a long search are found in less time and memory.
  The refutation search keeps only the nonzero terms of its rows, a candidate proof
  ends at the first goal nothing closes rather than after every case of its premises,
  a proof several facts come from stands in a step once, and what the kernel accepted
  during the search is not checked a second time there. The checks before publication
  and `cppl-recheck` are unchanged, and so is every claim's outcome over the fixture
  suite (`unit_refutation_test`, `unit_nonlinear_arithmetic_test`,
  `unit_automation_compositions_test`, compile time and memory).
- Every compile reads the tokens of its unit in less time, also of a unit that holds no
  C++L. For a unit that includes `<iostream>` the compiler's own process executed 2.9
  times the instructions of 1.1.0 and now executes 1.3 times as many. The tokens read are
  the same (`unit_lexer_test`, `negative_integer_domains`).
- Under a memory safety profile, the compile certifies functions of a standalone scalar
  slice with the resource checker. Every other definition stays refused as not modeled.

### Tools

- Packaging the same Linux build twice now produces identical `.tar.gz`
  and SHA-256 files under the conditions in `docs/INSTALL.md`. The
  installation test compares both files across two staging directories.
- The installed `CpplVerification.cmake` module schedules local Ninja builds
  of verified translation units. It tracks headers and transitive interface
  imports, shares proof search across units and checks the bindings at link time.
- Trust reports connect claims to checked evidence by SHA-256 digest.
  JSON also records the unit, VIR IDs and reachable definitions. Possible
  external calls, dynamic dispatch, Objective-C messages and assembly are
  listed as `UNVERIFIED` with the scope and completeness of the scan.
- CLI JSON and editor diagnostics carry typed binders, assumptions, the
  source goal and the trusted laws offered with rejected evidence. They
  distinguish a missing search from one that found no witness and record
  when a counterexample needs sets and maps to contain no other keys.
- `cppl-lsp` retires pending diagnostics when a document changes or closes,
  even on reopening identical text. Clients requesting diagnostic versions
  receive the version of the compiled document.

- `--cppl-proof-cache-memory=<bytes>` reuses search results across translation
  units in one command without a cache directory. For a persistent directory,
  `--cppl-proof-cache-limit=<bytes>` limits published entries without
  removing old proofs. Both modes stop serializing answers that cannot
  fit, skip redundant dependency walks and recheck every recalled proof
  against the current goal. Local reuse and semantic invalidation are
  implemented for proof search. Compilation still generates each obligation.

- An importing unit can recheck portable Law evidence against its local
  claim and trusted premises. Compiling and linking in one command now
  validates the resulting objects against imported interfaces.
- Proof searches can reuse evidence across units when unrelated declarations
  change definition numbers. The key preserves the order of the dependencies.

- `cppl trust-report` verifies its files and prints what each result rests on, as text or, with
  `--json`, as JSON. It prints no report unless every file verifies and compiles
  (`DEVELOPER_GUIDE.md` 18.4; `e2e_cli_commands`).
- `cppl-lsp` refuses a rename that would change what any name means, answers semantic tokens
  for a range and as what changed, states goals on hover in the words of the source, and says
  which accesses a trusted memory law admits.
- `cppl-lsp` offers a quick fix that adds the arms a `cases` or `induction` statement
  lacks, from the states the compiler matched its arms to, so an arm spelled with
  an alias still counts (`tools/cppl-lsp/README.md`). Completion and hover count
  such an arm too, while it is written, from the arm the compiler records for each
  state.
- `make ci-fast` and `make ci-affected` check a change against `dev` with the tests it can reach
  (`docs/CI.md`).
- `cppl`, `cppl-format`, `cppl-lsp` and `cppl-recheck` answer `--help`, `-h`,
  `--version` and `-v`. `cppl --help` describes C++L's commands and options, and Clang's are
  listed by `cppl --help-hidden` (`DEVELOPER_GUIDE.md` 18.4; `e2e_cli_help`).
  `cppl --version`, and `cppl -v` without an input, name Clang first and C++L last.
- `cppl-dev`, installed beside the compiler except on Windows: utilities that read
  trust reports (`tools/cppl-dev/README.md`). `summary` gives one report's totals,
  `diff` the claims and trust boundaries that changed between two, and `badge` an SVG.
  `snapshot`, `snapshot-summary` and `snapshot-diff` do so for a named set of units.
  `doctor` checks that the compiler installed accepts and refuses what it should.
  `reproduce` writes a source and its diagnostics into a directory for a bug report,
  and `minimize` first removes the lines a refusal does not need.
  `skills` installs, updates and removes the agent skills in a project.
  `lint` reports what `cppl check` and `cppl trust-report` record of each source
  as findings with stable codes, as text, JSON or SARIF 2.1.0. It keeps every
  status and counterexample, does not let a refusal be lowered or suppressed,
  and suppresses other findings only with a reason (`e2e_dev_lint`).
- `cppl check --coverage` prints which claims reference, exercise and constrain
  each enumerator, record member and verified function of a unit, as text or as the
  `cppl-coverage-1` document with `--json`, read off the same compile and
  changing nothing it verifies (`docs/DEVELOPER_GUIDE.md`, "Law coverage";
  `e2e_law_coverage`, `unit_law_coverage_test`).
- `cppl-mcp`, installed with it: a Model Context Protocol server that lets a coding
  agent check, prove, explain and lint the sources of one workspace
  (`tools/cppl-mcp/README.md`). `cppl_lint` answers with `cppl-dev lint`'s JSON for
  one source, under the workspace's `cppl-lint.json` (`e2e_mcp`).
- `cppl-lsp` shows `cppl-dev lint`'s findings for the document an editor holds,
  from the compile it runs anyway, under the same codes, levels and suppressions,
  with suppression comments read from unsaved text. Rules that need the whole
  project or a trust report are named in a `cppl.lint.not-checked` hint, not run
  (`tools/cppl-lsp/README.md`, "Lint findings"; `lsp_lint_test`). The rules are a
  library of their own, `cppl_lint`, built on every platform.
- `cppl-bench`, built and not installed: a comparison of coding agents with and without
  the skills (`ai/benchmark/README.md`).
- A showcase of four defects ordinary C++ compiles and C++L refuses (`ai/showcase/`),
  checked by the test suite with the other examples of the toolkit.
- A CMake starter project with `cppl` as its compiler (`ai/starter-cmake/`).
- `ai/export-toolkit.sh` writes the toolkit, skills and documents of one revision as an
  archive for machines without the repository.
- Agent skills for writing applications in C++L (`skills/`), and a toolkit with checked
  examples, a documentation bundle and a starter project (`ai/`, `llms.txt`).
- Erased headers for native consumers (RFC 0032 CLI-032; `SPEC.md` 44.1,
  TU-005 to TU-010): a header shared between C++L and C, Objective-C, C++ or
  Objective-C++ code compiled without C++L could only be used by that code if
  it carried no C++L. `cppl --cppl-emit-erased-header=<file> <header> [Clang
  options]` now writes the header with each C++L construct replaced by spaces,
  every declaration, linkage specification, macro, include, conditional
  directive and comment kept on its line and column, and compiles nothing. The
  header is read as C++, Objective-C++, C and Objective-C under the command's
  options, and the erased form is written, whole, only once each language that
  read the header reads it as the header with its C++L removed and Clang
  accepts it there; the same header and options give the same bytes, and a
  header with no C++L comes out unchanged. It states no contract: C++L callers
  include the header itself and import the defining unit's verification
  interface. C++L that erasure cannot delete as written is refused with a
  diagnostic, never passed through: a construct a macro spells or a macro that
  expands to C++L, a construct partly in another file or around a line its
  reading skips, C++L on a line no language reads under the options, a line
  directive, a refinement type, a validation, a case split and clauses on a
  function that is not `verified`. No kernel change (`e2e_erased_headers`,
  `negative_erased_headers`, `unit_header_erasure_test`; `docs/STATUS.md`
  "Erased shared headers"; `docs/TRUST.md` TCB-ERASE-013).
- Contract evidence bound to its implementation (RFC 0032 CLI-030; `SPEC.md`
  Annex L.2.2, BIND-001 to BIND-008, and L.5): a caller's claim through an
  imported contract held of whatever object the build linked, since nothing
  tied the object to the interface. Verification-interface format version 4
  names, by SHA-256, the object the compile wrote, binds each record to it and
  to the native symbol defining the function there, which joins the record's
  identity, and names the records the unit's claims rest on; a record is
  written only for a function the object defines once, as code, so an inline
  function or a template instantiation has none. An interface of version 3 is
  refused, and `--cppl-emit-interface` needs a command writing an object with
  `-c`. A compile relying on imported records reports the reliance as
  conditional (`Implementation binding:`, JSON `implementation_binding`). A link
  cppl drives with `--cppl-import-interface` checks before linking that each
  interface is bound by digest to an object it names, each record defined
  there, as code, and by no other input, and every record relied on held; it
  refuses the link otherwise, and its trust report names each record bound and
  what it assumes. Symbols are read by the recorded LLVM installation's
  llvm-nm, each file twice so that a Mach-O weak definition is read as weak,
  and an inline function or an instantiation of a template, which a COFF
  object keeps in a COMDAT section, has no record, while an explicit
  specialization has one. A library build cppl drives with
  `--cppl-emit-interface` and its units' interfaces (`--emit-static-lib`,
  `-shared`) writes the library's interface, naming the library and every
  object it was built from by SHA-256; an archive is read back member by
  member, a shared library's records of functions it does not export are
  marked `unexported` and refused to a unit's own calls, and only what the
  library relies on outside itself is named. A link against the library
  checks it as it checks an object, an archive member by member, and states
  that a shared library loaded at run time is assumed to be the one bound.
  Objects stay ordinary native objects; no packaging, no runtime, no kernel
  change. Frameworks, XCFrameworks and DLLs are not bound yet
  (`e2e_link_binding`, `negative_link_binding`, `negative_link_binding_formats`,
  `e2e_library_binding`, `negative_library_binding`, `unit_archive_test`;
  `docs/TRUST.md` 31.2, TCB-BIND-001 to TCB-BIND-005).

### Certification of a scalar fragment in Rocq

- `CPPL_CAPTURE_REFINEMENT` records the observation of a unit beside its evidence, and
  `tools/formal/cppl-rocq` certifies it for an admitted scalar fragment
  ([`tools/formal/REFINEMENT.md`](tools/formal/REFINEMENT.md)). The result is about the
  modeled semantics of that fragment, not about the native compiler.

### Formal kernel refinement (M7 checkpoint)

- Prove refinement, termination, soundness and consistency for the
  interpreter of the 32 pinned kernel sources. Check the parse and overload
  selection, all checker branches, integer and floating normalization,
  substitution, the linear Builder and the certificate checker. Audit each
  final theorem against an independent statement.
- Model allocation limits, failed requests, object lifetimes and unwinding.
  Check the caller's storage after return or an exception. Compare the
  interpreter with native probes, including operand side effects. See
  `docs/STATUS.md` for the open correspondence of container heaps and
  evaluation order.
- Give a request for more bytes than any object can have a kind of
  `std::bad_alloc` of its own in the model of the library, with the bytes and
  the limit recorded, as `std::allocator` answers it in libstdc++ and libc++.
  The model answered with `std::bad_array_new_length` before.
- Prove the refinement for the text of the kernel sources run one operation at
  a time, from every state in which a caller may call `check` or
  `Context::define` and on every platform. Every such run ends, meets no
  undefined operation and publishes only what the reference checker accepts.
  See `tools/formal/UNR.md` for the host and what stays trusted.
- Write the kernel so that the order in which a compiler evaluates the
  arguments of a call decides nothing. Where one argument is moved from,
  whatever a second one would compute is named before the call. This changed
  sixteen calls, and one `emplace` of a map became `try_emplace`. The
  refinement now holds for every order of these arguments. Results and errors
  are the same. Five helpers move one value more.
- Refuse a `std::ranges::merge` of ranges that are not sorted in the model of
  the library, as C++ does, and prove that the one merge of the kernel runs on
  sorted ranges.
- Harden production kernel arithmetic and accounting: check substitution
  and depth successors, hypothesis-distance narrowing, normalization and
  certificate budgets, Builder variable-index casts and signed Wide
  subtraction/negation; reject unknown floating primitive tags. Resource
  boundary failures may now conservatively refuse. This checkpoint itself
  introduces no proof former.
- The kernel rejects a goal, an evidence or a `Definition` that has an empty or
  moved-from part, at any depth of nesting, and no longer ends in
  `std::bad_variant_access` (RFC 0069). Evidence that was accepted stays accepted.
- Keep the kernel and its reference documentation open to implementation
  changes; preserve semantic version identity and review requirements.
  The release freeze of `SPEC.md` and `GRAMMAR.md` is unchanged.
- New kernel sources for the checkpoint: `ordered_table.hpp` (the owning AVL
  tree behind the five Builder tables and the certificate coefficient
  accumulator), `frame_buffer.hpp` (the checker's locals, assumptions and
  arithmetic facts), `builder_fuel.hpp` (the shared 4096 active-call budget of
  the recursive Builder entries), `term_rebuild.hpp` (single-pass definition
  substitution) and `src/certificate.cpp`; about forty native regressions
  under `tests/formal` (`STATUS.md`, native kernel refinement).

### Reference checker and re-checkable evidence (M5, M6)

- Large formal test captures reuse the encoded context across judgments.
  Composition retains proof trees only for checks that still need them.
- The Rocq checker is extracted to OCaml and linked with Zarith
  (`tools/formal/build-replay.sh`, `ReplayAudit.v`, `ReplayExecution.v`).
  `cppl-coq-replay` translates canonical evidence for it and
  `cppl-coq-checker` runs it; neither feeds a verdict back into the compiler
  or its proof cache (`CPPL_BUILD_COQ_REPLAY`, `DEVELOPER_GUIDE.md` 19.10).
- An opt-in observation build records the final judgment of every candidate
  in `automation::verify` and counts obligations without one, and
  `tools/formal/replay-suite.sh` compares the ordinary suite's judgments with
  the reference checker's (`compiler/automation/src/replay_capture.cpp`).
- Evidence publication compares a separately generated claim inventory with
  the round-tripped canonical document, and manifest v2 binds that inventory.
  `tools/formal/replay-build.sh` captures and verifies an explicit, trusted
  build plan: evidence, interfaces, objects and an optional link, with the
  manifest anchored by an independently retained SHA-256.
- The obligations layer gains an independent structural coverage pass over
  the input VIR and the completed contract graph
  (`compiler/obligations/src/coverage*.hpp`); it checks no proof.
- M5 and M6 stay `PARTIAL` until their closure gates are recorded
  (`STATUS.md`, mechanized soundness model; `CI.md`, reference checker tests).

### Rocq toolchain

- The model moves from `formal/coq` to `formal/rocq`, and the configured proof
  assistant is Rocq 9.3.0 with Stdlib 9.2.0 and OCaml 4.14.2, pinned in
  `tools/formal/rocq-versions.sh` (`KERNEL.md` 17). Earlier audit records
  apply to Coq 8.18.0; a clean Rocq audit is required after the migration.
- `make rocq` builds the model incrementally from its dependency graph
  (`tools/formal/rocq-build.sh`), and formal CI runs under Docker or Podman
  from an isolated source snapshot with a reused proof volume (`CI.md`).

### Website

- `website/` holds the static C++L website: a documentation browser, the
  language handbook, interactive lessons and search, built with Node.js 26
  and no runtime dependencies (`website/README.md`). It is not part of the
  compiler build.

## 1.1.0

Extends V1's verified subset and its proof system. The language specification,
the grammar and the kernel calculus are frozen at 1.1.0 as the RFCs below amend
them (`docs/STATUS.md`, "V1 closure: stability"). Kernel `cppl-kernel-0.13.0`,
formal core `cppl-core-0.13.0` and verification semantics
`cppl-verification-12`: an interface an earlier build wrote is refused, not
read, and a proof-cache entry it wrote is not reused. Floating-point values in
verified code, the concurrency model, a `dynamic_cast` that tests a dynamic
type and `typeid` stay refused by name. Like 1.0.0 it is not production-ready
(`README.md`, "Status"). Each entry names its normative text and its status
row in `docs/STATUS.md`.

### Language and proof system

- Multiple and virtual inheritance, and downcasts (`SPEC.md` CLASS-015,
  CONSTRUCT-065, CONSTRUCT-149, CONSTRUCT-150, CONSTRUCT-151, COVERAGE-053,
  COVERAGE-054, DEFINEDBEHAVIOR-017; `TRUST.md` TCB-OBJ-013). A class was
  decomposed only through one non-virtual base holding only data; now every
  base holding only data is: the class holds each virtual base's members once
  and first, in the order the most-derived class initializes them, then each
  other base's in the order Clang lays the bases out, checked against the
  offsets Clang reports, then its own, and a member of a base is found among
  them by its declaration, so the shared base of a diamond is one subobject. A
  base member is read and written through a derived object, and by the derived
  class's member functions and constructors, which were refused for a base
  holding data; a derived object converts to a reference to any base; an
  aggregate initializer gives each base its own braces and value-initializes a
  base it leaves out; a class declaring no constructor is value-initialized by
  `T x{}` where it is no aggregate, as a class with a virtual base is, and by
  `T x = T()`. A downcast whose object is, beneath its conversions to bases, of
  the class cast to or of one deriving from it designates that object, and a
  `dynamic_cast` to a reference to a base is the conversion to it. Still
  refused by name: a base that is a subobject twice, virtually and otherwise
  included, two members of one name, a base mem-initializer, every other
  downcast -- of an object reached through a reference, of a pointer, and of a
  most-derived object of the base, which is undefined --, every `dynamic_cast`
  that tests a dynamic type, and `typeid`. RFC 0022 rows CONSTRUCT-149, 150
  and 151 are verified, 123 of 151 in all; the diagnostics of CONSTRUCT-065
  and CONSTRUCT-074 name what is not modeled. No kernel change; the bridge's
  correspondence code grows by `clang/src/base_subobjects.cpp` (`e2e_multiple_inheritance`,
  `negative_multiple_inheritance`, `e2e_downcasts`, `negative_downcasts`).
- Float lemma rows 23 to 50 (RFC 0030, `KERNEL.md` 11): `float_fact` concludes
  one of 51 rows, each proven in `formal/rocq/FloatFacts.v` from
  `formal/rocq/FloatOrder.v`, so an obligation on float operands that are not
  literals can be discharged from bounds. They state that a finite value is
  neither NaN nor infinite and one that is neither is finite, that a value
  between finite bounds is finite, that negation keeps the class and reverses
  `fle`, that `flt` gives `fle` and inequality either way round, that `fle`
  and `flt` are transitive together, that `fadd`, `fsub`, `fmul` and `fdiv`
  are monotone in each operand when all three operands are finite, under the
  sign premises that make it true (a divisor's sign is strict), that
  `fsub(x, y)` is `fadd(x, fneg(y))`, and that `fof_int` of a machine integer
  is finite. Kernel and core `0.13.0`; the evidence's form is unchanged.
  `TRUST.md` 5.1 and 41
  (`kernel_float_test`, the `float-row-*` mutation entries).
- A `verified pure` function used in another contract or law (`SPEC.md`
  PURE-008, new; PURE-007, SPECEXPR-003, ARITH-010): one whose contract states
  preconditions was refused there as "not available to the formal core as a
  definition", and is now a definition guarded by them. A contract clause, a
  law, a proof's proposition, a refinement's predicate or a loop invariant
  applying it owes its preconditions at the arguments, under the outcomes of
  the `?:` that select it, as part of what it states; nothing supposes them. A
  verified body calling it owes them as any call's precondition, so a verified
  pure function may apply another. The function may be a static member, a
  member reading its implicit object, which it hands back unchanged, or a
  member taking an explicit object parameter; a clause may call a member on a
  parameter passed by value, and one on a reference parameter is refused by
  name. A pure
  function that is not verified, a measure and a proof's argument applying one
  are refused by name, and so is a validation of a refinement whose predicate
  applies one. A contract's identity across units follows the preconditions of
  each verified pure definition it reaches, at any depth. No kernel change;
  part of `cppl-verification-12`; status row "`pure`" (`docs/TRUST.md`
  TCB-CALL-008; `e2e_verified_pure_applications`,
  `negative_verified_pure_applications`, `negative_cross_tu`).
- Braces left out of a nested member (C++ [dcl.init.aggr]; `SPEC.md`
  CONSTRUCT-112, REFINEOBL-002): `Seg s{x, 2u};` for a `Seg` whose first member
  is a `Point`, `unsigned g[2][2] = {x, 2u, 3u};`, `std::array<Point, 2> ps{x,
  2u, 3u};`, a mem-initializer `cells{x, 2u, 3u}`, and a returned or assigned
  list are matched by position as C++ matches them: an element that is neither
  a braced list nor a value of a class begins the nested member's own members,
  and every member no element reaches is value-initialized or takes its default
  member initializer. Before, each was refused. Braces left out of a member
  whose class declares a constructor or has a base stay refused by name
  (`docs/TRUST.md` TCB-OBJ-010; `e2e_brace_elision`, `negative_brace_elision`).
  The matched pairs in `negative_member_storage` and
  `negative_control_effects_adversarial` that pinned the refusal now pin a
  false claim each.
  A string literal for a character array, as in `Text t{"abc", 'x'};`, alone,
  braced, nested or in an array of records, initializes the whole array (C++
  [dcl.init.string]) and is refused by name for that array; it was read as the
  array's first element and refused for a reason that named another member.
  A braced list of a class whose objects are not modeled where it stands, as
  `return Lock{v};` for a class with a destructor, is refused with the reason
  its class is not modeled, not as a list in a place lists are not values
  (`negative_brace_elision_adversarial`,
  `negative_destructor_casts_adversarial`,
  `negative_member_forms_adversarial`).
- Control may leave an unsafe block (SPEC.md 26, UNSAFE-005, C.11,
  COVERAGE-040): a `return`, a `goto`, or a `break` or `continue` of an
  enclosing loop or switch inside a block was refused, and is now a path of its
  own, taken on an unknown condition from the block's end state. It owes what
  the jump owes anywhere, and a value it returns is unknown within the result
  type, member by member for a record. A refined record returned there and a
  computed `goto` are refused by name (`e2e_unsafe_exits`,
  `negative_unsafe_boundary`).
- Floats in the kernel (RFC 0030): the core gains the types `float(binary32)`
  and `float(binary64)`, the literal `flit`, well typed only when canonical,
  the sixteen primitives `fprim` (`fadd` to `fconvert`), and the rule
  `float_fact`, which concludes one of 23 rows proven in
  `formal/rocq/FloatFacts.v`. Normalization folds a primitive on literals by an
  integer-only transcription of the proven evaluation (`FloatKernel.v`), and
  otherwise only orders the operands of `fadd` and `fmul`. Kernel and core
  `0.12.0`; evidence gains `(float F)`, `(flit F BITS)`, `(fprim OP TYPE ...)`
  and `(float_fact K TYPE ...)`. Tested by the vectors of `FloatExamples.v`, by
  comparison with the host's IEEE hardware, and against the finite model.
  Verified code does not use floats yet. `KERNEL.md` 2 to 15, `TRUST.md`
  TCB-CORE-003, 004, 008 and 009.
- Proof `let` (RFC 0024): `let h : P = e;` and `let h : P = { ... }` establish
  and name an intermediate proposition. Elaborates to implication introduction
  and elimination; no kernel change. `SPEC.md` WORD-002, 15.6.7 (`PROOF-012` to
  `PROOF-015`); `GRAMMAR.md` 5.10.
- Shifts and bitwise operators in verified code (`<<`, `>>`, `&`, `|`, `^`,
  `~` and their compound assignments), lowered exactly onto the ring, quotient
  and remainder primitives, with the shift-count, negative-operand and signed
  left-shift obligations of `ARITH-005`, `DEFINEDBEHAVIOR-004` and
  `DEFINEDBEHAVIOR-005`; no kernel change. RFC 0022's rows `CONSTRUCT-021` and
  `CONSTRUCT-033` to `CONSTRUCT-037` move from refused to verified.
- `throw` on a verified path (`SPEC.md` 33, Annex K.1): the path owes no
  postcondition; the thrown value's evaluation owes its obligations. Handlers
  stay refused. `docs/TRUST.md` §23. RFC 0022's row `CONSTRUCT-103` moves from
  refused to verified.
- Existential quantification (RFC 0023): `exists (T x) { P }` in laws, proofs
  and contracts, proven only by a witness the kernel checks, and opened as a
  premise. Two kernel rules, existential introduction and elimination
  (`KERNEL.md` rules 16 and 17), proven sound in the Coq model; the kernel and
  formal core move to `cppl-kernel-0.10.0` and `cppl-core-0.10.0`. `SPEC.md`
  EXISTS-004, EXISTS-005.
- The mathematical integers `@Z` and `@N` (RFC 0026) in laws, proofs,
  contracts, loop clauses and ghost declarations, with exact arithmetic,
  truncating division and the conversions `@Z(x)` and `@N(x)`; refused where
  the program runs, and erased completely. The kernel gains the integer type
  of width 0, with no new rule, and moves to `cppl-kernel-0.11.0` and
  `cppl-core-0.11.0`; machine types are unchanged. `@N` is `@Z` with its
  nonnegativity owed and supposed. `@Seq`, `@Set` and `@Map` stay refused.
  `SPEC.md` 19.1, CXXTYPE-011 to CXXTYPE-014; `KERNEL.md` 3; `docs/TRUST.md`
  5.1; status row "Mathematical integers `@Z` and `@N`".
- Signed shifts follow the language mode the Clang driver compiles in
  (`ARITH-014`): from C++20 a signed shift owes only its count. `char8_t`,
  `char16_t`, `char32_t` and `wchar_t` are modeled as the integers Clang gives
  them, and an integer cast to a scoped enumeration as the conversion to its
  fixed underlying type. The verification semantics moves to
  `cppl-verification-10`.
- Locals declared without an initializer (`DEFINEDBEHAVIOR-010`,
  `STORAGE-004`): scalars, and each scalar member and element of a struct, an
  array or a `std::array`, which default initialization leaves indeterminate.
  Each read owes, as a definedness condition the kernel proves, that the path
  assigned what it reads, through short-circuiting, correlated conditions,
  variable indices, which owe the flag of the element they select, and loops,
  whose invariants state it by reading the local where it was assigned. Refined
  locals owe their predicate at each write. A new VIR node, `InitializedRead`;
  no kernel change. Uninitialized reads move from `SPECIFIED` to `IMPLEMENTED`.
- A default member initializer that is a constant of its member's scalar type
  now gives the member its first value, both under default initialization and
  where an aggregate initializer leaves the member out; one that is not is
  refused by name, as before.
- `goto` (`COVERAGE-040`, `EDGECASE-089`): a jump forward to a label in a
  statement list that encloses it, out of loops and switches, with only what
  every path into the label establishes used after it. The label may name an
  expression statement, and may follow a `return`. A backward `goto`, a jump
  into a statement or past a declaration, and a computed `goto` are refused.
  RFC 0022's row `CONSTRUCT-099` moves from refused to verified.
- Condition variables of `while` and `for` loops (`LOOP-001`): declared anew
  at each iteration's head, initializer effects included, and tested there; an
  invariant or a measure naming one is refused by name. No VIR or kernel
  change.
- Braced lists as values (`VERIFIED-022`, `REFINEOBL-002`): a braced list
  returned or assigned whole (`return {x, y};`, `return T{x, y};`,
  `p = {p.b, p.a};`) is the object C++ list-initializes from it, each member
  bound at its declared type so a refined member owes its predicate there,
  elements evaluated in the order written with their effects; a scalar's
  braced list is its element or, empty, its zero (`unsigned y{};`,
  `y = {x++};`). Lists naming their members (`Pair p{.b = 2u};`) initialize
  each member named and value-initialize the rest; a designator C++ does not
  have is refused by name. No VIR or kernel change. `TRUST.md` TCB-OBJ-010,
  TCB-AGGREGATE-001.
- Side effects inside an expression (`EXPR-002`, `EXPR-020`, `COVERAGE-019`):
  an assignment, a compound assignment, `++` and `--` whose value is read, and
  the comma operator inside another expression, `while`, `for`, `do` and
  `switch` conditions included, the initializer of an `if` or `switch`
  condition variable, the elements of a braced list in the order C++ gives
  them, and, from C++17, an assignment's right operand before its left
  (`a[i] = i++`, `x = x++`, `x += x++`; still refused in C++14, where they are
  undefined). Each is lowered as a write of its own in the order C++ evaluates
  it, and the expression reads the value it yields. A write another access to
  the same storage is not sequenced with is
  refused, so no unsequenced modification is accepted, and so is an effect
  `&&`, `||` or `?:` evaluates only on some paths. No kernel change. RFC
  0022's row `CONSTRUCT-052` moves from refused to verified.
- `std::optional`, `std::variant` and `std::expected` with scalar payloads:
  observation, payload reads that owe their state, and writes
  (`docs/TRUST.md` §28.2, TCB-LIB-012 to TCB-LIB-014).
- Virtual functions and their overrides (RFC 0025, `SPEC.md` CLASS-016 to
  CLASS-018, `CONTRACT-014`): a verified virtual function, with or without a
  body, is verified against its contract, and every override, whether it says
  `override`, `final` or nothing, is checked substitutable for each verified
  function it overrides by two kernel obligations (precondition no stronger,
  postcondition no weaker); an unverified override is refused where it is
  declared. A call dispatched through a base reference, a pointer under
  `readable` or the implicit object owes the static type's precondition,
  supposes its postcondition and rests on every override's contract. It is
  admitted only where the unit sees every override: the function or its class
  is `final`, or the class has internal linkage, and no class template may
  override it (`docs/TRUST.md` TCB-VIRTUAL-004, TCB-DISPATCH-001 to
  TCB-DISPATCH-003). Virtual functions that may write their object, capabilities
  and measures on them, and recursion closed by dispatch stay refused. A member
  function of a class whose bases hold no data members is now modeled, and a
  qualified call `object.Base::f()` is the statically bound call it is. RFC
  0022's rows `CONSTRUCT-059`, `CONSTRUCT-146` and `CONSTRUCT-147` move from
  refused to verified; "Virtual-function contracts and overrides" moves from
  `SPECIFIED` to `PARTIAL`. No kernel change.
- Concurrency in a verified body is refused by name at the use (`SPEC.md`
  CONCUR-003, Annex Y.30 to Y.37): threads, atomics, mutexes and locks,
  condition variables, latches, semaphores, barriers, futures and promises.
  Before, each was refused only by whichever part of its library
  implementation the lowering failed on first. Nothing unsound was accepted.
- The standard library families with no model are refused by name at the use
  in a verified body (`SPEC.md` STDMODEL-001, Annex Y): the sequences and
  associative containers other than `std::vector` and `std::basic_string`, the
  adaptors, `std::mdspan`, `std::string_view`, the smart pointers, the
  type-erased callables, `std::reference_wrapper`, `std::filesystem`,
  `std::chrono`, `std::pmr`, `std::ranges` and the standard algorithms.
- Casts and byte views in a verified body are refused by name at the cast or
  call (`SPEC.md` DEFINEDBEHAVIOR-012, DEFINEDBEHAVIOR-017, DEFINEDBEHAVIOR-024,
  Annex Z.22 to Z.24): `reinterpret_cast`, `const_cast`, `dynamic_cast`, a
  downcast by `static_cast` or a C-style cast, a cast to or from a pointer of
  another type, `memcpy`, `memmove`, `memcmp`, `memset`, `std::bit_cast` and
  their builtins. The RFC 0022 rows `CONSTRUCT-065` to `CONSTRUCT-067` and
  `CONSTRUCT-149` now name the cast; before, most were refused only by the
  type of the local they initialized.
- A verified function returning a reference is refused by name (`SPEC.md`
  CONTRACTCOMP-012, Annex Z.5): its result is an alias of storage that must
  outlive the call, which no contract here states. Before, it was refused as a
  type that is not modeled. Pointer results, and temporaries bound to local
  references, are tested: a pointer result proven not null grants no
  capability over its pointee, and a temporary is exactly the value computed
  (`e2e_reference_results`, `negative_reference_results`).
- A verified function declared not to throw may neither throw nor call a
  function that is not declared not to throw (`SPEC.md` DEFINEDBEHAVIOR-026,
  EXCEPTCONCUR-002, Annex Z.34). Before, a `throw` there was lowered as an exit
  that owes no postcondition, though the exception ends the program through
  `std::terminate` instead; no false claim was proven, since termination does
  not return, but exception freedom was implied where nothing showed it.
- A side effect written in a specification, an assignment, a compound
  assignment, an increment or a decrement in a contract or a loop clause, is
  refused by name (`SPEC.md` DOMAIN-004). Before, it was refused by the
  storage it wrote. Purity and specification admissibility are tested where
  they were not: reads through references and raw pointers in pure functions,
  undefined pure declarations, `verified pure`, pure members, literals, global
  reads, `self` outside a refinement, and proofs named by runtime code
  (`negative_purity`, `negative_specification_admissibility`).
- Entry values `old(e)` in a postcondition (`SPEC.md` 11.4, VERIFIED-031,
  JUDGMENT-006): `e` read in the function's entry state, for a reference
  parameter, the members of an object one designates and the implicit
  object's members; a by-value parameter's is the value passed. A return path
  instantiates them at the values the function was entered with, a call at
  its arguments before the call, an override check both functions at the
  same ones, and a caller in another unit from the interface. The formal form
  takes precedence over any C++ entity named `old` (WORD-001, WORD-007);
  elsewhere `old` stays an ordinary name. `result` and a nested `old` inside
  the form, a variable of static storage and storage a pointer designates are
  refused by name. No kernel change. `docs/TRUST.md` §13.
- Constructors (RFC 0027, `SPEC.md` CONTRACT-011, CLASS-004, REFINEOBL-007,
  COVERAGE-055): a constructor marked `verified` is verified against its
  contract, its precondition over its parameters and its postcondition over the
  object it constructs, with its members initialized in the order C++ runs
  them: mem-initializers in declaration order, then constant default member
  initializers, then the body. Each member starts indeterminate, so a read
  before its initialization owes an assignment, and a refined member owes its
  predicate where it is initialized. What a constructor initializes is its
  summary: it owes each such member assigned wherever it returns, and its
  postcondition reads no other, nor any member under `old(...)`, since none
  holds a value on entry; `old` of a parameter is its value. A construction in a verified body (`T t(a);`,
  `T t{a};`, `T t = T(a);`, `T t;`) owes the precondition, supposes the
  postcondition and seeds each member's `DEFINEDBEHAVIOR-010` flag from the
  summary, so a member the constructor leaves out owes a write before a read.
  Delegating and inherited constructors, bases that construct or hold data,
  members whose class constructs, copy and move constructors, exceptions that
  may escape a constructor, function-try-blocks and virtual calls on the object
  under construction are refused by name.
  `docs/TRUST.md` TCB-OBJ-011; RFC 0022's rows `CONSTRUCT-062` and
  `CONSTRUCT-140` move from refused to verified; status row "Constructor
  contracts and construction" is `PARTIAL`. A new field on `InitializedRead`
  names the site of the read for its diagnostic; no kernel change.
- Bit-fields of the program's own structs and classes (`SPEC.md`
  DECLCOVER-011, CONSTRUCT-122) of integer, `bool` or enumeration type: a
  narrow bit-field is an integer of its width, read as that value at its
  declared type, which promotes by the width as Clang records, and a place of
  its own apart from the bit-field beside it. Every store, assigned,
  initialized, through a reference, a pointer or the implicit object, owes that
  the bit-field holds the value, signed or unsigned, since C++ leaves the value
  of one that does not to the implementation (C++20 [expr.ass], [dcl.init];
  ARITH-008); ordinary code may still rely on it. An unnamed bit-field is
  passed over, as C++ does; a `const` reference binds a temporary. Refused by
  name: a bit-field wider than its type, a refined one, one of a union, a
  bit-field's default member initializer, which libclang does not expose, and
  an increment, decrement or compound assignment of a narrow bit-field
  (ARITH-013). No kernel change: the core's integer types of each width carry
  the range. RFC 0022's row `CONSTRUCT-122` moves from refused to verified.
  `docs/TRUST.md` TCB-AGGREGATE-005.
- Three-way comparison in verified code: a built-in `<=>` of integers, `bool`
  values or enumerations tested against literal 0 where it stands, by a
  comparison operator on either side or by `std::is_lt` and its kin, is the
  same relation between its operands; any other use of an ordering stays
  refused by name. No kernel change. `docs/TRUST.md` TCB-ARITH-006. RFC 0022's
  row `CONSTRUCT-044` moves from refused to verified.
- Structured bindings in verified code: `auto [a, b] = e;` copies `e`, and
  `auto& [a, b] = e;` and `const auto& [a, b] = e;` alias it, for a class of
  the program's own and a built-in array; each name is the member or element
  its position selects, so writes reach the copy or the original as C++ says.
  Library and tuple-like classes, bases, bit-fields, object members and
  expressions with a side effect beside a name stay refused by name. No kernel
  change. `docs/TRUST.md` TCB-AGGREGATE-004. RFC 0022's row `CONSTRUCT-112`
  moves from refused to verified.

- A member of class or array type a verified constructor initializes by a
  braced list, `: level{x, x + 1u}`, is initialized leaf by leaf as a local of
  its type is, a member the list leaves out from its default member initializer,
  else the zero of its type (`SPEC.md` CONTRACT-011, CLASS-015, RFC 0027;
  `e2e_constructors`, `negative_constructors`; `docs/TRUST.md` TCB-OBJ-011).
  Any other mem-initializer of such a member, such as a copy, is still refused.
- Destructors (RFC 0028, `SPEC.md` CONTRACT-012, CLASS-005, STMT-008,
  COVERAGE-056): a destructor marked `verified` is verified against its
  contract, its precondition over its object and its postcondition reading a
  member only as `old(...)`, since the object's lifetime has ended where it
  returns. A local of its class is destroyed where its lifetime ends, at the
  end of its block and at each `return`, `break`, `continue` and forward
  `goto` that leaves it, after a returned value is computed and in reverse
  declaration order: each destruction owes the destructor's precondition and
  reads each member, so a member left indeterminate owes an assignment.
  Virtual destructors, members and bases whose destruction runs code, locals
  an init-statement or a condition declares, static locals, elements, members,
  temporaries, copies, explicit destructor calls, a `throw` while such a local
  is alive and a call then that may end by an exception are refused by name.
  `docs/TRUST.md` TCB-OBJ-012; RFC 0022's row `CONSTRUCT-141` moves from
  refused to verified; status row "Destructor contracts and scope-exit
  destruction" is `PARTIAL`. No kernel change.
- Derived-to-base conversion (RFC 0029, `SPEC.md` CLASS-015): a class whose
  one base is not virtual, holds only data and declares no constructor,
  destructor or virtual function has the base's members first among its own,
  so a base member is read and written through a derived object, in a body and
  in a contract, a derived object is handed to a `const Base&` parameter
  implicitly or by a cast to the reference, and a derived aggregate is
  initialized with its base's own braces. Multiple, virtual, polymorphic and
  constructing bases, a member shadowing a base's, pointer upcasts, copies of
  a base, base member calls on a derived object, member functions and
  constructors of a class whose base holds data, and a base handed to a call
  that may write it, by its own reference, by unsafe code or by another
  argument that may alias it, are refused by name. `docs/TRUST.md` TCB-OBJ-013;
  RFC 0022's row `CONSTRUCT-148` moves from refused to verified; status row
  "Derived-to-base conversion (prefix bases)" is `PARTIAL`. No kernel change.
- Member function calls under another spelling, on the program's own
  classes: a subscript `o[i]` calling a verified `operator[]`, a call `o(x)`
  calling a verified `operator()`, and a conversion of `o` by a verified
  `operator T()` to an integer, `bool` or an enumeration, implicit, cast or
  a condition (`SPEC.md` CONSTRUCT-056, CONSTRUCT-061, CONSTRUCT-063). Each is
  the member call it runs, through the same path: contract composition, the
  implicit object, default arguments and the callee's writes to its object.
  A conversion function may now be verified, its `result` a value of the type
  it converts to, with `explicit` before or after `verified`; `SPEC.md`
  WORD-015 and `GRAMMAR.md` 7 and 12 say so. Refused by name: other
  overloaded operators, operators of library types, a lambda's call operator
  (CONSTRUCT-078 stays refused), `std::function`, a reference result, and a
  conversion to any type but a scalar or by a virtual function. RFC 0022's
  rows `CONSTRUCT-056`, `CONSTRUCT-061` and `CONSTRUCT-063` move from refused to
  verified. No kernel change. `docs/TRUST.md` TCB-OPERATOR-001 (`e2e_operator_calls`,
  `negative_operator_calls`).
- Member function forms (`SPEC.md` WORD-015, CLASS-003, CLASS-012,
  CONSTRUCT-056, CONSTRUCT-061): ordinary decl-specifiers after `verified`,
  `verified static unsigned f()` or `verified unsigned static f()`, stay on the
  declaration and out of the type of `result`, where before the contract's
  probes failed with a raw C++ error; `pure` or `unsafe` after one, and a
  return type deduced from `auto` after one, are refused by name. A trailing
  return type, `verified auto f() -> unsigned`, is the type of `result`, after
  a member's qualifiers too; before, the probes declared `result` as `auto`,
  and one after qualifiers was refused as deduced. In C++23 a
  static `operator()` or `operator[]` written on an object, `Twice{}(x)` or
  `t[i]`, is verified as the call its class names, with its arguments past the
  object; before, it was refused. A member function with an explicit object
  parameter of its class's type, `this C& self`, `this const C& self` or
  `this C self`, is verified as a function whose first parameter is its
  object, and `o.f()` passes `o` there; one whose object's type is deduced,
  `this auto&& self`, is refused by name. No kernel change. `docs/TRUST.md`
  TCB-OBJ-014, TCB-OPERATOR-001 (`e2e_member_forms`, `negative_member_forms`,
  `negative_operator_calls`).
- A side effect written in a law's proposition, in either form, or in a
  proof's is refused by name (`SPEC.md` DOMAIN-004). Before, it was refused as
  a proposition the implementation did not resolve.
- Products of unknowns in verified code (`SPEC.md` ARITH-003, ARITH-006;
  `KERNEL.md` 12): where the path bounds each factor by constants -- a
  precondition, a guard, a refinement, an invariant -- a product of two to four
  factors is bounded by the products of the bounds and related to its factors
  by the four McCormick inequalities, a square of either sign is not negative,
  and a common factor that is not negative keeps the order of the other two.
  A signed product's representability is proven where the factors' ranges,
  rounded out to powers of two, keep every product within the type. Automation
  proves monotonicity of a product over a bounded range by unsigned induction
  and derives the rest from it; the kernel checks every lemma and every use,
  and no kernel rule or trusted lemma is added. A quotient by an unknown
  divisor stays unknown. The matched pair `settled` and
  `split_needed_for_contract` now divides by `result + 1u`, since its former
  claim `result * result == result` verifies without the split. The
  verification semantics moves to `cppl-verification-12`; `docs/TRUST.md` 6;
  status rows "Signed `+` `-` `*` and unary `-`" and "Arithmetic automation"
  (`e2e_nonlinear_arithmetic`, `negative_nonlinear_arithmetic`,
  `unit_nonlinear_arithmetic_test`).
- A verified call of `bool` result as a condition: `if`, `else if`, `!`, `&&`,
  `||`, the conditional operator, a condition variable, a local holding the
  result, and `while`, `do` and `for` conditions (`SPEC.md` 12.7, EXPR-007).
  The caller supposes the callee's postcondition of the result the condition
  tests, on the routes where C++ evaluates the call, and owes its
  precondition there. Before, a postcondition `result == (x > 0u)`, C++'s
  equality of the two promoted to `int`, told the branch nothing, because the
  kernel's arithmetic reads a comparison inside a value as an unknown zero or
  one. The automation now takes cases on such a comparison and restates the
  premise with each case's value, by conditional and equality elimination,
  within a bounded budget (`compiler/automation/src/boolean_cases.cpp`); the
  same split closes a loop's exit from `result <-> (x < n)`. No kernel change
  (`e2e_bool_call_conditions`, `negative_bool_call_conditions`). The split
  on an implication's antecedent also proves two claims
  `negative_integer_domains_adversarial` expected refused although they hold:
  a precondition `x < y -> @N(x) - @N(y) >= 0`, or a conditional arm that puts
  the subtraction under `x < y`, says `y <= x`. They are now among its true
  claims, and the refused cases put the subtraction where nothing owes it.
- A `bool` used as an integer (`SPEC.md` EXPR-007): a comparison written in
  place, `(x != 0u) + 7u`, a local holding one, a negated one, two added or
  subtracted, a local a branch sets, a parameter, a verified call's result and
  a loop adding one each iteration are proven to be 1 where the `bool` holds
  and 0 where it fails. Before, a comparison C++ converts to an integer was an
  unknown zero or one to the kernel's arithmetic, so `const bool f = x != 0u;
  return f + 7u;` was not shown to be `x != 0u ? 8u : 7u`. The case split
  above now also restates the goal with each case's value and carries the
  proof back by equality elimination. No kernel change (`e2e_bool_integers`,
  `negative_bool_integers`).
- A structured binding of a class with bit-fields: each name designates the
  bit-field, of the object or of the copy ([dcl.struct.bind]), read as the
  bit-field widened and promoted by its width, and written as a store into it
  that owes that the width holds the value (`SPEC.md` CONSTRUCT-112,
  CONSTRUCT-122; `docs/TRUST.md` TCB-AGGREGATE-004, TCB-AGGREGATE-005). Before,
  such a binding was refused. A refined bit-field, one wider than its type, and
  an increment or compound assignment through a name bound to a narrow
  bit-field stay refused by name (`e2e_bit_field_bindings`,
  `negative_bit_field_bindings`). This entry and the two above change what
  verifies, also under `cppl-verification-12`.
- Floating-point definedness and target (`SPEC.md` FLOAT-003, FLOAT-004; RFC
  0030, Decisions). FLOAT-003 makes a division by a zero, an overflow, an
  invalid operation and an out-of-range conversion to an integer definedness
  obligations, read as the C++ standard's text states them, even where an IEC
  559 target defines them. FLOAT-004 limits floating-point verification to IEC
  559 binary32 and binary64 with no excess precision, no contraction and no
  relaxed semantics, and fails closed elsewhere. It reports the default
  floating-point environment as an assumption beside each claim that rests on
  it, never as a kernel fact. Nothing verifies differently yet: floating-point
  values stay refused.
- Variadic verified templates, fold expressions and pack expansions (`SPEC.md`
  42, G.9, G.10 TEMPLATE-004): a contract on a variadic template was refused as
  not resolved, and is now instantiated at each specialization's own pack and
  checked there. Each fold is verified as Clang expands it, with C++ grouping
  and the empty-pack values `true`, `false` and `void()`, and every expanded
  operation owes its own obligations; a comma fold runs as a sequence of
  statements, an expansion in call arguments, braced lists and a contract's
  `pure` call passes one argument or element per pack element, `sizeof...` is
  the pack's length, and a fold may be a whole `if` condition. An element of an
  expanded pack is shown as `values...[1]` in diagnostics and counterexamples.
  C++26 pack indexing is refused by name. No kernel change. RFC 0022's rows
  `CONSTRUCT-079` and `CONSTRUCT-081` move from refused to verified, as part
  of `cppl-verification-12`; status row "C++
  template interoperability" (`e2e_fold_expressions`,
  `negative_fold_expressions`).
- A braced list passed for a record parameter taken by value or by `const`
  reference (`sum({x, x})`, `total({.a = x})`, `sum(Pair{x, 2u})`) is the
  object the parameter is initialized with, formed as a local's initializer
  is: elements in order with their effects, a member left out at its default
  member initializer or zero, a refined member owing its predicate
  (`VERIFIED-022`, `REFINEOBL-002`, `EXPR-002`). A list an rvalue reference
  binds, or in an operand evaluated only on some paths, is refused by name. No
  kernel change (`e2e_braced_arguments`, `negative_braced_arguments`).
- From C++17, a subscript whose index is a call that writes what it is handed
  (`values[next_index(i)]`, read, assigned or updated) lowers the call as a
  step after the object, as C++ [expr.sub] sequences it, and selects the
  element at the value it returned, owing its bound there (`EXPR-002`,
  `CONSTRUCT-055`, `CONSTRUCT-056`). The element read is the symbolic-index
  read, any value of its type. An object naming what the call writes, and the
  form in C++14, are refused by name. No kernel change (`e2e_indexed_calls`,
  `negative_indexed_calls`).
- A local declared without an initializer may be handed by mutable reference
  to a verified function of the unit that assigns that parameter for its
  caller -- an integer, `bool` or enumeration its definition assigns whole,
  before any other use, on every path by which it returns -- and read after
  the call at the value the callee's contract states (`VERIFIED-041`,
  `VERIFIED-033`, `DEFINEDBEHAVIOR-010`). The callee's verification enters such
  a parameter holding no value and owes it assigned at each return. Handed to
  any other call, the local is still owed assigned at the call, now named as
  handed to a call not shown to assign it. No kernel change; `docs/TRUST.md`
  TCB-EFFECT-007 (`e2e_out_parameters`, `negative_out_parameters`).
- Lambdas (`SPEC.md` B.23 EXPR-029, F.13, COVERAGE-071, COVERAGE-072,
  CONSTRUCT-078): every lambda in a verified body was refused, and a lambda the
  body creates as a local and only calls, or calls where it is written, is now
  verified where each call stands, its body lowered as Clang resolved the call
  -- a generic lambda's specialization, variadic ones included. Each operation
  and call of the body owes its obligations there; arguments, default
  arguments and refined parameters and results are bound as any call binds
  them; a copy, explicit, by `[=]` or by an init-capture, holds the value where
  the closure is created; a capture by reference is the caller's storage, its
  writes owing what any write owes; `this`, captured, is the caller's implicit
  object; and a call's writes are carried by loops and counted in an
  expression's sequencing. Refused by name: a closure named other than to call
  it (copied, passed, returned or stored, which also closes recursion through
  one) or in an unsafe block, a `mutable` lambda, a capture of `*this` or a
  pack, an init-capture by reference or one that acts, copies, parameters and
  results other than integers, `bool` and enumerations, a body with a loop,
  `switch`, `goto`, `throw`, `try`, inline assembly or C++L clause, a C
  variadic operator, a call evaluated on some paths only or unordered beside
  what its body may reach, a call around or with a destructor the body runs,
  a lambda in a clause or a `pure` function's definition, and the standard
  library's algorithms and `std::function`. No kernel change.
  RFC 0022's row `CONSTRUCT-078` moves from refused to verified; the earlier
  refusals in `negative_verified_functions`, `negative_verified_locals`,
  `negative_operator_calls` and `e2e_refinement_flow` now pin a false claim
  each, or a form still refused. `docs/TRUST.md` "Lambdas, as implemented";
  status row "C++ template interoperability" (`e2e_lambdas`,
  `negative_lambdas`).
- Unscoped enumerations without a fixed underlying type (`SPEC.md` ARITH-008,
  DECLCOVER-007): such an enumeration holds the values of the narrowest
  integer type holding its enumerators, signed where one is negative
  ([dcl.enum]/8), and is now modeled as that type, so `enum Phase { idle,
  busy, done }` holds 0 to 3. An integer cast to one owes that its value is
  one of them, which C++ otherwise leaves undefined ([expr.static.cast]/10),
  and was refused before; a value of one converts to an integer type as that
  value and to `bool` as whether it is nonzero; a bit-field at least as wide
  as its values holds each; and any enumeration's value cast to an integer
  type is that value converted, where only a cast to its underlying type was
  modeled. Whether the underlying type is fixed is read from the declaration
  Clang prints, and a cast to an enumeration whose printed declaration shows
  neither, or whose enumerators are all 0, is refused by name. No kernel
  change; this changes what verifies, also under `cppl-verification-12`
  (`e2e_unscoped_enumerations`, `negative_unscoped_enumerations`,
  `negative_enum_casts`; `docs/TRUST.md` 17).
- Bounds of `&`, `|` and `^` of two unknowns, and claims about a shift by an
  unknown count (`SPEC.md` ARITH-005, CONSTRUCT-035 to CONSTRUCT-037). The core
  states `x & y` over every bit of each operand, which linear arithmetic did
  not relate to `x` or `y`, so `x & y <= x` stayed unresolved. For each
  unsigned type the automation now builds one lemma, by blocks of bit positions
  merged as the core sums them, and the kernel checks it: `x & y` is at most
  each operand, `x | y` is at least each and, where `x + y` does not wrap, at
  most it, and `x ^ y` is at most `x | y`. The same bounds hold for signed
  operands that the path shows are not negative, and for the compound
  assignments. A shift by an unknown count, `x >> k`, was a selection among
  every count, and proving it needed more case splits than the automation's
  budget. It is now split from its root, once per condition, under a budget of
  its own (`kMaxCountSplits`), and each case the path's premises exclude closes
  by their refutation, so `x >> k <= x` and `x >> k <= x / 2` where `k >= 1`
  verify. A claim one step past these is refused with its counterexample. No
  kernel change; this changes what verifies, also under `cppl-verification-12`
  (`e2e_bit_bounds`, `negative_bit_bounds`, `unit_bit_bounds_test`; status row
  "Shifts, bitwise operators", which stays `PROTOTYPE`).

### Tools

- Optional verification in an existing build (`docs/DEVELOPER_GUIDE.md` 19.9;
  `SPEC.md` 3.2): contracts written through a project's own macros, empty for
  its usual compilers and expanding to C++L syntax where a build that verifies
  defines a switch, so a project keeps its toolchain and runs `cppl` as a
  separate gate (`e2e_optional_annotations`).
- Proof evidence: `--cppl-emit-evidence` writes every proof the kernel
  accepted, with its proposition, trusted premises and certificates, as the
  versioned canonical text `cppl-evidence 1`, and `cppl-recheck` puts each to
  the kernel again in a process that links nothing but the kernel and the
  format (`docs/TRUST.md` 32.3, TCB-RECHECK-001 to TCB-RECHECK-005).
- `cppl build`, `cppl check`, `cppl prove` and `cppl explain` (`ROADMAP.md`
  Phase 18), on the existing driver and its flags; `cppl file.cpp -o out` is
  unchanged. `build` compiles as the driver always has. The other three run
  Clang with `-fsyntax-only` and write nothing: `check` verifies, `prove` adds
  a line per obligation with its status and what decided it, and `explain`
  prints each unproven obligation's quantified variables, hypotheses, goal and
  why it failed, or one obligation named by `--cppl-obligation=<id>`. Status
  rows `cppl build`, `cppl check`, `cppl prove`, `cppl explain`.
- Counterexamples (`SPEC.md` CEX-001, CEX-002): when an obligation is not
  proven and its goal quantifies over integers, a bounded search over edge
  values and the goal's own literals may add the note `counterexample: the
  goal is false when x = ..., y = ...`. It appears in diagnostics,
  `cppl explain`, and editor hover and related information. A counterexample is
  a diagnostic and never evidence: finding one, or not finding one, changes no
  verdict (`docs/TRUST.md` §6). Status rows Counterexample extraction,
  Counterexample feedback, Counterexample UI.
- Proof-search cache: `--cppl-proof-cache=<dir>` keeps what automation's proof
  search found, keyed by SHA-256 over the goal, the definitions it calls and
  the compiler's identity, as one-obligation proof evidence `cppl-recheck`
  reads. A later search for the same question is offered the proof, which the
  kernel checks again for the goal asked; a stale, corrupt, foreign or rejected
  entry costs a search. Verdicts, diagnostics, trust reports, interfaces,
  evidence and object files are the same with and without it, the trust report
  does not mention it, and `--cppl-proof-cache-stats=<file>` writes how it was
  used. Outside the TCB (`docs/TRUST.md` 32.4, TCB-CACHE-006 to
  TCB-CACHE-010; `docs/ARCHITECTURE.md` 71.1). `docs/STATUS.md` "Proof caching
  status": the architecture, dependency graph, cache, invalidation and
  cross-build reuse rows move to `PROTOTYPE`.

### Fixes

- The trust report is written whole before the C++ compiler runs. It was
  buffered, and a report longer than the buffer reached its stream in two
  parts, so a log taking both streams could get a compiler warning in the
  middle of a report line, which then did not read as what it states, and a
  test reading the report failed now and then. Every child process now starts
  after this process's standard output and error are flushed, and only those:
  flushing every stream also waits for standard input, which the language
  server's reader holds while it waits for a message, so a compile it ran never
  finished (`integration_report_streams`, `integration_installed_package`).
- Soundness: a namespace-scope or static `const` that is not `constexpr` was
  read in a verified body as the value Clang folds from its initializer, even
  one that is no constant expression: `const int k = 2147483647 + 1;` proved
  `k == -2147483647 - 1`, although the addition overflows and the program's
  behavior is undefined. Such a constant is now read only where C++ checks its
  initializer, declared `constexpr` or initialized by a literal, a negated
  literal or an enumerator, and is refused by name otherwise (`SPEC.md`
  ARITH-008; `negative_global_constants`).
- Soundness: a name a structured binding declares, written inside an unsafe
  block, did not reach the object it binds, so a claim that the object kept
  its value was proven though the block had changed it. The name now counts as
  the member or element it designates, which reaches every place of the object
  its decomposition makes or designates (`SPEC.md` UNSAFE-003, UNSAFE-005;
  `TRUST.md` TCB-UNSAFE-002;
  `negative_unsafe_exits_adversarial`).
- Soundness: an exception an unsafe block may raise was invisible to the
  may-throw analysis, which read only lowered code, so a verified destructor
  could run during unwinding with its precondition false. A `throw` in an
  unsafe block while a local whose destructor the body runs is alive is now
  refused, a call or `new` there is refused unless shown not to end by an
  exception, as is a `dynamic_cast` to a reference, a `typeid`, an override a
  virtual call may run, a default argument (wherever a call stands), a default
  member initializer and a destruction that may throw. A block is read
  closed: what it holds that this implementation does not read as unable to
  throw, a `delete` of a class object, a range-based `for`, a structured
  binding, a lambda, a `try` block, or the initialization of an object of a
  class that declares a constructor, a constructor template or a destructor,
  its own, a member's or a base's, or of a closure, is refused by name, so the
  code an increment, a tuple's `get`, a capture's copy or a member's
  constructor runs out of sight is never taken not to throw. A specialization
  of a class template is read as Clang instantiated it, its members, bases and
  destructor included, a value of a class with a conversion function is a site
  where a braced list may convert it, and so is a use of a `thread_local`
  initialized there, a static member reached through an object, a variable
  template's specialization and one defined later or in another unit
  included. A function whose
  unsafe block may throw, other than one
  declared not to throw or a destructor, may end by an exception in the unit's
  fixpoint, so a caller holding such a local or a constructor cannot call it
  (`SPEC.md` CLASS-004, CLASS-005, EXCEPT-001; `TRUST.md` TCB-OBJ-012,
  TCB-EXCEPT-003; `negative_unsafe_exits_adversarial`,
  `e2e_unsafe_exits_adversarial`).
- A local of a class whose destructor is verified, declared by a labelled
  declaration (`ready: Lock lock{0u};`), was refused as one whose lifetime does
  not end with a block. A label opens no scope ([stmt.label]), so the local is
  the block's, destroyed where the block's other locals are, and owes the
  destructor's precondition there (`SPEC.md` CLASS-005, STMT-008;
  `e2e_destructors`, `negative_destructors`).
- `T{a, b}` of a class with a destructor is read as its braced list beneath the
  temporary Clang marks for it, so a local of a class whose destructor is
  verified may be written `Lock lock = Lock{0u};` from C++17, where the list
  initializes the local itself (`SPEC.md` CLASS-005; `e2e_destructors`). Before
  C++17 that form copies a temporary that is then destroyed and stays refused.
  A `T{a, b}` of a record or an array used as a value elsewhere is refused as
  its braced list, rather than as a conversion from `T` to `T`.
- A static member function called through an object, `o.f(x)`, or a static
  operator written on one dropped the object, which C++ evaluates and
  discards, so whatever evaluating it did was lost: `made(calls).twice(x)`,
  with `made` a verified function writing `calls`, was proven to leave `calls`
  unchanged. The object is now dropped only where evaluating it does nothing
  -- a variable that is not thread-local, a parameter, a member of one named
  with `.`, the implicit object or a temporary of an empty class -- and any
  other is refused by name (`SPEC.md` CLASS-012, CLASS-015; `docs/TRUST.md`
  TCB-OBJ-014; `negative_member_forms`). This is also part of
  `cppl-verification-12`.
- A refinement a record or array type states of the whole, such as
  `type Ordered = Pair where (self.a <= self.b)`, is now owed of every version
  of an object tracked member by member (`REFINEOBL-002`, `REFINEOBL-007`,
  `REFINE-055`, Annex I.6): a local, a by-value parameter, the variable a
  structured binding declares and a member function's implicit object, at its
  initialization and at each update of any member -- an assignment, a compound
  update, an increment, a call that writes it, a whole assignment, an unsafe
  block -- before anything later in the same expression writes it again. A
  member function's contract states each such member of its object, supposed
  at entry and owed at return, and an override whose object has one is
  refused. A local, or a member a constructor leaves, default-initialized with
  such a type is refused by name. Before, the object owed it only where it
  crossed into another refined place, so `Ordered o{x + 5u, x};`, an update
  breaking it and a member function leaving its object's member outside it
  were accepted, although no fact rested on the refinement in between
  (`e2e_refined_objects`, `negative_refined_objects`; `docs/TRUST.md`
  TCB-AGGREGATE-006). The verification semantics moves to
  `cppl-verification-11`.
- An unsafe block that calls an operator on a parameter the body does not
  track is now refused as one that may change it (`UNSAFE-005`,
  `TRUST.md` TCB-UNSAFE-002). Before, the block was checked only for writes,
  named member calls and reference arguments. It missed an operator called on
  the parameter, such as `s = t` on a `std::span` (a call of its
  `operator=`). It also read an operator call's arguments one parameter off, so
  a parameter handed to an operator's reference parameter was missed. In both
  cases the body read the view's old value after the block, and a false claim
  about its size was PROVEN. A library's `const` subscript, `s[i]`, still leaves
  its object as it was (`negative_unsafe_boundary`).
- A C-style, static or functional cast to a reference to another type is now
  refused as the reinterpret_cast it is, and one that removes `const` as a
  const_cast (`DEFINEDBEHAVIOR-012`, `EDGECASE-022`, `EDGECASE-023`). Before,
  `(unsigned long long&)v[0]` of an `unsigned` element was lowered as a value
  conversion, and a contract over the bytes past the element was PROVEN and
  false. libclang gives a reference cast the type it refers to, so the written
  type is now read from the cast's tokens and names. Where that type cannot
  be read, the cast is refused if its operand has another type.
- A specification's `A || B` now owes `A`'s operations defined whatever `B`
  states, and an implication its premise's whatever it concludes
  (`EXPR-016`, `SPECEXPR-002`). Before, a true second disjunct or a false
  premise could hide an undefined first operand. The proposition proven was
  true either way; the definedness obligation was missing.
- An existential in a specification now owes its body defined at some value
  of its binders (`EXISTS-001`, `SPECEXPR-002`). Before, an existential whose
  body was undefined at every value, such as one dividing by a zero divisor,
  stated nothing it could be shown of. As the premise of an implication it
  made the implication hold vacuously, so a contract or law standing on it
  verified a false conclusion (`negative_existential`).
- Chained shifts and bitwise operators no longer exhaust memory. The core
  restates an operand of `&`, `|` and `^` once per bit, and a shift's count
  once per selection, so `x & y & z & w` over `unsigned long long` built a term
  the kernel's arithmetic check could not hold. The compiler aborted under a
  memory limit and exhausted the machine without one. The shift and bitwise
  operations of one value are now bounded to 2^16 nodes, and one past the bound
  is refused as unsupported semantics before its term is built
  (`negative_bit_term_bound`). Nothing unsound was accepted. Some laws that
  verified slowly before, such as `Eq(x ^ y ^ z, x ^ y ^ z)` at 64 bits, are
  now refused.
- `cppl-recheck` now reports a proof that rests on premises as `RELATIVE`, with
  their names, and counts it apart from proofs that are assumption-free. Before,
  it reported such a proof as `PROVEN`. Its summary reads `<A> proven
  assumption-free, <R> proven relative to trusted premises, ...`. Evidence that
  lists a premise with no name is refused as malformed (`docs/TRUST.md`
  TCB-RECHECK-003).
- The trust report now lists each contract whose body has no path that returns
  normally under `Contracts holding vacuously`, with "ensures holds vacuously:
  no path of its body returns normally". The JSON report marks such a contract
  `"vacuous": true` and counts it as `vacuous_contracts`. Before, such a
  contract was counted as proven like any other, although it states nothing of
  what its function returns (`SPEC.md` CLASS-002).
- A refinement predicate may now be formal: `Eq`, an implication, a
  biconditional or a quantifier (`GRAMMAR.md` 14, `SPEC.md` REFINE-001).
  Before, such a predicate was projected as a `bool` function returning a
  lambda, and Clang refused the program with an error about the lambda. A
  value enters such a refinement only where its predicate is proven, and an
  existential one is established only by a witness. A memory capability in a
  refinement is now refused by name, since it states storage permission and
  not a property of a value (`e2e_formal_refinements`,
  `negative_formal_refinements`).
- A quantifier in a `void` function's postcondition now ranges over its
  binder's type (`FORALL-001`, `EXISTS-001`). The postcondition is stated over
  the parameters and then `result`. A void function's clause names no
  `result`, so its first binder stood where `result` is read. The binder was
  then instantiated at the one value a void result has, and
  `ensures (forall (bool k) { k == false })` verified
  (`negative_quantified_propositions`).
- A construction whose arguments name the object under construction is now
  refused (`CONTRACT-011`, `DEFINEDBEHAVIOR-010`). Before, `P p(p.a);` lowered
  its arguments with the new object's members in scope as unknown values, not
  as indeterminate ones, so a read of a member before the constructor ran was
  accepted, and a contract resting on it was PROVEN while the program read
  uninitialized storage. A member call on the object, `p.get()`, was accepted
  the same way, in every spelling of the construction
  (`constructor_self_reference` in `negative_constructors`).
- A goal nesting more quantifiers and implications than the stack held frames
  for crashed the compiler with a segmentation fault while its evidence was
  shaped, before the kernel saw it: a refined record holding an array of 32
  refined records, written eight times, did so. The quantifiers and
  implications a goal opens with are now introduced in a loop, and the kernel's
  depth limit refuses such a goal, leaving the claim unresolved
  (`unit_contracts_test`).
- `cppl-format` now reaches a fixed point in one run. A constructor whose
  mem-initializers follow its last contract clause was broken where the old
  clause width was measured, so a second run changed the file again; five
  fixtures were not idempotent. A whole document is now formatted again from
  its own output until a pass changes nothing, at most four passes, and the
  idempotency test covers the constructor, destructor and refined-object
  fixtures (`formatter_test`).
- A call inside an expression that writes what it is handed now writes it
  where the call returns, held to the sequencing rule of `EXPR-002`. Before,
  a call in a comma's operand wrote nothing the rule saw, so
  `return i + (next_index(i), 0u);`, `(next_index(i), 0u) + i` and
  `(0u, next_index(i)) + i` were PROVEN to return 1 though C++ leaves open
  whether the read of `i` comes before the call, and the first returns 0 as
  Clang compiles it. They are refused, as is such a call beside another that
  may reach what it writes and one that may write through a pointer, a view or
  unsafe code (`effect_comma_call` in `negative_nested_effects`;
  `docs/TRUST.md` TCB-EFFECT-006). This is also part of
  `cppl-verification-12`.

### Formal model

- Coq: existential introduction and elimination sound; the shift and bitwise
  lowering identities, including the shift-count selection for a variable
  count (`formal/rocq/Bits.v`, `Audit.v`): 32 theorems, none resting on an
  axiom. The existential rules have rows in the kernel/model edge table.
- Coq: the mathematical integers `@Z` (`cppl-core-0.11.0`) as the integer type
  of width 0. Typing, checking, normalization and the arithmetic translation
  are exact there, and `kernel_sound` covers `@Z` with no new premise.
  `z_exact` and `z_typing` are added (34 theorems, none resting on an axiom).
  `tools/formal/check.sh` reads the `z` rows of the three edge tables, and does
  not state the two rows that pin the kernel's 2^127 - 1 limit
  (`docs/KERNEL.md` 17; STATUS "Mechanized soundness model").
- Coq: `@N` and the conversions between the machine integers and `@Z`, as the
  obligations generator states them (`formal/rocq/Domains.v`). The theorems
  cover the following:
  - `@N`'s membership and the quantifiers over it mean the naturals.
  - `+`, `*`, `/` and `%` of naturals are natural.
  - The obligations of `a - b` and `@N(x)` hold exactly where the result is
    natural.
  - `@Z(x)` is exact and converts back.
  - A conversion out of `@Z` keeps the value exactly within the range.
  - The checker refuses induction at `@Z`.

  This adds 8 audited theorems (42 in all, none resting on an axiom), 4
  translation rows and 7 verdict rows in the kernel/model edge tables
  (`docs/KERNEL.md` 17; `docs/TRUST.md` 41).
- Coq: proof `let` (RFC 0024) as a derived rule (`formal/rocq/Derived.v`). The
  composition it elaborates to, an implication introduction over the rest of
  the body eliminated at the evidence for its proposition, is accepted exactly
  when the evidence proves the proposition without naming `h` and the rest
  proves the goal with it supposed, at the top and underneath the goal's
  quantifiers, and is sound. This adds 7 audited theorems (49 in all, none
  resting on an axiom) and 6 verdict rows. `kernel_derived_rules_test` checks
  the same equation of the C++ kernel over generated derivations, and five
  mutations break the elaboration's scope, evidence, body end and restated
  goal (`scripts/test-mutations.sh`).
- Coq: `assume`, `rewrite`, `apply`, proof instantiation, a split of
  `cases`, `contradiction` and `induction` with written arms as derived rules
  (`formal/rocq/Derived.v`). `assume` adds exactly the premise the goal
  supposes and `rewrite` checks the rest at the equality's right side; `apply`
  and instantiation are accepted exactly when the evidence and each premise's
  evidence, or each argument's type, are; a split is accepted exactly when
  each case proves the goal with its discriminator's truth or falsity
  supposed; a contradiction's verdict does not depend on the goal and
  establishes that its context cannot occur; induction is accepted exactly
  when its arms prove the base and the step. The split, the contradiction and
  the induction are sound read on their own. This adds 11 audited theorems
  (60 in all, none resting on an axiom) and 10 verdict rows;
  `kernel_derived_rules_test` checks splits, contradictions and instantiations
  of the C++ kernel over generated derivations, and five mutations break a
  split's case premise and motive, a contradiction's named evidence, an
  application's discharges and an instantiation's substitution.
- Coq: definitional conversion of an equality, and the compositions
  automation builds, as derived rules (`formal/rocq/Derived.v`). Evidence for
  one equality offered for another whose sides share their normal forms is
  accepted exactly when the evidence is, and is sound; symmetry, a total
  contract's theorem linked to its body, definitional evidence and case
  analysis on a boolean are each accepted exactly when their parts are. The
  descent a termination measure owes is shown to mean the lexicographic order
  of its unsigned values, which admits no infinite descent. This adds 10
  audited theorems (70 in all, none resting on an axiom) and 9 verdict rows;
  `kernel_derived_rules_test` checks conversion and symmetry of the C++ kernel
  over generated derivations, and a mutation leaves the conversion's goal side
  unshifted.
- Coq: automation's rewrite through the motive it builds, its split on a
  selection inside a premise, a proof's closure over its trusted laws, their
  discharge where a relative proof is used, and an omitted case's closure, as
  derived rules (`formal/rocq/Derived.v`); the goal is shown to be the instance
  of the motive a rewrite builds, and an omitted case to be accepted whatever
  its goal. A proven descent is shown to be a step of the measure order, and a
  recursion group's establishment to be well-founded induction in it over any
  descending relation of calls; which calls a body makes needs an execution
  semantics of VIR the model does not have, so that correspondence rests on
  reading. This adds 13 audited theorems (83 in all, none resting on an axiom)
  and 16 verdict rows; `kernel_derived_rules_test` checks boolean case
  analysis, premise splits, trusted closures and their discharge, and omitted
  cases of the C++ kernel over generated derivations,
  `unit_automation_compositions_test` puts goals to the producers and rewrites
  generated facts through the motives they build, and twelve mutations break
  the conversion's kept side, symmetry, the definitional side, the rewrite
  motive, contract linkage, both case analyses' motives, the trusted closure's
  order, the discharge's hypotheses, an omitted case's binders and both
  lexicographic comparisons.
- Coq: IEEE 754 binary arithmetic, the model floating point is to rest on (RFC
  0030, draft; `SPEC.md` 30, FLOAT-001, FLOAT-002, COVERAGE-012), built from
  `Z` alone (`formal/rocq/FloatRound.v`, `FloatOps.v`, `FloatExamples.v`).
  - Rounding to nearest, ties to even, of an exact quotient is proven to give a
    representable value; no other value is strictly closer; a tie goes to the
    even one; that value is unique; and it overflows exactly at half a spacing
    past the largest value.
  - Addition, subtraction, multiplication, division, and conversion from an
    integer and between formats each round their exact result once. The IEEE
    special cases for NaN, infinities and signed zeros apply. Each operation
    has a relation and an evaluator, proven to agree.
  - Comparisons leave NaN unordered and make the two zeros equal. Truncation
    to an integer is stated with its definedness.
  - Monotonicity, exactness, commutativity and the special-case table are
    proven. binary64 and binary32 are evaluated by computation: 0.1 + 0.2 is
    not 0.3.

  This adds 31 audited theorems (114 in all, none resting on an axiom).
  Nothing in the kernel or the bridge changes, and floating-point values stay
  refused.
- Coq: the kernel's literal of a float (RFC 0030), fixed as the IEEE 754
  interchange encoding with a single canonical NaN (`formal/rocq/FloatEncode.v`).
  Every encoding is proven to denote a value of its format, and canonical
  encodings and values to correspond one to one, so two literals are one value
  exactly when their encodings are equal. Examples check the encodings against
  IEEE 754's bit patterns: 0.1 is `0x3FB999999999999A`, and NaN is
  `0x7FF8000000000000`. This adds 4 audited theorems (118 in all, none resting
  on an axiom).
- Coq: the kernel's evaluation of floating-point primitives (RFC 0030,
  `formal/rocq/FloatCell.v`, `formal/rocq/FloatKernel.v`).
  - Each operation keeps only a bounded summary of its exact result: a
    significand, an exponent and a sticky bit. Rounding works from guard and
    sticky bits, with integers below 2^128.
  - Rounding is proven constant between consecutive midpoints, and rounding
    from the summary is proven equal to the model's.
  - Every primitive on encodings is proven to give the encoding of the
    model's value: addition, subtraction, multiplication, division,
    conversion from an integer and between formats, negation, comparison,
    classification and truncation.
  - Examples check the evaluation against IEEE 754 hardware's results:
    ties to even, gradual underflow, overflow and signed zeros.
  - RFC 0030 states the algorithm for transcription into the C++ kernel.

  This adds 22 audited theorems (140 in all, none resting on an axiom).
- Coq: the float sort in the model's core (RFC 0030, Implementation 3), at
  `cppl-core-0.12.0`.
  - The type `float(F)` of binary32 and binary64, the literal `flit(F, b)`,
    well typed exactly when `b` is canonical, and `fprim(op, T, ts)` with
    sixteen float primitives.
  - Normalization folds a float primitive whose operands are literals with
    the kernel's evaluation, and orders the operands of `fadd` and `fmul`.
    Nothing else is rewritten, and a float term is never read as a
    polynomial.
  - The rule `float_fact(k, ts)` concludes row `k` of a table of 23 closed
    propositions (`formal/rocq/FloatFacts.v`), each proven in every
    interpretation from the theorem of `FloatOps.v` it transcribes.
  - `check_sound` and `nf_sound` are proven of the extended core, and
    `tests/architecture/formal_model.sh` compares the kernel's `FloatOp`
    members with the model's.

  This adds 2 audited theorems (142 in all, none resting on an axiom). The
  C++ kernel does not implement the new core yet.
- `KERNEL.md` states the float sort of `cppl-core-0.12.0` and
  `cppl-kernel-0.12.0` (RFC 0030): the type `float(F)` and its values, the
  literal encoding and the sixteen float primitives, their typing, identity
  as equality, the folds and operand order of normalization, rule 18
  (`float_fact`) with its 23 rows, floats outside the arithmetic translation,
  and no real numbers or floating-point environment.
- `tools/formal/check.sh` states every row of the kernel's float edge table
  (`tests/kernel/float_edges.tsv`, RFC 0030) as an `Example` proven by
  computation: the IEEE 754 model's operation and the kernel's evaluation give
  the row's result, and the row's term is typed and normalized as the kernel
  test requires. Its normalization-edge table may now hold rows of the float
  primitives. `KERNEL.md` 17 describes the table.
- `FOUNDATIONS.md` 110 states the IEEE 754 model of RFC 0030: the formats
  binary32 and binary64 and their values, rounding to nearest with ties to
  even, each primitive's value and special cases, identity as equality,
  canonical literals, no identity of the reals, definedness owed where C++
  leaves an operation undefined, and the default environment as a target
  assumption. `TRUST.md` states that the kernel evaluates floats by its proven
  integer algorithm only (TCB-CORE-008), the target items TCB-ARITH-007 to
  TCB-ARITH-010, which hold by refusal until the bridge step, what the Coq
  model proves of floats and what stays trusted (41), and the floating-point
  items of B.6.
- Coq: rows 23 to 50 of `float_fact` (RFC 0030), at `cppl-core-0.13.0`.
  `FloatOrder.v` proves classification, `finite_between`, negation
  (`fneg_antitone`), the transitivity of `fle` and `flt` together, the
  monotonicity of the four operations in each finite operand
  (`fadd_monotone_r` to `fdiv_monotone_r_neg`), `fsub_fadd` and
  `of_int_finite`. `FloatFacts.v` transcribes them as rows and proves that no
  `k` of 51 or more has a row (`float_row_beyond`), and
  `tests/architecture/formal_model.sh` compares the kernel's row count with
  the model's. This adds 29 audited theorems (171 in all, none resting on an
  axiom).

## 1.0.0 — V1

The first stable release. Gates G1 to G17 of `docs/ROADMAP.md`, "V1 release
gates", pass on the release commit, and G18 completes when `release.yml` builds,
tests and attests the archive of the signed tag `v1.0.0` (`docs/STATUS.md`,
"V1 closure").

Stable means frozen: the language, the grammar and the kernel calculus change
only by an RFC and a new version. It does not mean production-ready, which the
README's status note withholds until the maintainer has reviewed the kernel.

### Release metadata

| Field | Value |
| --- | --- |
| C++L version | 1.0.0 |
| Kernel version | `cppl-kernel-0.9.0` |
| Formal-core version | `cppl-core-0.9.0` |
| Verification semantics | `cppl-verification-9` |
| Verification-interface format | version 3 |
| Supported C++ modes | `c++17`, `c++20`, `c++23` |
| Supported platform | Linux x86_64 (Ubuntu 24.04), LLVM/Clang 22.1.8 from apt.llvm.org, the libstdc++ of GCC 13.3 |
| Trusted components | the kernel; the C++-to-proof translation (Clang's semantics, the bridge, elaboration, obligation construction, the erasure checker); the Clang, linker and standard library that build and run the program; the provenance of imported verification interfaces (`docs/TRUST.md`) |
| ABI guarantee | none beyond Clang's own |

### Frozen

`docs/SPEC.md`, `docs/GRAMMAR.md` and `docs/KERNEL.md` are frozen at 1.0.0. Their
digests are recorded in `docs/STATUS.md`, "V1 closure: stability", and
`ci_frozendocuments` fails on any change to them that does not change the
recorded digest; such a change needs an RFC and a new version.

### What 1.0.0 provides

- **C++ first.** C++17, C++20 and C++23 keep their meaning. A C++L word used as
  a C++ name keeps its C++ meaning, and the compiler warns about it
  (`GRAMMAR.md`, WORD-001 to WORD-013). Code outside `verified` functions is
  compiled by Clang unchanged.
- **Kernel-checked proofs.** Every `PROVEN` claim comes from the kernel
  accepting exactly that goal. The kernel checks fifteen rules and adds no
  axiom. A Coq model of the checking judgment is proven sound and consistent,
  with no axiom and no admitted proof; the C++ kernel is tested against it, not
  proven to implement it (`KERNEL.md`, `tools/formal`).
- **Contracts.** `expects`, `ensures`, `decreases` and loop `invariant`s on
  verified functions, member functions and function templates. Contracts hold within a
  translation unit, and across units through checked verification interfaces.
- **Laws, induction, equality and termination.** `law` declarations with
  kernel-checked proofs, propositional `Eq<T>` with `rewrite`, and induction
  over unsigned machine integers. Recursion and loops need measures, and a
  total contract needs a termination proof.
- **Refinement types.** `type R = T where (...)`. A value enters a refinement
  either by a static proof or by an explicit `validate<R>(e)`, and a claim that
  rests on a validation names its site.
- **The verified C++ subset (RFC 0022).** Every construct of Annex X is
  classified: 96 are verified, each with a refused twin, and
  55 are refused, each with its diagnostic. The verified subset
  includes:
  - machine arithmetic, with its overflow, conversion and division rules;
  - references, modeled aliasing and the `std::vector`, `std::array` and
    `std::span` models;
  - whole struct values, copies and assignments, member arrays, and objects
    a reference parameter designates, followed member by member;
  - `&&`, `||` and `?:` as values, conditions and returns, each operand
    checked only where C++ evaluates it;
  - `if` statements, including init-statements and condition variables,
    `switch` statements with condition variables and fallthrough, and
    range-based `for` over arrays and the modeled containers;
  - default arguments, constant globals and enumerations.
- **Unsafe and trusted boundaries.** An `unsafe` block, a trusted law or a
  library model never counts as assumption-free. A call to a function whose
  unsafe code may write what it is handed is modeled as writing it.
- **Proof erasure.** Proof-only text is blanked and checked, and what remains
  is ordinary C++ that Clang compiles: in each standard mode the tests name, its
  assembly is that of a hand-erased twin at `-O0` and `-O2`.
- **Trust reporting.** Text and JSON reports, and the editor, show every
  claim's trust closure: trusted laws, library models, unsafe code, imported
  contracts with their provenance, and runtime validation sites.
- **Tooling.** `cppl`, the compiler, which takes `clang++`'s command line plus
  `--cppl-*` options; `cppl-format`, the canonical formatter; `cppl-lsp`, the
  language server; and editor support for VS Code, JetBrains IDEs, Visual
  Studio and Neovim (`editors/`).

### Known unsupported semantics

Each of these is refused wherever it would be used, so none can count as
verified by accident:

- existential quantification and its proof surface (`SPEC.md` 9);
- proof `let`;
- the proof-only `@` domains, conversions into them, and induction over them
  or over pointer structures;
- kernel type families;
- shifts and bitwise operators;
- concurrency, and pointer verification beyond the modeled references and
  views;
- base classes, unions and user-provided copy operations in verified struct
  values, and library types other than the modeled containers, such as
  `std::optional` and `std::string_view`;
- an element of a container read in a contract or an invariant other than an
  array element at a constant index: a sequence's specified value is its length
  (`SPEC.md` STDMODEL-012);
- a `switch` init-statement, which libclang does not expose, and `if
  consteval`;
- the constructs RFC 0022 lists as refused;
- a serialized proof-term format, and evidence identity in the trust report.

The Clang bridge, elaboration, obligation construction, the erasure checker and
the standard-library models are trusted, and none of them is verified
(`docs/TRUST.md`).

### Compatibility

- A verification interface written by an earlier build is refused: the
  verification semantics changed (`cppl-verification-9`).
