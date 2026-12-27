# Grammar and declaration syntax

**Draft:** C++L 1.2.0 (unreleased). This text may change before release
([release policy](STATUS.md#v1-closure-stability-g17)).

This is the normative concrete grammar referenced by [SPEC.md](./SPEC.md).
[RFC 0015](rfcs/0015-canonical-language-surface.md) reconciles earlier spellings.
Ordinary C++ categories below retain the selected C++ grammar and Clang semantics.
EBNF uses quoted tokens, `[]` for optional parts, `{}` for repetition and `|`
for alternatives. Whitespace separates tokens; canonical layout is section 49.

## 1. Lexical rule

`law`, `proof`, `proves`, `pure`, `verified`, `ghost`, `unsafe`, `trusted`, `type`,
`where`, `expects`, `ensures`, `decreases`, `invariant`, `forall`, and `exists`
are contextual words. `refl`, `exact`, `apply`, `assume`, `rewrite`,
`contradiction`, `cases`, `decompose`, `induction`, and `let` are contextual
proof statements; `contradiction`, `cases` and `decompose` also begin a statement in a
verified function's body where the translation unit gives the word no other
meaning (sections 5.6 and 5.7), which a unit that imports a module cannot show
(SPEC.md WORD-019). `omit`
and `by` have meaning only in a case omission (section 5.7),
and `omit` begins one only where a case label followed by `by` comes after it.
`result`, `old`, and `self` have only the scopes defined below. C++ keywords take
precedence; `case` remains a runtime switch label. None of these additions
globally reserves an ordinary C++ identifier. A word immediately followed by
`::` is the first component of a C++ nested-name-specifier and begins no C++L
construct (SPEC.md WORD-014): `pure::inner g();` returns `pure::inner`, and
`ghost::T g;` declares a local. `owns`, `alive`, `aliases`, `disjoint` and
`borrows` are specification intrinsics only in a unit compiled in the memory
safety profile, and there only as unqualified calls of their arity in an
`expects` or `ensures` clause (section 32, SPEC.md MEM-025); everywhere else, and
outside the profile, they are ordinary C++ names.

## 2. Extended declarations

```ebnf
cppl-declaration ::= law-declaration | proof-declaration
                  | refinement-type-declaration | ghost-declaration
                  | cppl-function-declaration | unsafe-declaration
```

## 3. Law declaration

```ebnf
law-declaration ::= "law" identifier "(" [parameter-declaration-list] ")"
                    {expects-clause} proves-clause (";" | proof-body)
                  | "trusted" "law" identifier "(" [parameter-declaration-list] ")"
                    {expects-clause} proves-clause ";"
proves-clause ::= "proves" "(" specification-expression ")"
```

A Law has one theorem conclusion, no runtime result and any number of
`expects` clauses, whose conjunction in source order is its premise
(CONTRACT-024). In §3.1 a clause can contain ordered premises.
`ensures` is invalid on a Law. A semicolon requests automatic proof; failure
is a compilation error. A body supplies explicit proof steps. Neither introduces
an axiom. Only the explicit `trusted law` form introduces an assumption.

```cpp
law zero_identity(unsigned x)
    proves (x + 0u == x);

law given_zero(unsigned x)
    expects (x == 0u)
    proves (x == 0u)
{
    assume h : x == 0u;
    exact h;
}
```

## 3.1 Mathematical Law units

[RFC 0049](rfcs/0049-parametric-laws.md) extends §3 in ordinary
C++L files. Mathematical parameters are part of the ordinary `law`
declaration. No file selector, `schema law` or source `@instantiate`
exists. The productions below specify the pure mathematical fragment
and its first-order projection. They do not select a compiler mode.
A declaration using a mathematical type parameter or function binder
is checked generally even if it is never referenced. A malformed
declaration is refused once, at its own token, and the declarations after
it are still read; the unit stays refused. The nonterminal
`proof-body` comes from §4 and its statements from §5. A named premise
remains in scope in subsequent premises and the conclusion. See
[implementation status](STATUS.md).

### Tokens and grouping

Only ASCII letters start an identifier. Subsequent characters may also
be ASCII digits and underscores. A numeral is `0` or a nonzero decimal
digit followed by zero or more decimal digits. Signs are operators.
An at-sign and its immediately following word form one token. Only the
at-words below are available. Spaces, tabs, CR, LF and `//` through the
end of the line separate tokens. After ordinary preprocessing no directive, escaped newline, string
literal, block comment or user-defined operator participates.

Scan contiguous punctuation longest first among `<==>`, `==>`, `=>`,
`<=`, `>=`, `==`, `!=`, `&&`, `||` and the single-character tokens in the
productions. Two adjacent `>` characters close nested arguments separately.
Separate a closing `>` from a following `=` when they must be different
tokens. A missing delimiter, unrecognized token or trailing token is an
error. Whitespace never selects the meaning of an arrow.

Implication is `==>` and equivalence is `<==>`; the fragment has no other
spelling of either. `->` is no token of it: it scans as `-` and `>`, so
`a -> b` and `a <-> b` are errors at the `>`, where no operand may start.

The lexical variables `id` and `numeral` stand for one identifier and
one numeral respectively. Take the longest word before testing for a
keyword. The words `law`, `as`, `expects`, `proves`, `bool`, `true`,
`false`, `lambda`, `family`, `forall`, `exists` and `match` are keywords
in these productions and excluded from `id`. Other ordinary words have no
special lexical class. For example, an intrinsic call is recognized
by its unqualified name followed by an argument list. A value named
`value` on its own is a reference. Reject bindings that would give a
call two interpretations. C++ expressions outside this fragment keep their ordinary lexical rules.

### Declarations and types

```ebnf
unit ::= declaration { declaration }
declaration ::= "law" id params { "expects" "(" premises ")" } "proves" "(" expr ")" (";" | proof-body)
             | "@def" id params ":" type "=" expr ";"
             | "@structure" id "(" binders ")" "{" field { field } "}"
             | "@inductive" id "{" constructor { constructor } "}"
             | "@quotient" id "(" binder "," binder ")" "=" expr ";"
             | "@lift" id "(" binders ")" ":" type "=" expr ";"
params ::= "(" [ binders ] ")"
binders ::= binder { "," binder }
binder ::= type id
field ::= binder ";"
constructor ::= id [ "(" id ")" ] ";"
premises ::= premise { "," premise }
premise ::= id ":" expr | expr
type ::= type-keyword | id [ "(" arg { "," arg } ")" ]
type-keyword ::= "@N" | "@Z" | "bool" | "@Prop" | "@Level"
             | "@Type" [ "<" level ">" ]
             | "@Seq" "<" type ">" | "@Set" "<" type ">"
             | "@Map" "<" type "," type ">"
             | "@Fn" "<" type "," type { "," type } ">"
             | "@Family" "<" type ">" | "@Family" "(" binders ")" "{" type "}"
             | "@Instance" "<" id "<" type-arg { "," type-arg } ">" ">"
             | "@Sized" "<" type "," index ">" | "@Fin" "<" index ">"
             | "@Subtype" "(" binder ")" "{" expr "}"
             | "@Sigma" "(" binder ")" "{" type "}"
             | "@Pi" "(" binders ")" "{" type "}"
level ::= ( numeral | id ) [ "+" numeral ]
index ::= sum
type-arg ::= type-keyword | numeral | sum
arguments ::= "(" [ arg { "," arg } ] ")"
arg ::= type-keyword | numeral | expr
```

At the start of each premise the two tokens `id` and `:` introduce a
name. Otherwise the expression starts at the first token. A colon inside
a conditional, binder or nested argument cannot introduce a premise.
For example `expects ((p ? a : b) == c, h : f(x))` has one unnamed
premise and then a premise named h. A Law may write several `expects`
clauses; their premises form one list in source order, so
`expects (a : P) expects (Q)` and `expects (a : P, Q)` are the same Law.
One `proves` clause follows the last of them: a second `proves`, or an
`expects` after `proves`, is an error that names the clause.

A top-level index stops before a relational operator. Parentheses admit
a full expression inside an index. `@Fin<n + @N(1)>` closes after the
addition. In `@Fin<(p ? a : b)>` the inner parentheses delimit the choice.
The index must have type `@N`. A level numeral is a static argument.
An argument starting with `@N` or `@Z` followed by `(` starts an
expression, and so does a type `@Seq`, `@Set` or `@Map` followed by `{`.
In every other case a type keyword starts a type argument.
A bare numeral is never an expression. Parse all other arguments as
expressions, retaining a simple name or call as a single unresolved
syntax node. Thus `F(T)` does not have competing type and value parses.
A declared argument position determines its required category. Only a
simple name or a saturated unqualified call can serve as a named
type or family application. In a type position require a type binding
or a family with the indicated arguments. In a value position require a
value or callable. Failure never selects the other category. An unknown
name fails resolution without affecting the parse of later arguments.

### Schema expressions

```ebnf
expr ::= equivalence [ "?" expr ":" expr ]
equivalence ::= implication [ "<==>" implication ]
implication ::= disjunction [ "==>" implication ]
disjunction ::= conjunction { "||" conjunction }
conjunction ::= equality { "&&" equality }
equality ::= comparison { ( "==" | "!=" ) comparison }
comparison ::= sum { ( "<" | ">" | "<=" | ">=" ) sum }
sum ::= product { ( "+" | "-" ) product }
product ::= unary { "*" unary }
unary ::= ( "!" | "-" ) unary | postfix | atom
postfix ::= receiver { "[" expr { "," expr } "]" | "." id [ arguments ] }
receiver ::= id [ arguments ] | "(" expr ")" | collection-literal
collection-literal ::= ( "@Seq" | "@Set" ) "<" type ">" "{" [ expr { "," expr } ] "}"
             | "@Map" "<" type "," type ">" "{" "}"
             | "{" "}"
atom ::= "true" | "false"
             | ( "@N" | "@Z" ) "(" ( numeral | expr ) ")"
             | "lambda" "(" binders ")" "{" expr "}"
             | "family" "(" binders ")" "{" type "}"
             | ( "forall" | "exists" ) "(" binders ")" "{" expr "}"
             | "match" "(" expr ")" "{" arm { "," arm } "}"
arm ::= id [ "(" id ")" ] "=>" expr
```

The repetitions above fold left. Unary operators nest to the right.
Implication and choice associate to the right. Equivalence does not
associate: `a <==> b <==> c` is an error at the second `<==>` that asks
for parentheses, wherever the chain stands, as in a quantifier body, a
choice operand, an argument, an index or a match arm. Choice binds more
loosely than equivalence. There is no implicit chaining of mathematical relations.
For example `a < b < c` tries to compare the proposition `a < b` to `c`
and fails typing. `=>` occurs only after a match pattern. In particular
`P ==> Q ==> R` has the tree `P ==> (Q ==> R)`, and `P ==> Q ? x : y`
has the tree `(P ==> Q) ? x : y`.

The call production includes `size`, `at`, `contains`, `fst`, `snd`,
`value`, `toInt`, `decide`, `holds`, `branch`, `transport`, `heq`,
`up`, `down`, `natSub`, `natDiv`, `natMod`, `truncDiv`, `truncMod`,
`euclidDiv` and `euclidMod`. Their signatures and scopes are fixed by
SPEC.md SCHEMA-005 through SCHEMA-040. A witness position takes a name,
a level-pair position takes two numerals and the second argument of
`branch` introduces a name. These positions cannot consume general
expressions. A unary self constructor has exactly one field, written as
the parent type's name.

In a typed Law the call production also includes the collection
constructions `concat`, `update`, `reverse`, `transform`, `slice`,
`insert`, `erase`, `filter`, `keys`, `put`, `set_union`,
`set_intersection` and `set_difference` (SPEC.md SCHEMA-085,
SCHEMA-093). They are names, not keywords: a parameter, binder or
definition of the same name is itself.

A collection literal is a sequence or set type followed by its elements in
braces, a map type followed by `{}`, or `{}` alone, whose type its context
gives (SPEC.md COLLECTION-002). Elements without a type, as in `{a, b}`,
and an element of a map literal are errors at the first element. Every
other brace in an expression follows a list of binders or the operand of a
`match`.

Postfix operators bind tighter than every prefix and binary operator and
apply left to right. `e[i]` indexes `e`, `m[i][j]` indexes `m[i]`, and
`m[i, j]` is one index operation with two indices. `e.m` selects the
member `m` of `e` and `e.m(args)` calls it. Any receiver above takes them:
a name, a call, a parenthesized expression, a collection literal or
another postfix operation, as in `f(x).field`, `s[i].size()` and `x.f.g`.
`true`, `false`, numerals, types, binders and match expressions take none.
`id.field` of a structure instance is a dictionary projection.

`@N(e)` and `@Z(e)` convert the value of the expression `e`, as in
`@Z(n) == toInt(n)`; with a numeral they are the literals. They are
atoms and take no postfix operator. No other type keyword takes an
argument list in an expression.

### Concrete mathematical Laws

```ebnf
concrete-unit ::= concrete-law { concrete-law }
concrete-law ::= "law" id concrete-params { "expects" "(" formula ")" }
                "proves" "(" formula ")" ";"
concrete-params ::= "(" [ concrete-binder { "," concrete-binder } ] ")"
concrete-binder ::= carrier id
formula ::= expr
carrier ::= scalar | "@Seq" "<" sequence-element ">"
             | "@Set" "<" scalar ">" | "@Map" "<" scalar "," scalar ">"
sequence-element ::= scalar | "@Seq" "<" sequence-element ">"
scalar ::= "@N" | "@Z" | "bool"
```

`formula` uses the expression precedence above with the following closed
substitutions, recursively at every depth. Replace `product` and `atom`
with `concrete-product` and `concrete-atom` respectively.
In the concrete input alone `size`, `contains`,
`at` and `Eq` are keywords excluded from `id`. Use the formal equality
of §31 for collection comparisons under SCHEMA-029. A collection
inequality negates that proposition. This projection does not add a C++
operator to any collection. No schema declarations, proof bodies or C++
expressions are admitted by this first-order representation.

```ebnf
concrete-product ::= unary { ( "*" | "/" | "%" ) unary }
concrete-atom ::= "true" | "false" | id | "(" expr ")"
             | ( "@N" | "@Z" ) "(" ( numeral | expr ) ")"
             | "size" "(" expr ")" | "contains" "(" expr "," expr ")"
             | "at" "(" expr "," expr ")"
             | "Eq" "<" carrier ">" "(" expr "," expr ")"
             | ( "forall" | "exists" ) "(" concrete-binder
               { "," concrete-binder } ")" "{" expr "}"
```

Names in expressions resolve only to bound values. The numeral alternative
is distinct because a bare numeral is never an expression in this grammar.
The two-argument `at` is the checked concrete observation of CXXTYPE-006.
The math-unit source operation with three arguments has already consumed
its evidence name. In both mathematical forms `==>` always means
implication, including inside any number of parentheses. See §29 for the
separate C++ boundary.

## 4. Proof declaration

```ebnf
proof-declaration ::= "proof" identifier "(" [parameter-declaration-list] ")"
                      proves-clause proof-body
proof-body ::= "{" {proof-statement} "}"
```

A `proof` names reusable evidence. Its body must close its goal. It has no runtime
representation. Parameters are universally quantified.

## 5. Proof statements

```ebnf
proof-statement ::= "refl" ";"
                  | "exact" evidence-reference ";"
                  | "apply" evidence-reference ";"
                  | "rewrite" evidence-reference ";"
                  | "assume" identifier ":" specification-expression ";"
                  | "contradiction" evidence-reference ";"
                  | cases-statement | decompose-statement | induction-statement
                  | let-statement
evidence-reference ::= qualified-id ["(" [argument-expression-list] ")"]
```

In a proof body, an evidence reference names a premise bound by `assume` or
`let`, a proof declaration, an established Law (SPEC.md PROOFSRC-005) or a
trusted Law (TRUSTED-006). A premise bound in the body is the more local
binding. Ambiguous references are refused (TRUSTED-009).
In a verified function's body, the evidence of a
`contradiction` statement names a proof declaration only (§5.6).

### 5.1 `refl`

`refl;` closes a definitionally reflexive equality. It cannot prove `1 == 2`.

### 5.2 `exact`

`exact evidence;` closes the goal with existing evidence of the required type.
Instantiation is written `exact evidence(x);`, never `exact(evidence);`.

For §3.1 the arguments of `exact earlier(op, u, v);` supply the function
and value parameters of an earlier Law in declaration order. Infer its
type parameters by matching their occurrences in those parameter types.
Each occurrence of a type parameter must agree. With `exact earlier;`
the enclosing Law can supply the corresponding parameters in order.
Reject unresolved arguments. The instantiated hypotheses and result still
require checking under SCHEMA-002 and SCHEMA-067.

### 5.3 `apply`

`apply evidence;` applies established evidence and leaves its premises as goals.

### 5.4 `assume`

`assume h : P;` names an available unnamed premise matching `P`, including a
Law premise, case fact or induction hypothesis. It can also introduce the
antecedent when the goal is definitionally `P ==> Q`. In that case the new
goal is `Q` under the named premise (PROOF-008). Neither use introduces
trust. No arbitrary-proposition `assume (P);` form exists.

### 5.5 `rewrite`

`rewrite equality;` uses checked equality evidence, left to right, to transform
the goal. The transformed goal must still be proven; a nonmatching rewrite fails.

### 5.6 `contradiction`

`contradiction evidence;` closes the goal, whatever its shape, from evidence that
the context where it is written cannot occur. The named evidence must establish
an equality that cannot hold together with the premises standing there; it is
checked like any other evidence and introduces no trust of its own (SPEC
`CASE-011`, `CASE-013`). Evidence that rests on a trusted law carries that
dependency into the claim (`TRUSTED-006`). The same statement, written as the `omit` clause below, accounts for
an omitted case, which is a claim of its own and is reported as one (SPEC
`CASE-012`).

```ebnf
path-contradiction ::= "contradiction" evidence-reference ";"
```

Written as a statement of a verified function's body, the same form claims that
no execution reaches it (SPEC `VERIFIED-045`). The facts established on the path
to it and the named evidence, whose arguments are read where the statement
stands, must contradict each other; the path ends there. It is ordinary C++
wherever the translation unit gives `contradiction` any other meaning, such as a
type, and in a function that is not verified it is ill-formed (SPEC
`WORD-011`). It erases to an empty statement: its `;` stays (SPEC `ERASE-016`).

### 5.7 `cases` and product decomposition

```ebnf
cases-statement ::= "cases" specification-expression "{" {proof-arm | case-omission} "}"
case-omission ::= "omit" proof-arm-label "by" "contradiction" evidence-reference ";"
decompose-statement ::= "decompose" specification-expression "{" proof-arm "}"
```

Providers define states, discriminators and labels; the engine owns arms and
exhaustiveness. `decompose` uses `components(bindings)` for products. Bindings
are logical projections or aliases, never new runtime objects. The engine derives
a residual discriminator by negating named states. There is no wildcard and `_`
is not a proof catch-all. See SPEC section 20.

A case is covered by an arm or by an `omit` clause naming it, never by both and
never by the absence of both (SPEC `CASE-004`). `omit` states the claim at the
site where the label has meaning, and its evidence is checked under that case's
own discriminator premise, exactly as an arm's body would be. The engine never
searches the surrounding context to decide that a missing arm was intentional
(SPEC `CASE-005`). A case omission has no binders, because it has no body to
bind them in.

Written as a statement of a verified function's body, either statement splits
the rest of the path by the states of its subject's value where it is written
(SPEC `CASE-017`). Each arm continues the path with its case's facts; it holds
only nested `cases` or `decompose` statements and a `contradiction` claim that
ends its path, because there is no goal on a path for anything else to close
(SPEC `CASE-019`). A later write, aliased write, call effect or loop gives the
subject's storage a new version that no earlier case fact describes (SPEC
`CASE-020`). It is ordinary C++ wherever the translation unit gives the word any
other meaning, and ill-formed in a function that is not verified (SPEC
`WORD-012`). It erases to an empty statement (SPEC `ERASE-016`).

In the body of a mathematical Law, `cases h` splits a fact whose proposition is
a disjunction; its labels are `alternative<0>`, `alternative<1>`, ... for the
operands from left to right, and its arms bind no name. `cases v` splits a
value of an inductive type; its labels are the qualified constructors
(`Count::Zero`, `Count::Succ(p)`), and a constructor with a field binds one
name for it. `decompose h { components(names) => { ... } }` names the
variables of an existential, then its conjuncts. `rewrite h` takes an equation
in scope, and `contradiction e` closes any goal. Each is the last statement of
its block, except `rewrite`, whose following statements prove the rewritten
goal (SPEC `SCHEMA-079` to `SCHEMA-084`). A `bool` value splits into the
labels `true` and `false`. `rewrite` also takes an earlier Law at its arguments
(SPEC `SCHEMA-092`).

### 5.8 `induction`

```ebnf
induction-statement ::= "induction" identifier ";"
                     | "induction" identifier "{" proof-arm {proof-arm} "}"
```

The short form requests automation for every case. Explicit arms use the
settled domain labels, including `zero` and `successor(pred)` for unsigned
machine induction. The principle supplies its range premise and induction
hypothesis; `assume` names them. A domain needs a well-founded principle.

In the body of a mathematical Law, `induction v` takes a variable of a chain
inductive type or of `@N`. Its labels are the two constructors as `match`
writes them (`Zero`, `Succ(k)`), or `zero` and `successor(k)` for `@N`. The
successor arm binds one name, and its induction hypothesis is an unnamed fact
that `assume` names (SPEC `SCHEMA-089`, `SCHEMA-090`, RFC 0066).

### 5.9 Proof arms

```ebnf
proof-arm ::= proof-arm-label ["(" proof-binder-list ")"] "=>" proof-body
proof-arm-label ::= id-expression | "alternative" "<" integer-literal ">" | "true" | "false"
proof-binder-list ::= identifier {"," identifier}
```

This grammar is shared by every representation and by induction. The provider
controls binder arity and label meaning. `true` and `false` are the labels of a
`bool` subject (SPEC section 20.1). Arm bodies may nest. Because a label is
an `id-expression`, any part of its qualification may carry template arguments,
as `Machine<int>::Mode::on` does for an enumerator of a class template's member
enumeration.

### 5.10 `let`

```ebnf
let-statement ::= "let" identifier ":" let-annotation "="
                  (evidence-reference ";" | proof-body | specification-expression ";")
                | "let" identifier "=" evidence-reference ";"
let-annotation ::= specification-expression | mathematical-domain
```

`let h : P = e;` establishes `P` by evidence used as `exact` uses it, and
`let h : P = { ... }` by a body that closes `P` as a goal of its own, ending
with the statement that closes it. `let h = e;` writes no proposition: `h`
names the one `e` establishes at its arguments, computed from the evidence and
checked as a written one is (SPEC `PROOF-018`). `let h = { ... }` is refused:
a body proves a written proposition. Either way `h` then names its proposition
for the statements after it, to the end of the enclosing block, and the goal
is unchanged; the goal's leading quantifiers are introduced first, as `assume`
introduces them. `h` is not in scope in its own evidence or body, a premise
bound in the body is not in scope after it, and a name already bound in the
proof is not bound again.

`let s : D = init;`, `D` a mathematical type, binds a value: the statements
after it, to the end of the enclosing block, read `s` as `init`, which has the
type `D` itself and owes its definedness where it is read (SPEC `PROOF-019`).
In a proof of a C++ proposition `D` is a domain written with `@` (`@N`, `@Z`,
`@Seq<T>`, `@Set<K>`, `@Map<K, V>`); in the body of a mathematical Law it is
any type of section 3. A specification expression after `:` is a
proposition, and its binding is proven by evidence or a body, never by a value.

The first `=` outside brackets that is no part of `<==>` ends the annotation,
so it may hold comparisons, equivalences and lambda captures. `const` keeps its
C++ meaning and begins no proof statement. The proof binding elaborates to
implication introduction and elimination and adds no rule (SPEC `PROOF-012` to
`PROOF-019`, RFCs 0024 and 0061).

## 6. Function specification clauses

```ebnf
cppl-function-declaration ::= cpp-prefix-specifiers ["verified"] ["pure"]
                              cpp-function-declarator
                              {expects-clause} [invariant-clause] {ensures-clause} [decreases-clause]
                              cpp-function-body-or-semicolon
expects-clause ::= "expects" "(" specification-expression ")"
ensures-clause ::= "ensures" "(" specification-expression ")"
```

The clauses stand in the displayed order: every `expects`, then `invariant`,
then every `ensures`, then `decreases`. `expects` and `ensures` may be written
several times, each kind meaning the conjunction of its clauses in source
order; `invariant` and `decreases` occur at most once (CONTRACT-024). The function
`invariant-clause` uses the same syntax as on a loop and requires a verified
function (CONTRACT-016). A verified function returning a value requires
`ensures` or a refined return type whose predicate it owes, including when
it states `expects` or `invariant`. A verified function without a result can
state just `expects` or `invariant` (VERIFIED-001). Body safety obligations
apply in all cases.

## 7. Modifier ordering

Preserve ordinary C++ specifier order. Place C++L function modifiers after
ordinary prefix specifiers and before the return type, in `verified pure` order.
Examples: `static verified int`, `inline verified pure int`,
`constexpr verified pure int`, `consteval verified pure int`,
`virtual verified int`. C++ restrictions on combinations still apply.
`friend` is such a prefix specifier, but a friend declaration does not take
`verified`: the contract stands on the function's own declaration in its
namespace (SPEC D.5).
`ghost` prefixes a local declaration; `trusted` prefixes `law`; `unsafe`
prefixes a function declaration. These are not interchangeable function flags.
For functions with a return type, apply WORD-015 to the type and declarator.
`verified const int f()` is verified, while `verified const c{};`,
`verified static s;` and `verified operator*(verified, verified)` use a type
named `verified`. Constructors, destructors and conversion functions have no
return type. In `verified explicit Gauge(unsigned)` and `verified operator
unsigned() const`, `verified` is the modifier. See also §38.

## 8. `verified`

`verified` requests discharge of the function's contract and required body
obligations. It does not change runtime representation, linkage or ABI.

## 9. `pure`

`pure` requests checked referential transparency. Legal forms are pure free and
member functions and `verified pure` functions. It permits neither observable
mutation nor unmodeled effects. Purity alone does not prove termination.

## 10. Preconditions

`expects (P)` is a caller precondition on functions and a theorem premise on Laws.
Conditions are conjoined with `&&` in one clause, for example
`expects (amount >= 0 && amount <= balance)`, or written as several clauses,
`expects (amount >= 0) expects (amount <= balance)`, which mean their
conjunction in order and which a caller owes clause by clause (CONTRACT-024).

## 11. Postconditions

`ensures (Q)` applies only to runtime functions and describes normal return.
Several `ensures` clauses mean their conjunction in source order; each may use
`result` and `old(...)` (CONTRACT-024).

## 12. `result`

The return-value identifier exists only in non-void function postconditions.
A conversion function's `result` is a value of the type it converts to.
It has no special meaning in Laws, preconditions, refinements or runtime bodies.
An ordinary C++ declaration named `result` remains valid outside that context.
A void postcondition cannot refer to a return value.

## 13. `old`

```ebnf
old-expression ::= "old" "(" specification-expression ")"
```

`old(expression)` denotes the expression's function-entry value in a function
postcondition. It does not copy a runtime object. The entry expression must be
well-defined and specification-visible. `result` and nested `old` are not
entry values. Elsewhere `old` is an ordinary C++ name, not a snapshot form.

## 14. Refinement declaration

```ebnf
refinement-type-declaration ::= "type" identifier
                                ["(" formal-index-parameter-list ")"]
                                "=" type-id "where" "(" specification-expression ")" ";"
```

```cpp
type NonNegative = int where (self >= 0);
type Percentage = NonNegative where (self <= 100);
```

The predicate remains attached to the declaration. Refinement identity is
verification-level; the runtime representation is its base C++ type. `where`
follows the base type directly: after `,` or an operator no type-id ends in it
is ordinary C++, and `type a = 5, where (6);` declares two variables
(SPEC.md WORD-016).

## 15. `self`

`self` denotes the candidate value only in a refinement predicate. Member
contracts use ordinary member lookup and `this`; they introduce no second
meaning for `self`. Outside refinements it is an ordinary C++ identifier.

## 16. Indexed refinements

```ebnf
formal-index-parameter-list ::= parameter-declaration {"," parameter-declaration}
refinement-application ::= qualified-id "<" [argument-expression-list] ">"
```

```cpp
type Index(std::size_t n) = std::size_t where (self < n);
```

Index declarations are typed; applications use `Index<4>`. As in any C++
parameter declaration, an index's name is optional, and so is a default argument,
which supplies an omitted trailing index where the others are constant
expressions. `Low<>` supplies no explicit index and requires a default
for every index. In proof-only text completion also requires the neutrality
check of REFINE-066, REFINE-067 and ERASE-019.
Indices are in scope in the predicate. There is no alternate untyped index or
call-style application. Dependent names and template substitution use Clang's
ordinary C++ rules.

An index that names a binder or a parameter is a symbolic index, `Index<n>`. It
is written only where SPEC.md DEP-006 allows it. An index expression containing
`<` or `>` outside brackets is parenthesized, as in a C++ template argument.

### 16.1 Validation expressions

```ebnf
validation-expression ::= "validate" "<" identifier ">" "(" expression ")"
```

```cpp
if (validate<Positive>(raw)) {
    Positive p = raw;
}
```

The identifier is the name a refinement declaration without indices gives its
type; the expression has that refinement's base type, and the validation has
type `bool` (SPEC.md RUNTIMECHECK-018). It is runtime code: it stands only in
the body of a verified function, outside every unsafe block, and never in a
contract clause, loop clause, Law, proof or refinement predicate
(RUNTIMECHECK-019). Where the translation unit declares or uses `validate` for
anything else, the spelling is ordinary C++ (SPEC.md WORD-013).

## 17. Data types

Use ordinary C++ enums, classes, structs and standard-library types. C++L
introduces no second runtime data declaration or template system. The
proof-only unit in §3.1 is separate from ordinary C++ input.

## 18. Decomposition labels

| Representation  | Labels                                                      |
| --------------- | ----------------------------------------------------------- |
| Scoped enum     | Qualified enumerators and `unnamed(value)`                  |
| `std::variant`  | `alternative<I>(payload)` and `valueless`                   |
| `std::optional` | `some(payload)` and `none`                                  |
| `std::expected` | `value(payload)` and `error(payload)`                       |
| Pointer         | `null` and `non_null`, which binds nothing                  |
| Product         | `components(first, second)` with the representation's arity |

Aliases use canonical Clang type identity. Non-null does not prove a memory
capability. `unnamed` and `valueless` are real residual states, not wildcards.

## 19. Representation identity

Providers model public value semantics, never library layout. A newly added
state must invalidate stale exhaustiveness evidence.

## 20. Mathematical domains

```ebnf
mathematical-domain ::= "@N" | "@Z"
                     | "@Seq" "<" verification-type ">"
                     | "@Set" "<" verification-type ">"
                     | "@Map" "<" verification-type "," verification-type ">"
verification-type ::= type-id | mathematical-domain
```

These established names denote proof-only domains. They may occur in Law/proof
parameters, quantifier binders and ghost locals, never runtime storage or ABI.
C++ `int` remains a machine integer.

## 21. Ghost locals

```ebnf
ghost-declaration ::= "ghost" simple-declaration
```

Only locals in verification-enabled blocks are legal. No ghost member, runtime
parameter or global is implied. Initializers must be specification-safe;
runtime computation, lifetime and effects cannot depend on erased state.
Where the unit uses `ghost` as a C++ name, the declaration is ordinary C++, with
a warning only in a verified body (SPEC.md WORD-018).

## 22. Unsafe blocks

```ebnf
unsafe-statement ::= "unsafe" compound-statement
```

The body executes as ordinary C++. Its unproved safety is explicit and cannot
manufacture evidence. Where the unit uses `unsafe` as a C++ name, `unsafe {...}`
is ordinary C++, with a warning only in a verified body or where the braces hold
a statement (SPEC.md WORD-018).

## 23. Unsafe functions

```ebnf
unsafe-declaration ::= cpp-prefix-specifiers "unsafe" cpp-function-declaration
```

This marks an unverified operation boundary. It is not `trusted`, cannot be
combined with `verified` or `pure` to bypass checks, and has no expression form.

## 24. Trusted declarations

Only `trusted law` is a trusted declaration. It always ends with `;`, never a
proof body. The assumption and its dependent evidence retain trust provenance.
A proof statement names logical evidence (§5). A verified function can name
memory evidence in a contiguous prefix of its outer compound statement.

```ebnf
memory-use ::= ("readable" | "writable") "(" identifier ["," specification-expression] ")"
               "by" identifier "(" identifier {"," identifier} ")" ";"
```

Only the complete form introduces a request (SPEC.md TRUSTED-010).
Ordinary C++ calls retain their meaning.

## 25. Loop clauses

```ebnf
loop-clauses ::= [invariant-clause] [decreases-clause]
invariant-clause ::= "invariant" "(" specification-expression ")"
cppl-while-statement ::= "while" "(" condition ")" loop-clauses compound-statement
```

One invariant must hold on entry and be preserved by every continuing iteration.
`decreases` additionally requests termination evidence.

An invariant is any value proposition: a condition, formal equality, a
quantifier, or an implication, equivalence, conjunction, disjunction or negation
of them (§28 to §32, SPEC.md LOOP-009). A memory capability is refused there.

One clause whose parentheses hold a declarator, before braces that hold no
statement and are followed by `;` or `,`, is the C++ declaration it also spells
(SPEC.md WORD-016): `while (n-- > 0) decreases (k) {n};` declares `k`. A loop
meant there is written with a statement in its body or without the `;`.

## 26. Other loop forms

```ebnf
cppl-for-statement ::= cpp-for-header loop-clauses compound-statement
cppl-range-for-statement ::= cpp-range-for-header loop-clauses compound-statement
cppl-do-statement ::= "do" loop-clauses compound-statement "while" "(" expression ")" ";"
```

Clauses follow the loop header. For `do`, the header is `do`; the trailing
`while` remains ordinary C++ syntax. Clause scopes follow the underlying loop's
C++ bindings; they cannot refer to body locals before those locals exist.

## 27. Termination measures

```ebnf
decreases-clause ::= "decreases" "(" specification-expression-list ")"
specification-expression-list ::= specification-expression {"," specification-expression}
```

One or more measures form a lexicographic well-founded order. Presence of the
clause requests proof of strict descent on recursive calls/continuing iterations.
Proof-producing computation must terminate independently of whether a clause is
written. Runtime verification without a requested termination property establishes
partial correctness. A failed requested termination proof is an error.

## 28. Quantifiers

```ebnf
forall-expression ::= "forall" "(" parameter-declaration-list ")"
                      "{" specification-expression "}"
exists-expression ::= "exists" "(" parameter-declaration-list ")"
                      "{" specification-expression "}"
```

Quantifiers are specification-only. Binder types and names are Clang-resolved.
A later binder may name an earlier one in a symbolic index:
`forall (unsigned n, Index<n> i) { i < n }`.

## 29. Implication

Implication is written `P ==> Q`, the only spelling. It associates to
the right. A contiguous `<==>` denotes equivalence. Recognize the longer
token first. No whitespace or comment can divide either spelling.
`=>` occurs only as a match separator. There are no Unicode aliases.
Recognize connectives only at formal proposition boundaries. An
operator-function-id such as `operator==` followed by a closing template
angle is C++. Ordinary translation units retain C++ tokenization.

In every clause `->` is C++ member access, including inside either
operand, and `<=>` is the C++ three-way comparison; `a -> b` between two
Boolean values is refused by Clang's rules for member access, never read
as a connective. Strip enclosing grouping only after determining the
applicable syntax. The choice cannot depend on type resolution or proof
success.

| Expression | Structure |
| --- | --- |
| `a ==> b ==> c` | `a ==> (b ==> c)` |
| `a <==> b ==> c` | `a <==> (b ==> c)` |
| `a <==> b <==> c` | Error: `<==>` does not associate (§33) |
| `((x <= y) ==> flag)` | Implication with Boolean consequent |
| `p != nullptr ==> p->ready` | Implication with C++ member access |
| `(p->ready) ==> (q->ready)` | Two C++ member operands |
| `p->ready ==> q->ready` | Two C++ member operands |
| `(a == 0 ==> r == 0) && (a > 0 ==> r > 0)` | Conjunction of implications |

Consume clause delimiters first. Then split at the outermost connective
under §33; every operand without formal syntax is C++ and Clang alone
reads it. A failure never selects another grammar.

## 30. Equivalence

`P <==> Q` means `(P ==> Q) && (Q ==> P)`. Check both directions
and both definedness contexts independently.

## 31. Formal equality

```ebnf
formal-equality-expression ::= "Eq" "<" type-id ">"
                               "(" specification-expression "," specification-expression ")"
```

`Eq<T>(a, b)` is a formal proposition, not a fabricated runtime C++ template.
C++ `a == b` retains its Boolean semantics.

## 32. Specification expressions

Specification expressions extend side-effect-free modeled C++ expressions with
quantifiers, formal equality, implication, equivalence and contextual `old`.
Unsupported semantics are errors, never implicit assumptions.

The proposition of a clause, of a refinement, of a quantifier's body or of an
`assume` or `let` is not a comma expression (SPEC.md SPECEXPR-009): the `,` of
`expects (P, Q)` and of `expects ((P, Q))` is refused, since C++ gives the
expression the value of `Q` alone. A comma expression may be an operand, as in
`(a, b) == c`. The comma between the premises of a mathematical Law (§3.1),
between the components of `decreases`, between arguments and between binders
belongs to the grammar and is no operator.

In a verified precondition the form `valid_range(identifier)` names a
by-value span or string view (VERIFIED-049). It can be a top-level
conjunct like `readable(v)`. It takes one identifier, accepts no count
or null guard and cannot be introduced by a memory evidence statement.
Only the unqualified call form denotes a memory proposition. Calls such
as `app::valid_range(v)`, `::valid_range(v)` and `obj.valid_range(v)`
remain C++ expressions subject to the usual clause checks.

In the memory safety profile (RFC 0031) a contract clause may also state
resources (SPEC.md 32.8):

```ebnf
resource-contract   ::= resource-conjunct {"&&" resource-conjunct}
resource-conjunct   ::= resource-clause | observation | guarded-capability
                      | specification-expression
                      | "(" resource-contract ")"
resource-clause     ::= ("readable" | "writable") "(" expression ["," expression] ")"
                      | "owns" "(" expression ")"
                      | "borrows" "(" "result" "," expression ")"
observation         ::= "alive" "(" expression ")"
                      | "aliases" "(" expression "," expression ")"
                      | "disjoint" "(" expression "," expression ","
                                       expression "," expression ")"
guarded-capability  ::= null-test "||" capability | non-null-test "==>" capability
null-test           ::= identifier "==" "nullptr" | "nullptr" "==" identifier
non-null-test       ::= identifier "!=" "nullptr" | "nullptr" "!=" identifier
capability          ::= ("readable" | "writable") "(" identifier ")"
```

A resource clause, an observation or a guarded capability stands only as a
top-level conjunct; under any other connective, a quantifier, `old` or a C++
operator it is refused by name (SPEC.md MEM-028, MEM-031). A
`specification-expression` conjunct contains none of them. `borrows` stands
only in `ensures`, and a guarded capability only in `expects`.

## 33. Precedence

In a proposition written in C++ syntax, from tightest to loosest: the
ordinary C++ operators that bind more tightly than `&&`, then `&&`, `||`,
`==>`, `<==>`. `&&` and `||` associate to the left and `==>` to the
right. `<==>` does not associate: `a <==> b <==> c` is an error at the
second `<==>` that asks for parentheses. The C++ operators that bind more
loosely than `||`, the conditional operator and the assignments
(`=`, `+=`, `>>=` and the others), have no place in this order: when a
formal connective joins two operands, an operand that holds one of them
outside brackets is an error at that operator, which asks to parenthesize
its C++ expression, as in `p ==> (q ? a : b)`. Both are syntax errors of a
malformed C++L construct, in a clause as in a mathematical unit, and so is a
quantifier with an empty binder list (§28). Inside brackets, argument
lists, lambdas and quantifier bodies they stay C++. A proposition with no
formal syntax is an ordinary C++ expression with C++ precedence.
Mathematical expressions use the complete expression grammar in §3.1,
including its choice operator, which binds more loosely than `<==>`.

## 34. Evidence references

References resolve in the proof context to established evidence. Spelling or
successful C++ compilation alone never supplies evidence.

## 35. Declaration and definition

A function entity has one logical contract. Put public contracts on header
declarations; the matching definition inherits that contract. Repeated identical
contracts are permitted, conflicting ones are errors. The formatter never
copies contracts from declarations onto definitions.

## 36. Placement

Laws, proofs and refinements have namespace or class scope. Translation-unit
helpers belong in an unnamed namespace. Block-local Law declarations are not a
second declaration form. Ghost declarations have block scope; unsafe blocks
have statement scope. Function contracts follow ordinary declaration scopes.

## 37. Class Laws

The implicit object follows ordinary C++ member lookup and constness rules. It
is part of the quantified specification context, never a runtime theorem object.

## 38. Member contracts and constructors

Member contracts follow the complete declarator. `this` and unqualified members
retain C++ meaning. A constructor has no `result`; its postcondition describes
the initialized object. Entry snapshots cannot read uninitialized subobjects.
A constructor's clauses precede its `:`; the mem-initializers after it belong to
the body, so `explicit S(int a) : expects(a) {}` initializes a member
(SPEC.md WORD-017).

## 39. Templates

C++ owns template syntax, lookup and substitution. Contract/refinement/proof
metadata must remain visible at verification of each specialization.

## 40. Attributes

Ordinary attributes keep their C++ placement. C++L never moves an attribute to
another entity while canonicalizing modifiers.

## 41. Ordinary function specifiers

Storage, linkage, `inline`, `constexpr`, `consteval`, and `virtual` retain C++
meaning. Section 7 defines only the placement of the added C++L modifiers.

## 42. `noexcept`

`noexcept` remains in the ordinary declarator, before specification clauses.
Postconditions describe normal returns, not an invented exception model.

## 43. Trailing returns

A trailing return type precedes specification clauses; C++L does not split the
ordinary declarator. The type is named first: a clause word that begins it is
the type, as in `auto pick() -> ensures (&)[3]` (SPEC.md WORD-017).

## 44. Member qualifiers

`const`, reference qualifiers, `override`, and `final` keep their C++ positions,
before the specification clauses.

## 45. Integration rule

Ordinary declarator, then C++L clauses, then body or semicolon. Ordinary runtime
bodies continue to be parsed by Clang.

## 46. Law names

Law names occupy a formal namespace associated with C++ scope and produce no
runtime callable symbol. Ordinary C++ lookup never finds one; only a Law's or
a proof's proposition names a Law (SPEC.md `LAW-008`). Ambiguous references
are errors.

## 47. Proof names

Proof names identify evidence in that formal scope, with no runtime symbol.

## 48. Terminators

Bodyless declarations and primitive proof commands end with `;`. Proof/Law
bodies and decomposition/induction arms end with `}` and no extra semicolon.
The short induction statement ends with `;`.

## 49. Canonical formatting

Use the shared `cppl-format` engine through CLI, LSP or CI. Layout changes only
whitespace: whatever the configuration asks of clang-format, no include or
declaration is sorted, no qualifier moved, no brace, parenthesis, comma or `;`
added or dropped, no literal parted or rewritten, and no comment added or wrapped.
`==>`, `<==>` and an arm's `=>` stay contiguous wherever
they are written. A preprocessor directive that holds one of them, a
quantifier or a word that opens a C++L declaration or clause is left as
written, its spacing included. The layout does not depend on whether lines end
in LF or in CR LF, and every line of a document ends as most of its lines do, one
inside a raw string too, where C++ reads either as one new-line. Clauses require one
space before `(`, occur on continuation lines, and stand in grammar order. A contracted body's `{` is on the next line at declaration
indentation. A constructor's mem-initializers begin a line of their own below its
clauses, at the indentation of these, `: length(n), used(0u)`, and that `{` is on
the line after them; where they do not fit on one line with a `{}` behind them,
they stand on a line each. The clauses of a declaration are indented from the line
it begins on, which stands where that of an ordinary declaration would. The braces of a dependent type open no block: they are closed up
as its parentheses are, `@Sigma(@Z n){@N} x`, also where the type is the result
of a definition. The `=` after the arguments of a type is a token of its own
(§3.1) and spaced as one, `@def same(@Seq<@Z> s) : @Seq<@Z> = s;`, also where the
source joins it to their `>`. A space between two `>` that close arguments, and
one between `<` and `::`, stays: joined, C++98 reads them as another token. None
is added where the source joins them. Other braces follow `.clang-format`. The keyword of
`cases`, `decompose` or `induction`, its subject and the `{` of its arms stand on
one line, `cases f {`, one space apart, with the subject kept as written; after a
line comment the `{` begins the next line at the keyword's indentation. A
binding's header is one line too, `let h : P = ` or `let h = `, with the
annotation kept as written and the `{` of a body on that line, wherever the
source breaks the header; its right-hand side is laid out as an assignment's,
from the next line on where the header leaves it no room. An assumption is
written `assume h : P;`, a space on both sides of the colon and none before the
`;`, with the proposition kept as written, wherever it stands: at the top of a
proof's body, in an arm or in a binding's body. Proof
arms are expanded,
with `label(bindings) => {` and one blank line between arms. A case omission is
one line, `omit label by contradiction evidence;`, separated from its neighbours
the same way, with the statement after `by` kept as written. A statement of an arm or of a
binding's body begins a line one level deeper than its block, no blank line
before it, and is laid out as one at the top of a proof's body is. A string
literal is never parted, and one that holds
a line break, a raw one or one continued with a backslash, keeps the lines it
continues on as written: their whitespace is its value. A case split in a verified body
is a statement of that body, as a split, an induction and a binding are of a
proof's: its keyword starts a line at the indentation any statement has there,
one level deeper as the unbraced body of `if`, `else`, `while`, `for` or `do`
and under a `case` label, its arms follow the same rules, and the statement
after its closing `}` starts a line of its own. The clauses of a loop stand one
level deeper than the loop, wherever that stands. `where` stays on the
refinement declaration subject to normal ColumnLimit wrapping: it follows the
base type on its line where the declaration, a comment behind it included, fits
the column limit there, and otherwise begins the next line at the configuration's
continuation indentation, wherever the source broke the line. Predicates use the
same indentation and line-width configuration as C++ expressions: a further line
of a clause's predicate is aligned behind the clause's `(`, as that of an `if`'s
condition is, wherever the clause stands, and no line is broken behind that `(`
but after a line comment. A proposition that holds a quantifier is kept as
written, from its first word to its last; the names, the commas and the other
premises of its clause, and the line breaks between its premises, are laid out
as in one without a quantifier, `expects (h : forall (T x) { P }, k : a == b)`.
The body of a definition is kept as written too, from its first word to its `;`,
where a quantifier in it stands beside another proposition or within one; a body
that is one quantified proposition is laid out, `= forall(T x) { P };`.

No comment is dropped, and one between clauses or between arms keeps its place.
On the line of the declarator, of a clause's `)`, of the `;` of an arm, or of
the `{` or `}` of an arm, a split or a binding it stays on that line; on a line
of its own it stays on one, indented as the clauses or the arms are, before the
clause or the arm that follows it or after the last one. The lines a block
comment goes on over move with it. A comment
between two words of a header, of `ensures (`, `let h : P = `, `assume h : P;`,
`label(bindings) => {`, `omit label by` or `where (`, stays between them, and
binders with a comment among them are kept as written. What follows a line
comment begins the next line. A construct that holds a comment where no rule
here places one is left as written.

## 50. Rejected syntax

Law `ensures`, parenthesis-free clauses, a repeated `invariant`, `proves` or
`decreases`, clauses out of grammar order, function `proves`,
proof `case`, wildcard `_`, call-style proof commands, untyped refinement indices,
and `pure verified` are noncanonical/illegal forms. Migration tools may offer
an explicit semantics-preserving fix for them; the compiler accepts no legacy
dialect. `->` and `<->` are no connectives and have no fix: `->` is C++ member
access (§29) and neither is a token of a mathematical unit (§3.1). Nor has a
proposition written as a comma expression, `ensures (P, Q)` (§32), which would
state `Q` alone: write `P && Q`, or a clause for each.

## 51. Canonical examples

[DEVELOPER_GUIDE.md](./DEVELOPER_GUIDE.md) supplies practical examples. Tests and
formatter checks maintain their agreement with this grammar.

## 52. Syntax ownership

| Region                                              | Authority                               |
| --------------------------------------------------- | --------------------------------------- |
| Ordinary declarations, templates and runtime bodies | C++ and Clang                           |
| Contracts and refinement predicates                 | C++L grammar and SPEC                   |
| Proof declarations, statements and arms             | C++L grammar and SPEC                   |
| Canonical presentation                              | Shared C++L formatter plus clang-format |

## 53. Superset invariant

A contextual addition must never reinterpret valid supported C++. No spelling
in historical RFCs overrides this grammar. Verification limitations do not
introduce alternative syntax or permission to accept unchecked proof evidence.
