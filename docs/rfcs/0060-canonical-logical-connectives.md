# RFC 0060 — Canonical logical connectives

## Status and scope

Accepted for C++L 1.2.0. [SPEC FORALL-003](../SPEC.md#82-implication) and
[GRAMMAR.md §3.1, §29 and §33](../GRAMMAR.md#33-precedence) state the rules.
Nothing under `kernel/` changes, and no proposition that was accepted with
an unambiguous reading changes its meaning.

## Motivation

C++L has two expression grammars that write propositions: clauses in C++
syntax (contracts, Laws, refinements, loop clauses) and the mathematical
fragment of GRAMMAR.md §3.1. Both spell implication `==>` and equivalence
`<==>`. Two points of their syntax were not settled the same way:

* Equivalence folded left. `a <==> b <==> c` read as `(a <==> b) <==> c`,
  which a reader of mathematics easily takes for "all three agree", a
  different proposition.
* C++ binds the conditional operator and the assignments more loosely than
  `||`, and the connectives are looser than `||` too, so their mutual order is
  given by neither. A clause split `p ==> q ? a : b` as `p ==> (q ? a : b)`,
  while the mathematical fragment reads `(p ==> q) ? a : b`; a clause split
  `E && p ? a : b` as `E && (p ? a : b)`, where C++ reads `(E && p) ? a : b`.

## Rules

1. From tightest to loosest: the C++ operators that bind more tightly than
   `&&`, then `&&`, `||`, `==>`, `<==>`. `&&` and `||` associate to the left,
   `==>` to the right.
2. `<==>` does not associate. A chain is refused at its second `<==>` and
   asks for parentheses, wherever it stands (a quantifier body, an operand of
   choice, an argument, an index, a match arm, under `!`).
3. When a formal connective joins two operands, an operand holding `?` or an
   assignment (`=`, `+=`, ..., `>>=`) outside brackets is refused at that
   operator and asks for parentheses around its C++ expression. Inside
   brackets, argument lists, lambdas and quantifier bodies they stay C++. A
   clause with no formal syntax is C++ and keeps C++ precedence.
4. In the mathematical fragment the choice operator binds more loosely than
   `<==>`, as before; it is the fragment's own operator, not C++'s.
5. `==>` and `<==>` are the only spellings of the two connectives. In a
   clause `->` is always C++ member access; a mathematical unit has neither
   `->` nor `<->` as a token. The earlier development spellings `->` and
   `<->` were never released and are gone without a trace: no migration
   rule, no mixed-unit member test, no compatibility mode and no diagnostic
   of their own. The ordinary rules reject them: Clang's member access rules
   in a clause, the fragment's operand rule in a mathematical unit.

Every refusal is reported at the token it is about.

## Alternatives

Left or right association of `<==>` would accept chains whose intended
reading differs between readers; requiring parentheses costs two characters
and removes the doubt. Giving `?:` a place in the connective order would
make one of the two readings above silently differ from C++.

## Compatibility

The repository writes no unparenthesized chain and no loose operator in a
connective's operand. A program that did is refused with a diagnostic that
names the fix; none changes meaning silently. Every proposition of the
repository is written with `==>` and `<==>`. A clause written with the old
spelling now reads member access: Clang refuses it on Boolean operands, and
on a pointer `p` with a member `m` the text `p -> m` reads that member,
which is what C++ has always meant by it.

## Tests

`unit_connective_test`, `unit_math_parser_test` and `negative_connectives`
(C++17, C++20 and C++23, exact positions), with the mutation rows
`connective-equivalence-chain`, `connective-loose-operand` and
`math-equivalence-chain`.
