# RFC 0022: The V1 verified C++ subset

## Status

Accepted. Records the scope of V1: which C++ constructs a verified body may use,
and three scope decisions -- arithmetic, induction and dependent reasoning. It
changes no normative rule: each refusal it records is one `SPEC.md` already
permits or requires. Implementation status: `docs/STATUS.md` ("Verified C++
subset"); the matrix itself: `tests/fixtures/subset/manifest.tsv`, checked by
`tests/e2e/safety_subset.sh`.

## Summary

`STATUS.md` ("V1 target") allows V1 to verify only a defined subset of C++, and
requires that subset to be explicit. This RFC makes it explicit and executable.
Every construct `SPEC.md` Annex X lists (`CONSTRUCT-001` to `CONSTRUCT-151`) has
one row in a manifest and one fixture per outcome:

- **verified** -- a verified body may use the construct and it is modeled: a
  fixture using it is proven with nothing unresolved and runs, and its twin, the
  same program with one thing false, is refused, which shows the construct is
  modeled rather than passed over;
- **refused** -- a verified body using the construct is refused with a
  diagnostic naming it, and no object is written.

Nothing is a third thing. A construct outside the subset stays ordinary C++,
executable outside verified bodies and inside `unsafe` blocks; it is never
verified silently.

The three decisions:

1. **Arithmetic.** V1 verifies `+`, `-`, `*`, unary `-`, `/`, `%`, the six
   comparisons and conversions between integer types, at every width from 1 to
   64 bits (RFC 0006, RFC 0019). At acceptance it refused shifts, bitwise
   operators, conversions to or from `bool`, enumerations and floating point,
   the character types other than `char`, `signed char` and `unsigned char`,
   and bit-fields in verified bodies. All of them but floating point have since
   been modeled as C++ defines them, with no kernel change (Arithmetic,
   below).
2. **Induction.** V1 implements induction over unsigned machine integers
   (INDUCT-002, INDUCT-003) and nothing else. Signed integers are ill-formed
   subjects by `SPEC.md` 21.2; `@N` belongs to the proof-only domains, which V1
   does not implement. RFC 0036 has since added induction over `@N`.
3. **Dependent and indexed relationships.** V1 provides them through indexed
   refinements, contracts and propositions that depend on parameters, and
   indexed observation (RFC 0016). The kernel has no type families: an indexed
   refinement is applied by Clang's template substitution before the kernel
   sees it. Symbolic indices (DEP-006) were added later, without a kernel change:
   the obligation generator specializes the predicate of the family. In a verified
   function's signature an index reads only `const` by-value parameters.

## Motivation

Annex X states, for each construct, the obligations a complete implementation
must preserve; it does not say which constructs an implementation verifies
today, and it should not. Before this RFC that answer was spread over
`STATUS.md` prose, the diagnostics of `clang/src/bridge.cpp` and the negative
tests, and no test failed when a construct changed sides. A construct accepted
without being modeled -- the one failure `STATUS.md` forbids outright -- would
have gone unnoticed as long as no contract depended on it.

The manifest closes that gap three ways. It names every construct, so none is
left unclassified. Its verified rows each carry a refused twin, so acceptance
alone never counts as support. And it is compared against Annex X on every run,
so a construct the specification adds is refused until it is classified.

## Goals

- One row per Annex X construct, each with the fixtures that show its outcome.
- For each verified construct, evidence that it is modeled: a refused twin.
- For each refused construct, a written-out refused fixture and the diagnostic
  it must produce.
- The three scope decisions above, each consistent with `SPEC.md`, `STATUS.md`
  and `ROADMAP.md`.

## Non-goals

- Widening the subset. Every outcome here is the implementation's today.
- Verifying programs that use a construct only outside verified bodies. That is
  ordinary C++ and is compiled as such (`SPEC.md` 4).
- Soundness of what a trusted law, a library model or an `unsafe` block
  asserts; those are trust boundaries (`TRUST.md`).

## The subset

At acceptance 84 constructs were verified and 67 refused. The manifest is the normative list, and this table follows it: 126 verified and 25 refused.

| Construct | Name | V1 | Refused with |
| --- | --- | --- | --- |
| CONSTRUCT-001 | integer literal | verified | -- |
| CONSTRUCT-002 | floating literal | verified | -- |
| CONSTRUCT-003 | character literal | verified | -- |
| CONSTRUCT-004 | string literal | refused | local 'text' has type 'const char *', which is not modeled |
| CONSTRUCT-005 | boolean literal | verified | -- |
| CONSTRUCT-006 | nullptr literal | verified | -- |
| CONSTRUCT-007 | identifier expression | verified | -- |
| CONSTRUCT-008 | qualified-id | verified | -- |
| CONSTRUCT-009 | `this` expression | verified | -- |
| CONSTRUCT-010 | parenthesized expression | verified | -- |
| CONSTRUCT-011 | lvalue-to-rvalue conversion | verified | -- |
| CONSTRUCT-012 | array-to-pointer conversion | refused | local 'first' has type 'const unsigned int *', which is not modeled |
| CONSTRUCT-013 | function-to-pointer conversion | refused | local 'function' has type 'unsigned int (*)(unsigned int)', which is not modeled |
| CONSTRUCT-014 | integral promotion | verified | -- |
| CONSTRUCT-015 | usual arithmetic conversion | verified | -- |
| CONSTRUCT-016 | qualification conversion | verified | -- |
| CONSTRUCT-017 | temporary materialization | verified | -- |
| CONSTRUCT-018 | unary plus | verified | -- |
| CONSTRUCT-019 | unary minus | verified | -- |
| CONSTRUCT-020 | logical not | verified | -- |
| CONSTRUCT-021 | bitwise complement | verified | -- |
| CONSTRUCT-022 | address-of | refused | local 'where' has type 'unsigned int *', which is not modeled |
| CONSTRUCT-023 | dereference | verified | -- |
| CONSTRUCT-024 | prefix increment | verified | -- |
| CONSTRUCT-025 | postfix increment | verified | -- |
| CONSTRUCT-026 | prefix decrement | verified | -- |
| CONSTRUCT-027 | postfix decrement | verified | -- |
| CONSTRUCT-028 | addition | verified | -- |
| CONSTRUCT-029 | subtraction | verified | -- |
| CONSTRUCT-030 | multiplication | verified | -- |
| CONSTRUCT-031 | division | verified | -- |
| CONSTRUCT-032 | remainder | verified | -- |
| CONSTRUCT-033 | left shift | verified | -- |
| CONSTRUCT-034 | right shift | verified | -- |
| CONSTRUCT-035 | bitwise and | verified | -- |
| CONSTRUCT-036 | bitwise or | verified | -- |
| CONSTRUCT-037 | bitwise xor | verified | -- |
| CONSTRUCT-038 | less-than | verified | -- |
| CONSTRUCT-039 | less-or-equal | verified | -- |
| CONSTRUCT-040 | greater-than | verified | -- |
| CONSTRUCT-041 | greater-or-equal | verified | -- |
| CONSTRUCT-042 | equality operator | verified | -- |
| CONSTRUCT-043 | inequality operator | verified | -- |
| CONSTRUCT-044 | three-way comparison | verified | -- |
| CONSTRUCT-045 | logical and runtime | verified | -- |
| CONSTRUCT-046 | logical or runtime | verified | -- |
| CONSTRUCT-047 | logical conjunction formal | verified | -- |
| CONSTRUCT-048 | logical disjunction formal | verified | -- |
| CONSTRUCT-049 | conditional operator | verified | -- |
| CONSTRUCT-050 | assignment | verified | -- |
| CONSTRUCT-051 | compound assignment | verified | -- |
| CONSTRUCT-052 | comma operator | verified | -- |
| CONSTRUCT-053 | member access dot | verified | -- |
| CONSTRUCT-054 | member access arrow | verified | -- |
| CONSTRUCT-055 | built-in subscript | verified | -- |
| CONSTRUCT-056 | overloaded subscript | verified | -- |
| CONSTRUCT-057 | direct function call | verified | -- |
| CONSTRUCT-058 | member function call | verified | -- |
| CONSTRUCT-059 | virtual call | verified | -- |
| CONSTRUCT-060 | function pointer call | refused | call does not resolve to an ordinary function |
| CONSTRUCT-061 | callable object invocation | verified | -- |
| CONSTRUCT-062 | constructor call | verified | -- |
| CONSTRUCT-063 | conversion function call | verified | -- |
| CONSTRUCT-064 | static_cast | verified | -- |
| CONSTRUCT-065 | dynamic_cast | refused | a dynamic_cast at line 13 converts a pointer, whose result is null where the dyn |
| CONSTRUCT-066 | const_cast | refused | a const_cast at line 9: removing const grants no permission to write the object |
| CONSTRUCT-067 | reinterpret_cast | refused | a reinterpret_cast at line 9: the pointer or reference it forms proves no alignm |
| CONSTRUCT-068 | C-style cast | verified | -- |
| CONSTRUCT-069 | functional cast | verified | -- |
| CONSTRUCT-070 | sizeof | verified | -- |
| CONSTRUCT-071 | alignof | verified | -- |
| CONSTRUCT-072 | decltype | verified | -- |
| CONSTRUCT-073 | noexcept expression | verified | -- |
| CONSTRUCT-074 | typeid | refused | a typeid at line 10: the std::type_info object it yields, which identifies a typ |
| CONSTRUCT-075 | new expression | refused | local 'cell' has type 'unsigned int *', which is not modeled |
| CONSTRUCT-076 | delete expression | refused | only if/else, while and for loops, blocks, local declarations, assignments, and  |
| CONSTRUCT-077 | placement construction | refused | local 'cell' has type 'unsigned int *', which is not modeled |
| CONSTRUCT-078 | lambda expression | verified | -- |
| CONSTRUCT-079 | fold expression | verified | -- |
| CONSTRUCT-080 | requires expression | verified | -- |
| CONSTRUCT-081 | pack expansion | verified | -- |
| CONSTRUCT-082 | co_await | refused | error [verification-interface]: verified function 'probe' is declared but not defined in this translation unit |
| CONSTRUCT-083 | co_yield | refused | error [verification-interface]: verified function 'probe' is declared but not defined in this translation unit |
| CONSTRUCT-084 | co_return | refused | error [verification-interface]: verified function 'probe' is declared but not defined in this translation unit |
| CONSTRUCT-085 | expression statement | verified | -- |
| CONSTRUCT-086 | null statement | verified | -- |
| CONSTRUCT-087 | compound statement | verified | -- |
| CONSTRUCT-088 | declaration statement | verified | -- |
| CONSTRUCT-089 | if statement | verified | -- |
| CONSTRUCT-090 | if constexpr | verified | -- |
| CONSTRUCT-091 | switch statement | verified | -- |
| CONSTRUCT-092 | while statement | verified | -- |
| CONSTRUCT-093 | classic for statement | verified | -- |
| CONSTRUCT-094 | range-for statement | verified | -- |
| CONSTRUCT-095 | do-while statement | verified | -- |
| CONSTRUCT-096 | break statement | verified | -- |
| CONSTRUCT-097 | continue statement | verified | -- |
| CONSTRUCT-098 | return statement | verified | -- |
| CONSTRUCT-099 | goto statement | verified | -- |
| CONSTRUCT-100 | label statement | verified | -- |
| CONSTRUCT-101 | try block | refused | only if/else, while and for loops, blocks, local declarations, assignments, and  |
| CONSTRUCT-102 | catch handler | refused | only if/else, while and for loops, blocks, local declarations, assignments, and  |
| CONSTRUCT-103 | throw expression | verified | -- |
| CONSTRUCT-104 | inline asm | refused | only if/else, while and for loops, blocks, local declarations, assignments, and  |
| CONSTRUCT-105 | local variable declaration | verified | -- |
| CONSTRUCT-106 | static local declaration | refused | local 'calls' has static storage and is not a constant |
| CONSTRUCT-107 | thread_local declaration | verified | -- |
| CONSTRUCT-108 | global variable declaration | refused | 'configured' has static storage and is not a constant |
| CONSTRUCT-109 | reference declaration | verified | -- |
| CONSTRUCT-110 | pointer variable declaration | refused | local 'none' has type 'const unsigned int *', which is not modeled |
| CONSTRUCT-111 | array declaration | verified | -- |
| CONSTRUCT-112 | structured binding | verified | -- |
| CONSTRUCT-113 | namespace declaration | verified | -- |
| CONSTRUCT-114 | namespace alias | verified | -- |
| CONSTRUCT-115 | using declaration | verified | -- |
| CONSTRUCT-116 | using directive | verified | -- |
| CONSTRUCT-117 | typedef declaration | verified | -- |
| CONSTRUCT-118 | using type alias | verified | -- |
| CONSTRUCT-119 | enum declaration | verified | -- |
| CONSTRUCT-120 | class declaration | verified | -- |
| CONSTRUCT-121 | union declaration | refused | error [unsupported-semantics]: verified member function 'Word::get' is not verified by this implementation: it |
| CONSTRUCT-122 | bit-field declaration | verified | -- |
| CONSTRUCT-123 | function declaration | verified | -- |
| CONSTRUCT-124 | function definition | verified | -- |
| CONSTRUCT-125 | defaulted function | verified | -- |
| CONSTRUCT-126 | deleted function | verified | -- |
| CONSTRUCT-127 | friend declaration | verified | -- |
| CONSTRUCT-128 | static_assert | verified | -- |
| CONSTRUCT-129 | attribute specifier | verified | -- |
| CONSTRUCT-130 | alignas specifier | verified | -- |
| CONSTRUCT-131 | extern linkage declaration | verified | -- |
| CONSTRUCT-132 | template declaration | verified | -- |
| CONSTRUCT-133 | template specialization | verified | -- |
| CONSTRUCT-134 | explicit instantiation | verified | -- |
| CONSTRUCT-135 | concept declaration | verified | -- |
| CONSTRUCT-136 | deduction guide | verified | -- |
| CONSTRUCT-137 | module declaration | refused | error: unknown type name 'verified' |
| CONSTRUCT-138 | module import | refused | fatal error: module 'probe_module' not found |
| CONSTRUCT-139 | module export | refused | error [unsupported-semantics]: 'verified' is applied outside namespace scope |
| CONSTRUCT-140 | constructor | verified | -- |
| CONSTRUCT-141 | destructor | verified | -- |
| CONSTRUCT-142 | copy constructor | verified | -- |
| CONSTRUCT-143 | move constructor | verified | -- |
| CONSTRUCT-144 | copy assignment | verified | -- |
| CONSTRUCT-145 | move assignment | verified | -- |
| CONSTRUCT-146 | virtual function | verified | -- |
| CONSTRUCT-147 | pure virtual function | verified | -- |
| CONSTRUCT-148 | base class conversion | verified | -- |
| CONSTRUCT-149 | downcast | verified | -- |
| CONSTRUCT-150 | multiple inheritance | verified | -- |
| CONSTRUCT-151 | virtual inheritance | verified | -- |

## Arithmetic

What a verified body may use is RFC 0006 and RFC 0019 as implemented: the
operators above, in the type C++ computes them in, each owing its C++
definedness condition on the path that evaluates it (ARITH-003 to ARITH-014).

At acceptance V1 also refused the constructs below. Each is now modeled as C++
defines it, on the kernel's existing ring, quotient, remainder and conversion
primitives:

| Construct                                   | In a verified body | How it is modeled |
| ------------------------------------------- | ------------------ | ----------------- |
| `<<`, `>>`, `<<=`, `>>=`                    | verified           | the product with, or truncating quotient by, `2^count`; the count owed in range, and before C++20 a signed shift's operand nonnegative and its result representable (ARITH-005, ARITH-014, DEFINEDBEHAVIOR-004, DEFINEDBEHAVIOR-005) |
| `&`, `\|`, `^`, `~` and their assignments   | verified           | exactly: a constant mask as remainder runs, two unknown operands bit by bit (ARITH-005) |
| conversions between an integer type and `bool` | verified        | `x != 0` one way, 0 or 1 the other (ARITH-008) |
| conversions to or from an enumeration       | verified           | the integer type of its values: its fixed underlying type, or the narrowest type holding its enumerators, a cast to which owes that its value is one of them (ARITH-008, DECLCOVER-007) |
| `char8_t`, `char16_t`, `char32_t`, `wchar_t` | verified          | the integers Clang gives them, promoted as Clang records (ARITH-008) |
| bit-fields of integer, `bool` or enumeration type | verified     | an integer of its width, read widened, each store owing that the width holds the value (DECLCOVER-011, ARITH-008) |

What it still refuses, and why that conforms:

| Construct                                   | In a verified body | Rule it conforms to |
| ------------------------------------------- | ------------------ | ------------------- |
| conversions to or from floating point       | refused            | ARITH-008, and `SPEC.md` 30 |
| a cast to an enumeration whose fixed type is not read from its declaration, or whose enumerators are all 0 | refused where named | ARITH-008: its values are not computed |
| `wchar_t` where the analysis is not given the width the Clang driver reports | refused where named | its promotion is not modeled (ARITH-008 forbids deriving it anew) |
| a bit-field wider than its type, refined, of a union or with a default member initializer | refused where named | DECLCOVER-011: none is modeled |
| an increment, decrement or compound assignment of a narrow bit-field | refused | ARITH-013: computed in its promoted type, which is not exposed |
| compound assignment of a `bool`, a `char`, `signed char`, `unsigned char` or a short type whose right operand is an `int` or `unsigned int` | verified | computed at the promoted type and converted back (ARITH-013) |
| increment and decrement of those types but `bool` | verified | computed at `int` or `unsigned int`, at the width the Clang driver reports (ARITH-013) |
| any other update of a promoted type | refused | ARITH-013: the computation type is not established |

Shifts and bitwise operators were left out of V1 because verifying them seemed
to need either bit-level reasoning or new kernel primitives, and either would
enlarge the trusted computing base (`TRUST.md` TCB-CORE-001). They were added
for 1.1.0 with neither: each is lowered exactly onto the primitives the kernel
already had (`compiler/obligations/src/bits.cpp`), and the lowering's
identities are proven over the model's integers in `formal/rocq/Bits.v`,
outside the trusted base. What the automation proves about them is bounded;
`STATUS.md` ("Shifts, bitwise operators") lists what stays unresolved.

## Induction

`SPEC.md` 21 defines two principles: over `@N` (21.1) and over an unsigned
machine integer type (INDUCT-002). V1 implements the second, as the kernel's
fifteenth rule, with the range premise `pred < max(T)` in the successor arm so
that no step relies on wraparound (INDUCT-003). Every other subject is refused:

- a signed integer, by 21.2, which makes such an induction ill-formed;
- an enumeration, a refinement, a pointer, a record or a character type, by
  INDUCT-004, since the specification defines no principle for them;
- `@N`, because V1 does not implement the proof-only domains of `SPEC.md` 19.1.
  RFC 0026 and RFC 0036 added `@N` and its induction after V1.

Structural induction over pointer structures, recursive objects or `@`
collections is not provided.

## Dependent and indexed relationships

`SPEC.md` 18 provides dependent meaning through indexed refinements and formal
propositions (DEP-001, DEP-003). V1 provides:

- indexed refinements, `type R(T n) = B where (P(n))`, applied at a C++
  constant template argument, whose index is stable by construction (DEP-002);
- contracts and propositions whose meaning depends on parameters, including
  universally quantified and implicational ones (the dependent-function reading
  of DEP-003);
- indexed observation, `Element(subject, index)`, with the bound a separate
  obligation (RFC 0016).

The kernel implements no type families ("Dependent application of type
families" in `STATUS.md`): an indexed refinement reaches the kernel already
applied, as the predicate of its instance. Symbolic indices (DEP-006, DEP-007)
came after V1 and reach the kernel the same way.

## Runtime semantics

None. The manifest and its fixtures change nothing the compiler emits.

## C++ interoperability

A refused construct is refused only inside a verified body, or wherever the row
says it is refused; the same construct in ordinary C++ is compiled by Clang as
it always was.

## Safety

The matrix is the safety argument's inventory: every construct is either
modeled, with a refused twin that fails if the model is dropped, or refused,
with a fixture that fails if the refusal is dropped.

## Trust impact

None. No construct becomes trusted, and no rule is added to the kernel.

## Erasure

Unchanged. The verified fixtures run, which exercises their erased form.

## Diagnostics

Each refused row pins its diagnostic, and each verified row's twin is refused
with the proof failure its one change causes. Most refusals are in the category
`unsupported-semantics` and name the construct as the bridge sees it: the
operator, the local's type, the statement kind. Three are weaker than they
should be, and are recorded as they are so that improving one is a visible
change:

- a coroutine (`co_await`, `co_yield`, `co_return`) is reported as a verified
  function declared but not defined, because its body is not read as one;
- `extern "C"` around a verified function, and `export` in a module, are
  reported as `verified` applied outside namespace scope;
- a module declaration or import fails in Clang, before C++L sees the unit,
  because the driver does not build module interfaces.

None of them is ever accepted.

## Alternatives considered

- **A list in `STATUS.md` only.** Prose drifts from the implementation, and no
  test fails when it does.
- **Verifying shifts and bitwise operators before V1.** It would add kernel
  primitives and rules for constructs V1 does not need to show its workflow.
- **Accepting unmodeled constructs whose values no contract mentions.** A value
  a contract does not mention can still decide a path, a store or a call, so
  "unmentioned" is not "irrelevant"; `STATUS.md` forbids the silent acceptance.

## Drawbacks

Each Annex X construct needs a fixture and each verified one a twin. That is the
point: the cost of claiming a construct is showing it.

## Testing strategy

`tests/e2e/safety_subset.sh` checks, on every run, that the manifest classifies
each Annex X construct exactly once, that every fixture belongs to a row, that
each verified fixture is proven with nothing unresolved, links and runs, and
that each refused fixture is refused with its diagnostic and writes no object.

## Compatibility

None: a program the compiler accepted before is accepted, and one it refused is
refused.

## Unresolved questions

- Which of the refused constructs V2 verifies first. Candidates by demand are
  shifts and bitwise operators, `switch`, and range-based `for` over arrays.
