# C++L erasure reference

Which ordinary C++ program will Clang compile after verification?

Proofs can determine whether a build succeeds. The runtime program keeps
the behavior the source specifies, including validation failures, effects,
destruction and exceptional exits.

[SPEC.md](SPEC.md#36-erasure) and its [erasure matrix](SPEC.md#normative-annex-m--erasure-and-runtime-equivalence-matrix)
define the rules. [ARCHITECTURE.md](ARCHITECTURE.md#10-runtime-projection-and-erasure-classes)
describes the two projections. [STATUS.md](STATUS.md#proof-erasure-status)
records implementation and test coverage.

## What preservation means

Fix the language mode, target, preprocessing configuration, linked units
and execution environment. For each accepted program `p`, ERASE-005 and
ERASE-006 require

```text
Sem_runtime(p) = Sem_runtime(erase(p))
```

Read this as equality of possible observations in both directions. An
observation possible before erasure must still be possible afterwards,
and erasure must introduce none. This includes the order of effects,
object lifetime, unwinding and divergence. For a program with several
permitted outcomes, comparing two successful runs examines only the
outcomes those runs selected.

The source side uses the executable meaning of the C++L constructs.
The analysis projection contains additional C++ used to resolve formal
expressions. Running those analysis declarations would give the wrong
comparison. The runtime side consists of the retained ordinary C++ and the
specified lowerings.

## What reaches Clang

Classification follows the resolved role of a construct. Ordinary C++
identifiers keep their ordinary meanings, even when spelled like a C++L
word. The table describes the runtime effect. The [source position rules](#source-positions-and-directives)
also apply to each removal and replacement.

| Source construct | Runtime projection |
| --- | --- |
| `law`, `trusted law`, `proof` | Remove the entire declaration, including any body. Trusted dependencies stay in verification metadata. |
| Proof terms, quantifiers, proof-side `cases`, `decompose` and `induction` | Remove them with the enclosing proof text. No witness, binding, loop or dispatch runs. |
| `verified`, `pure`, `expects`, `ensures`, `invariant`, `decreases` | Remove the modifiers and clauses. Keep the function or loop and its ordinary control flow. |
| Formal `result`, `old`, `self`, memory propositions, mathematical values and proof-only indices | Remove the formal use. No saved entry copy, capability field or extra argument is needed. Independently used runtime values remain. |
| `ghost` | Remove the whole declaration, including its initialization. Admissibility is checked first. |
| `unsafe` | Remove the marker. Keep the function or block, including its braces, operations and scope exits. |
| Standalone `contradiction` on a runtime path | Remove the words and keep the terminating `;`. |
| `cases` or `decompose` on a runtime path | Replace the whole split, including claims in its arms, with one empty statement. The subject is never evaluated by the split. |
| Refinement declaration | Emit an alias of the base representation. Emit a validator alongside it when the unit explicitly requests validation. |
| `validate<R>(e)` | Call the validator for `R` with `e` evaluated once. |
| Ordinary checks, side effects, lifetime operations, volatile accesses and atomics | Preserve the executable C++ operations. |

See ERASE-001 through ERASE-004, ERASE-007 through ERASE-016,
ERASEMATRIX-001 through ERASEMATRIX-003 and IRRELEVANCE-001. A failed
obligation fails verification. Erasure has no provision for turning it
into an assertion, an implicit validator or a call to a proof runtime.

### Why an empty statement matters

In [`unbraced`](../tests/fixtures/equivalence/path_splits.cpp), the only
body of `if (flag)` is a proof split on `m`. The [hand-erased C++](../tests/fixtures/equivalence/path_splits.reference.cpp)
contains the following enumeration and function.

```cpp
enum class Mode : unsigned { idle = 0u, busy = 1u };

unsigned unbraced(Mode m, bool flag) {
    if (flag)
        ;
    return 1u;
}
```

The return executes for either value of `flag`. Deleting the empty statement
would make the return conditional and let control reach the end of a
value-returning function when `flag` is false. The same issue arises for a
standalone path claim (CASE-017, VERIFIED-045, ERASE-016).

### Refinements and native identity

A declaration such as `type Index(unsigned n) = unsigned where (self < n);`
lowers to `template <unsigned n> using Index = unsigned;`. The alias keeps
the C++ type spelling usable. An `Index<4>` parameter carries an `unsigned`
at the ABI boundary. A separately declared runtime length parameter still
exists. Overloads whose distinction would disappear in the native signature
must be diagnosed. No proof argument, wrapper, tag, status flag, additional
field or calling convention change encodes membership (REFINE-016,
REFINE-017, ERASE-010, [refinement ABI](COMPATIBILITY.md#28-refinement-abi)).

### Explicit validation

The following example comes from the
[runtime validation fixture](../tests/fixtures/runtime_validation.cpp).
The source requests an actual Boolean test.

```cpp
type Percentage = int where (self >= 0 && self <= 100);

verified int validated_percentage(int raw)
    ensures (result >= 0 && result <= 100)
{
    if (validate<Percentage>(raw)) {
        Percentage p = raw;
        return p;
    }
    return 0;
}
```

The [ordinary C++ counterpart](../tests/fixtures/runtime_validation.reference.cpp)
shows the relevant declarations below, with spacing adjusted for readability.

```cpp
using Percentage = int;
[[maybe_unused]] static inline bool __cppl_v_Percentage(int self) {
    return static_cast<bool>(self >= 0 && self <= 100);
}

int validated_percentage(int raw) {
    if (__cppl_v_Percentage(raw)) {
        Percentage p = raw;
        return p;
    }
    return 0;
}
```

For `raw = 101` the test fails and the function returns zero. The
[rejected version](../tests/fixtures/negative/validation_failure_path.cpp)
tries to enter `Percentage` on that failure path. The alias would allow
the assignment in ordinary C++, so verification has to catch it before
execution.

The same fixture's `percentage_or_zero` writes
`if (raw >= 0 && raw <= 100)` directly. That condition stays as written.
The verifier proves membership from the selected path. Only the explicit
validation expression creates a `RUNTIME-CHECKED` site. A `PROVEN`
contract depending on the site retains that dependency, as described in
[the formal semantics reference](FORMAL_SEMANTICS.md#reading-the-result).

RUNTIMECHECK-018 through RUNTIMECHECK-021 restrict validation to eligible
runtime expressions in verified bodies outside `unsafe`. The predicate must
be executable and defined for every base value. Indexed refinements and
refinements over a refined base are excluded. In a unit with no validation
of `Percentage`, its declaration emits just the alias.

## What must be checked before removal

### Ghost effects and C++ lookup

A ghost initializer can have effects hidden behind ordinary C++ syntax.
The checker considers default member initializers, implicit construction,
copies, temporary destruction and the ghost object's own destruction.
An observable effect prevents admission. A runtime use of a ghost is refused
even in unreachable code. This protects runtime branches, returned values,
object layout and foreign calls from depending on erased data (GHOST-001,
GHOST-002, ERASE-011, [ghost refusals](../tests/negative/ghost_state.sh)).

A Law also cannot become an overload candidate for ordinary C++.
Analysis keeps formal names separate. Proof text that alone would instantiate
a template could introduce a friend or change deduction for later ordinary
code. When the compiler cannot establish agreement it refuses the use
(LAW-008, ERASE-019, [template refusals](../tests/negative/proof_instantiation.sh)).
Blanking an otherwise well-formed span would be too late to fix a change in
the meaning of the analyzed program.

### Source positions and directives

For a translation unit using C++L, recognition and projection start from the
same preprocessed input. Proof-only text is blanked with spaces, preserving
line breaks and surviving directive lines. A `#pragma pack` inside a Law can
still affect the layout of a later record. A line marker can affect the
value of `__builtin_LINE()`. A non-line-marker directive in an expression
or statement that CPPL restates in generated C++ is refused where the rule
requires it (ERASE-017).

Ordinary C++ following a replacement keeps its line and column. The
analysis projection also resumes ordinary code at that position. Otherwise
`__builtin_COLUMN()` could even select different template arguments.
A lowering that cannot leave later code on its line in place is refused.
Columns here are byte positions in the preprocessed text, where runs of
whitespace between tokens may already have collapsed (ERASE-018,
[position tests](../tests/e2e/erasure_positions.sh),
[directive tests](../tests/e2e/erasure_directives.sh)).

## How to inspect a build

From the repository root with `cppl` on the path, the following command
writes the runtime projection, requests the trust report and builds the
fixture. The `tmp` directory must exist.

```sh
cppl -std=c++20 tests/fixtures/runtime_validation.cpp \
    --cppl-emit-projection=tmp/validation.ii --cppl-trust-report \
    -o tmp/validation
```

Look for `validated_percentage` in the `.ii` file and for its validation
site in the report. The generated validator is runtime code. The site's
source location and the contracts that depend on it are verification data.

The [unit validator](../compiler/erasure/src/erase.cpp) checks token
boundaries for the recognized forms, span bounds, permitted blanking,
canonical replacements, unchanged ordinary bytes and source positions.
For example, widening a `verified` span to consume an adjacent `static`
must fail even when the projected text agrees with the widened span.
[Projection tests](../tests/unit/projection_test_erasure.cpp) exercise
corrupted metadata and text.

The driver supplies the checked bytes to Clang as preprocessed C++. For
externally linked verified functions it also compares the observed symbol,
calling convention, parameter and result types and relevant layout in the
analysis and runtime declarations. A discrepancy fails compilation. Both
observations use Clang, so backend behavior remains a separate dependency
([erasure trust](TRUST.md#29-erasure-and-lowering-trust),
[ABI observations](TRUST.md#301-abi-promises)).

### Shared headers

`cppl --cppl-emit-erased-header=<file> <header>` works on the written
header under one configuration. It replaces written C++L text with spaces,
retaining directives, includes and surrounding C++ at their original
positions. It checks the readings accepted by the supported language modes,
with C++ required. Constructs supplied by macros and forms needing runtime
replacement, such as a refinement declaration, are refused. So is a verified
function that the header defines with a loop not shown to end: a native client
compiles it, and its compiler may assume that the loop ends (CORRECT-007). A
native client can compile against the output. A verified client needs the
contract-bearing declaration and the matching verification interface to rely on
the contract (TU-006 through TU-008, [header tests](../tests/e2e/erased_headers.sh)).

## Scope of the evidence

| Evidence | What it establishes |
| --- | --- |
| [Hand-erased programs](../tests/e2e/erasure_equivalence.sh) and [ABI tests](../tests/e2e/abi_equivalence.sh) | Regression comparisons of retained tokens, behavior and generated code for selected fixtures, plus native interoperability checks. Both programs are compiled under the same options, with `-fno-finite-loops` where a contract is partial because of a loop, as `cppl` adds it there (CORRECT-007). Cross-target assembly comparisons cover code generation only. |
| [Whole-program erasure](../formal/rocq/ErasureSemantics.v) | For ordered contextual syntax, `language_erasure` relates the source reading to the erasure algorithm. `runtime_erasure` lifts this to any fixed C++ observation relation over the ordered list of named units. |
| Build replay (M6) | For accepted unit records, `erasure_correct` relates the mathematical output to the recorded runtime bytes. `observable_erasure` transfers possible observations both ways under the same interpretation. |
| [Scalar execution certificate](../tools/formal/REFINEMENT.md#checking-scalar-execution-after-erasure) | On its admitted fragment, the evaluators for the recorded analysis AST, VIR and erased AST agree. This result has narrower input requirements than the whole-program byte correspondence. |

Ordinary compilation runs structural validation. Replay additionally checks
the records. Applying the formal results to a native build still depends on
preprocessing, correct contextual recognition, admissibility checks, faithful
capture, the binding of the checked file to Clang's input and the native
toolchain. The [mathematical statement](FOUNDATIONS.md#115-erasure) and
[trust inventory](TRUST.md#41-formal-verification-and-mechanized-meta-theory)
explain those premises.
