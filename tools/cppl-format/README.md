# cppl-format

`cppl-format`, part of [CPPL](../../README.md), is the standalone command-line
formatter for **C++L - C++ with
Laws**.

It is a thin CLI over `cppl::formatter` (`compiler/formatter`), the same
canonical-formatting engine `cppl-lsp` calls for
`textDocument/formatting`/`rangeFormatting`/`onTypeFormatting`. The CLI and
the language server share one engine and always agree: there is no
CLI-specific or editor-specific notion of canonical C++L formatting.

---

## What it formats

Ordinary C++ layout (indentation, line width, brace style, spacing) is
delegated entirely to `clang-format`, using the repository's `.clang-format`
by default. `cppl-format` does not reimplement any of that.

It changes white space alone there. Whatever the configuration asks,
`clang-format` is kept from all that would change a token or a comment:
`cppl-format` sorts no `#include` and no `using` declaration, moves no
qualifier, adds or drops no brace, parenthesis, comma or `;`, parts or rewrites
no literal, adds no `// namespace` comment and wraps no comment. A comment moves
with the code beside it. The lines of a document end as most of them do,
whatever `LineEnding` says. Every other setting of the configuration applies.

On top of `clang-format`'s output, `cppl-format` relocates C++L-specific
declaration clauses so each begins its own continuation line, indented one
level from the enclosing declaration or loop header, with the opening `{` on
its own separate line back at the declaration's column:

```cpp
// before
verified int fifty(int x) ensures (result == 50) {
    return 50;
}

// after
verified int fifty(int x)
    ensures (result == 50)
{
    return 50;
}
```

This applies to `expects`, `ensures`, `invariant`, `proves` and `decreases`.
A clause keyword and its `(` are separated by exactly one space,
`expects (x > 0)`. A clause written several times (`expects` and `ensures`)
keeps one line per clause, in source order.

The mem-initializers of a constructor begin a line of their own between its
clauses and its body, indented as the clauses are. They share that line where
they fit on it and stand on a line each where they do not:

```cpp
    verified Span(unsigned n)
        ensures (length == n && used == 0u)
        : length(n), used(0u)
    {}
```

Inside a clause, `==>` and `<==>` stay whole and spaced, a long proposition
is broken by the connectives' precedence (`&&` over `||` over `==>` over
`<==>`), the parentheses as written are kept, and `->` is C++ member access
laid out as C++. A clause is an expression, so `&&`, `*` and `&` in it are
spaced as operators, `a < b && b < c ==> a < c`, also where a declaration
would put a declarator, `a * (b + c)` and `a * *p` at the start of a clause
included. The connectives in the body of a mathematical definition (`@def`)
stay whole and spaced in the same way. The further lines of a clause too long
for one are aligned behind its `(`.

A proposition that holds a quantifier is kept as written. The names and commas
of its clause and the premises beside it are laid out all the same, so
`expects(a:forall(@N j){j < k ==> P(j)},b:i<k)` becomes
`expects (a : forall(@N j){j < k ==> P(j)}, b : i < k)`, and the clause breaks
after its commas where one without a quantifier does.

The braces of a dependent type hold a type or a proposition and open no
block. They are closed up as its parentheses are, `@Sigma(@Z n){@N} x`, in a
parameter and in the result of a definition alike. The `=` after the arguments
of a type is a token of its own, which C++ would read together with their `>`:
`@def same(@Seq<@Z> s):@Seq<@Z>=s;` becomes
`@def same(@Seq<@Z> s) : @Seq<@Z> = s;`.

In a proof body, every assumption is written `assume h : P;` and every `let`
gets the header `let h : P = ` or `let h = `, with `P` (a proposition, or the
mathematical type of a `let`) kept as written; a body `{ ... }` is laid out as
a block, and the right-hand side of any other binding is laid out as C++:

```cpp
// before
proof p(unsigned x) proves (x == 0u ==> x <= x) {
  assume h:x == 0u;
  let a:x<=x=refl_le( x );
    let b=refl_le(x);
  exact a;
}

// after
proof p(unsigned x)
    proves (x == 0u ==> x <= x)
{
    assume h : x == 0u;
    let a : x<=x = refl_le(x);
    let b = refl_le(x);
    exact a;
}
```

Formatting changes whitespace only; the evidence of a formatted program is
that of the original.

Refinement `where` clauses stay on their declaration and are never relocated.
One follows the base type on its line where the declaration fits the column
limit there. Otherwise it begins the next line, indented as a continuation line
is, and its predicate is wrapped as a C++ expression:

```cpp
type Percentage = int where (self >= 0 && self <= 100);

type Reading = int
    where ((self >= 0 && self <= 100) || (self >= 1000 && self <= 2000 && self != 1500) || self == 4000 ||
           self == 4500 || self == 5000);
```

---

## How to build

`cppl-format` builds as part of the ordinary CMake project; there is no
separate build step.

```sh
make build
```

or, directly:

```sh
cmake --preset dev
cmake --build build/dev
```

The executable is produced at `build/dev/bin/cppl-format`.

---

## How to run

```sh
cppl-format [options] <file>...
```

By default, formatted output is written to stdout and the input files are
left untouched.

```text
-i, --in-place            Rewrite each file in place instead of printing to stdout.
--check                   Name each input file that is not canonical, a line
                           each on standard error, and exit 1 if there is one;
                           write nothing else.
--clang-format=<path>     Use a specific clang-format executable instead of
                           the one selected at configure time.
```

`-i` and `--check` are mutually exclusive.

Examples:

```sh
# Print the canonical form of a file to stdout.
cppl-format path/to/file.cpp

# Reformat a file in place.
cppl-format -i path/to/file.cpp

# Verify a whole directory is canonically formatted (e.g. in CI);
# exits nonzero if anything would change.
cppl-format --check tests/fixtures/*.cpp

# Use a non-default clang-format binary.
cppl-format --clang-format=/opt/llvm/bin/clang-format -i path/to/file.cpp
```

Formatting is idempotent: running `cppl-format -i` twice on the same file
produces no further changes after the first pass. A whole document is
formatted again from its own output until a pass changes nothing (at most four
passes), because a pass can move what a later pass lays out by, such as the `{`
of a body behind its contract, with which the comments of the body's first
lines are aligned. Range formatting is one pass.

The layout does not depend on line endings. Every line of a formatted document
ends as most of its lines do, in LF or in CR LF, so a file that mixes the two
is not canonical.

---

## CI integration

`cppl-format --check` is folded into the repository's existing `format`/
`format-check` targets (`cmake/CpplFormatting.cmake`), alongside the
ordinary-C++ `clang-format` pass (`cmake/Formatting.cmake`):

```sh
make format          # rewrites both ordinary C++ and C++L-specific layout
make format-check     # fails if either layer has drifted
```

There is one command a developer or CI runs, not two separate formatters to
remember to invoke.

---

## How to run the tests

```sh
make test
```

or, to run only the formatter-related suites:

```sh
ctest --test-dir build/dev -R 'formatter_test|lsp_formatting_test|format_check'
```

- `formatter_test` exercises `compiler/formatter` directly: laws, verified
  functions, loops, refinements, proofs, range/on-type formatting,
  `check_style`, and an idempotency property test over the real fixture
  corpus under `tests/fixtures/`.
- `lsp_formatting_test` proves `cppl-lsp`'s formatting handlers and the
  shared engine produce byte-identical output over the same input.
- `format_check` (`tests/format/format_check.sh`) drives the installed
  `cppl-format` binary exactly as a developer or CI would, covering
  `--check`, `-i`, and idempotency.

---

## Relationship to `cppl-lsp`

`cppl-format` and `cppl-lsp` are two surfaces over one engine:

```text
                cppl::formatter (compiler/formatter)
               /                                    \
              /                                      \
             ▼                                        ▼
      cppl-format CLI                             cppl-lsp
   (--check / -i / stdout)          (textDocument/formatting, rangeFormatting,
                                      onTypeFormatting, publishDiagnostics
                                      style warnings)
```

Neither surface owns a second definition of what "canonical" means. New
formatting rules belong in `compiler/formatter`, not in the CLI or the LSP
individually.

See `tools/cppl-lsp/README.md` for the language server's formatting
capabilities, and `compiler/formatter/include/cppl/formatter/format.hpp` for
the engine's API.
