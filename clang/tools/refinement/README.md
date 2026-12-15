# Read-only Clang cursor extraction

This standalone research tool exports a selected free-function definition's
actual LibClang cursor tree, plus provenance metadata. It is not a second
frontend, is not linked into the production compiler, emits no verdict, and
must never be used as evidence that the C++ semantics have been verified.
It stays under `clang/` (the repository's Clang-header boundary).

Build the `cppl_clang_snapshot` target, which the default build leaves out:

```sh
cmake --build build/dev --target cppl_clang_snapshot
```

Run from the actual compile command's working directory, with its exact
semantic flags (exclude compiler executable, source input and output flags):

```sh
build/dev/bin/cppl_clang_snapshot /absolute/source.cpp 'c:@F@example#I#' \
  /tmp/CursorExample.metadata -- -std=c++23 -I/absolute/include \
  > /tmp/CursorExample.v
```

Use the actual resolved canonical USR; the example USR is illustrative.
Only consume outputs from a successful exit; remove partial output on failure.
The metadata format is line-oriented TSV; arbitrary strings are hex-encoded
bytes. Node IDs are local to this exact translation unit and run. Metadata
contains target, flags, include paths, referenced declarations, types and layout
queries, source/expansion locations, cursor children and token spellings. Save
source/header contents and compiler build identity separately. Neither the
metadata nor its hash proves semantic correspondence.

`NativeClangFragment.v` translates a restricted cursor *shape* into
`NativeStatementExecution.statement nat nat nat`. Expressions remain opaque
IDs, including calls and implicit conversions. Unsupported statement shapes
produce `None`. The initial candidate language does not interpret declaration
statements, implicit destructor execution, exception handlers, switch, goto,
coroutines, templates, methods, or arbitrary evaluation order. Even a
structurally accepted fragment can contain hidden effects; independent semantic
validation is mandatory. The LibClang cursor API does not expose a complete
Clang semantic AST, CFG or all implicitly instantiated operations. Do not infer
coverage from successful extraction, exact token spans, or `well_shaped`.

Next step: bind to the existing Clang bridge or a complete semantic AST/CFG
export, and prove that its actual transitions (including implicit operations)
match the candidate statement machine and checked leaf catalogue. Use the same
canonical typed source, build options and target in every layer. The test
`formal_coq_refinement` compiles one export against the model and runs it.

The exporter also emits `extracted_annotations` and
`extracted_typed_candidate`. `NativeClangExpressions` checks the candidate
annotation and child arity, performs typed lowering, and requires complete
coverage of the statement leaves. The accepted expression subset consists
of pure integral literals, by-value parameters, same-type wrappers, safe
widening, checked arithmetic, comparisons, short-circuit logical operations,
and conditional expressions. The evaluator reuses `CoreMachineOperations`.
A missing annotation refuses the typed candidate. The model assumes eight-bit
bytes and does not establish physical target layout or Clang source semantics;
this is an executable candidate lowering, not a production verification result.

The exporter also emits `extracted_signature`, `extracted_bound_candidate`
and `extracted_invoke`. The ordered signature is taken from Clang's argument
list. The model rejects missing, duplicate or wrong-typed parameter slots,
wrong arity, unsupported result types and unmatched return expressions.
`extracted_invoke` takes mathematical integer arguments in source declaration
order and an evaluator fuel. It distinguishes refused translation, exhaustion
and completed outcomes; a non-void fallthrough cannot count as a normal return.
Statement-position assignment to an existing non-const scalar value parameter
is supported, with checked pure right-hand sides. Nested assignments,
reference parameters, pointer effects and arbitrary local declarations are
not admitted by this fragment.

`NativeExpressionObligations`, `NativeStatementObligations` and
`NativeStatementTermination` provide path-sensitive proof rules over the
same executable semantics. Loop invariants and decreasing measures are
separate from finite execution fuel. `NativeClangFunction` composes these
rules with a translated signature and argument binding. Their contracts
are about this checked candidate language, not unrestricted C++ execution.

`extracted_executable_candidate` now lowers an accepted scalar body to
`NativeScalarCallExecution.function_body`, with dense parameter slots, typed
arguments, explicit branch and loop destinations and a separate undefined
fallthrough instruction for non-void functions. The independent program
validator checks every instruction and expression, including untaken branches.
The scalar call machine additionally models typed local assignment, direct
calls, recursive frames, return-value installation and exception propagation.
The linked candidate additionally exports direct free-function calls with
resolved canonical declaration identities. It checks exact argument cursor
positions and accepts only arguments independently lowered to pure scalar
expressions. Direct call statements and `return f(args)` are supported when
the callee's return type matches the caller's result type. A shared return
trampoline uses the existing call machine to store and return the value.
`extracted_function` contains the function snapshot and call annotations;
`extracted_linked_candidate` checks it as a one-function program (including
self-recursion). To link several snapshots, compile their generated Rocq
modules and pass all their `FunctionSource` values to
`ClangCallSites.compile_linked`. Duplicate, empty and unresolved function
identities refuse linking. The caller must supply the actual common build
context and independently establish semantic identity of the resolved symbols.
Calls nested inside arithmetic expressions, indirect calls, overload-specific
implicit operations and arbitrary local declarations are not extracted by
this restricted candidate. Statement-position assignment to existing scalar
parameters uses the same checked action lowering as `NativeClangEffects`.
Declaration IDs are remapped to dense slots from the checked signature.
An accepted candidate is not an assertion of C++ source equivalence or absence
of undefined behavior. No candidate is emitted for an unsupported signature.

Metadata V2 additionally records canonical record identities, declaration-order
fields and base specifiers, bit offsets (including negative query failures),
field sizes and alignments, virtual-base markers, explicitly visible lifetime
methods, direct override edges and referenced member identities. The record
walk includes types reachable through visible fields and bases. It is not a
complete linked-program inventory of instantiated implicit operations or final
overriders. No negative layout result or missing USR is an admissible identity.

`NativeSubobjectAccess` uses existing complete-object allocation tokens and
recursive values. It restricts access to independently identified, disjoint,
aligned storage-bearing atomic fields. `NativeDispatchExecution` selects a
unique dominating override from a supplied class/subobject/phase-specific
inventory and emits a call signal for the existing call machine. The inventory
must be derived independently from the full linked program; virtual calls with
unresolved or ambiguous candidates refuse. `NativeDispatchContracts` composes
normal, exceptional and termination contracts after receiver adjustment.
These models do not yet bind the exported V2 record rows to full C++ semantic
identity, physical representation, member lifetime or virtual dispatch during
construction/destruction. They do not admit unions, bit fields, overlapping
subobjects or independent replacement of a live member.

Special-member rows supplement the layout and member-reference inventory:
`special-member` records the canonical method and owning record USRs,
copy/move/default constructor flags, destructor flag, copy/move assignment
flags, defaulted/deleted flags, and exception specification. Rows can repeat
when a declaration is referenced at multiple cursor sites. They do not assert
that every implicitly invoked special member is exposed by the cursor API.

Metadata V3 includes `call-designator` rows for visible call expressions:
call and designator cursor indices, direct-resolution and pointer-type flags,
referenced declaration identity, canonical function type kind, actual argument
count, calling convention, variadic flag, exception specification, result type
and ordered parameter types. Missing/ambiguous child or argument correspondence
emits `call-designator-unresolved`. A static function-pointer type does not
establish the runtime target or the set of linked targets.

`NativeIndirectCalls` attaches a closed target inventory to call instructions
in the existing scalar machine. The selected ordinal is a formal representation
of a resolved designator, not the numerical value of a C++ pointer. All listed
targets must have identical parameter/result types to the original call
signature. The bound validator compares the complete ordered site/target
inventory to an independently obtained inventory; it rejects omissions and
substitutions. `NativeIndirectCallContracts` proves closure of active and
suspended frames and combines local obligations for every allowed target with
return and exception contracts. `NativeCallControlFlow` derives local and call
edges from executable instructions and relates the existing finite execution
judgment to an explicit event trace. Call and return events denote attempts,
not unconditional successful completion. The exporter does not yet lower raw
C++ function-pointer expressions to the formal ordinal or establish completeness
of the linked inventory; unsupported indirect calls remain refused by the
source candidate lowerer.
