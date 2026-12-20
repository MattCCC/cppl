# RFC 0043 — Contracts across named module boundaries

## Scope

MODULE-001 through MODULE-003, CONSTRUCT-137 through CONSTRUCT-139,
COVERAGE-074, TUBOUND-003 through TUBOUND-004 and BIND-003 apply.
Keep Clang in charge of ownership, visibility, linkage and ordinary import.
The interface can export a forward declaration followed by a verified
definition at namespace scope, or export the verified definition directly.
For a declaration inside an export block, the bridge uses Clang's indexer
to recover the declarations hidden from the normal cursor visitor. The
same restriction to the physical translation unit applies to both paths.

## Compilation and trust

Build both artifacts from the same source with the same language options.
For the Clang module interface, select `-c -Xclang -emit-module-interface`
and an output named after the module with suffix `.pcm`. Apply this action
only when compiling the erased projection. For the object, select `-c`
and `--cppl-emit-interface=library.cppli`. The latter binds the verified
entry to the native symbol and object as in RFC 0017.

The caller supplies `-fprebuilt-module-path=DIR`, restates the contract
on a legal redeclaration and supplies the verification interface with
`--cppl-import-interface=library.cppli`. For example, an exported declaration
with C++ language linkage attached to the global module can be redeclared
by a client. A declaration attached to a named module can be restated in
its implementation unit. Clang checks that they denote the same entity.

A definition visible through Clang's serialized AST cannot count as a
local proof. The bridge lowers executable definitions from the physical
projection of this unit. An external declaration requires the normal
interface record with matching statement, signature, native symbol and
dependencies. A missing record fails even if the body is visible. The
import and its assumptions remain in the report. Build inputs including
the BMI and verification interface require the usual trusted build
environment. No proof evidence is synthesized from either file.

## Validation

The Annex X matrix compiles and executes both kinds of export through
ordinary importing clients. Its verified client calls the exported
function, proves its precondition and uses the imported postcondition.
The negative cases cover a false postcondition on each side, a missing
module and a missing verification record. No syntax or kernel change.
