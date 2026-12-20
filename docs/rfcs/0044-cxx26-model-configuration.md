# RFC 0044 — C++26 library model configuration

## Status

Implemented for the Clang 22 source profile. SPEC.md STDOBL-044 defines
the binding and STDOBL-045 through STDOBL-063 define its domain.

## Motivation and scope

Clang 22 compiles C++26 source using either `c++26` or `c++2c`. Refusing
all such units a library configuration prevents the memory profile from
using its existing models. Reusing the C++23 identity would let a summary
cross language modes. A lower bound on `__cplusplus` would also admit
unreviewed later modes.

## Semantics and interoperability

Add exactly the Clang 22 value `202400L` to the table as `c++26`.
Read the unit's own headers and preserve the release and ABI checks of
TCB-LIB-017. Both spellings select the same configuration. The compiler's
interface language field retains its existing `c++2c` spelling and its
distinct GNU dialect. The library component of a resource binding records
the standard, library and major release. A recheck must resolve the exact
component and match the asserted summary with the reviewed catalog.

The scalar, default-policy domain stays fixed. Ownership transfer and
destruction, vector and string invalidation, array and span access, and
iterator validity retain the obligations of Annex Y.44. The model still
requires every precondition, including bounds and nonempty storage, even
when the library diagnoses a violation. See the [WG21 hardening
wording](https://www.open-std.org/Jtc1/sc22/wg21/docs/papers/2025/p3471r4.html).
No summary relies on a handler, a capacity increase, or a particular
implementation of an iterator. Exceptions follow the resolved declaration.
New overloads and facilities need their own coverage before admission.

## Trust and runtime

Conformance of the selected library to each applicable row in this mode
is an additional assumption under TCB-LIB-016 through TCB-LIB-019. Reports
name the configuration. Summaries remain asserted and strict policy
continues to reject reliance on them. The assumption could be removed by
checking the corresponding library implementation. No kernel or calculus
change, new proof rule, syntax, change to erasure or runtime ABI is needed.
Clang still selects the declarations, instantiations and native code.

## Validation and failure modes

Run the resource model, summary, catalog and certificate suites under all
four configurations. Reject adjacent unknown macro values, mismatched
bindings, unsupported ABIs and unmodeled operations. Compare JSON and text
reports for both supported library families. Exercise C++26 contracts,
proofs, module imports, native callers and erased objects in the integration
profile. The build language of the compiler and the default source mode
stay unchanged.
