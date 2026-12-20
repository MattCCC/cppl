# RFC 0032: Clang Language Interoperability and Mixed-Language Verification

- **Status:** Accepted. See [C++ integration status](../STATUS.md#c-integration-status) for implementation scope and the [acceptance matrix](../evidence/1.2.0.md#rfc-0032-acceptance-matrix) for platform evidence.
- **Author:** Matt Czapliński
- **Target version:** C++L 1.2.0
- **RFC number:** 0032
- **Scope:** Objective-C++ interoperability, native C interfaces, native library distribution with bound evidence, shared headers, and Swift and iOS simulator validation; other Clang language modes reserved for separate proposals
- **Affected documents:** `SPEC.md`, `TRUST.md`, `COMPATIBILITY.md`, `ARCHITECTURE.md`, `STATUS.md`; `GRAMMAR.md` unchanged (CLI-006)
- **Related work:** RFC 0017 (cross-translation-unit verification), RFC 0022 (V1 verified subset), RFC 0031 (memory safety profile, CLI-021 to CLI-023 and CLI-031)

## 1. Summary

C++L should accept Objective-C++ translation units and allow existing C++L verification constructs within supported C++ regions of those units. Ordinary Objective-C and Objective-C++ code must retain its native meaning, ABI and compilation behavior. Proof-only constructs must be erased before native compilation, as in ordinary C++L.

This RFC introduces no source-language syntax, independent proof engine, runtime library or new trusted axiom. It expands the supported compilation environment rather than claiming verification of the entire Objective-C language.

The governing principle is **minimum language extensions, maximum compiler intelligence**.

## 2. Motivation

Apple-platform applications commonly combine Swift, Objective-C and C++ through Objective-C++ bridge files. Requiring developers to extract every verified C++ function into a separate translation unit creates unnecessary integration friction. Clang already understands Objective-C++ syntax and semantics; C++L should leverage that infrastructure while preserving its existing verification boundaries.

The initial feature enables incremental adoption in applications using Foundation, native image processing, camera buffers, numerical libraries and other C++ components exposed through Objective-C interfaces. It must not be marketed as proof of Apple frameworks, ARC correctness or whole-application memory safety.

## 3. Scope and terminology

The words MUST, MUST NOT, SHOULD and MAY describe normative requirements of this proposal.

| Term | Meaning |
| --- | --- |
| Compilation compatibility | Accepting ordinary source and preserving native compiler semantics. |
| Mixed-language verification | Checking supported C++L constructs in a translation unit that also contains ordinary Objective-C constructs. |
| Verified region | A region subject to existing C++L verification rules. |
| Foreign operation | An operation whose semantics are not covered by the active C++L verification model. This includes unsupported Objective-C operations and may include ordinary C++ operations. |
| Native boundary | An interface between checked code and code whose behavior is not established by the current verifier. |
| Effective language mode | The language, dialect, target and relevant semantic options selected by the native compilation invocation. |

### 3.1 Initial delivery

- `.mm` translation units and explicit Clang Objective-C++ language selection.
- Existing C++L constructs in supported C++ declarations and bodies within those units.
- Ordinary Objective-C declarations, methods, messages and ARC code outside checked regions.
- Calls from ordinary Objective-C++ into verified C++ through normal native interfaces, with existing contract and trust limitations.
- Correct native compilation, diagnostics, dependency handling and trust reporting.
- Verified functions with C linkage callable from C, Objective-C and other C foreign-function interfaces (CLI-029).
- Native static and shared libraries, frameworks and DLLs built by the native toolchain, with contract evidence bound to the built implementation (CLI-030).
- Erased headers for native consumers of headers that carry C++L constructs (CLI-032).
- A Swift program calling verified C++L through an Objective-C++ bridge, run on macOS and the iOS simulator (CLI-033).

### 3.2 Non-goals

- Verification of Objective-C method bodies, dynamic dispatch, blocks, ARC ownership or Apple framework implementations.
- New C++L syntax for Objective-C methods, ownership, language selection or foreign calls.
- Full C or Objective-C verification, CUDA/HIP device verification, Swift or Rust compiler integration. Swift and Rust consume verified code through native interfaces (CLI-029, CLI-033), not through C++L.
- A new ABI, runtime contract checker, bridge generator, language server, build system or generalized plugin framework.
- Guaranteeing that an arbitrary Xcode project works without integration changes.

Pure Objective-C `.m` files remain native compiler inputs. A mixed build MAY compile them with the existing native toolchain; this RFC does not require C++L to recognize proof syntax in `.m` files.

## 4. Normative requirements

### 4.1 Language selection and native semantics

**CLI-001 — Native language selection.** The frontend MUST support Objective-C++ inputs selected by `.mm` or explicit native language-mode options, including `-x objective-c++` where the existing driver accepts Clang arguments. Explicit selection MUST take precedence according to native driver semantics. Unsupported input modes MUST be diagnosed rather than silently interpreted as C++.

**CLI-002 — Consistent semantic configuration.** Recognition, preprocessing, AST construction, verification, erasure and native compilation MUST use consistent effective language and target semantics. Differences between verifier and backend invocations that could alter checked meaning MUST be rejected or otherwise soundly accounted for.

**CLI-003 — Native option preservation.** Supported target triples, deployment targets, SDK/sysroot paths, framework and include paths, macro definitions, C++ dialect, Objective-C runtime selection, ARC settings, exception settings, modules and other semantic options MUST retain their native meaning. Unsupported configurations MUST be reported explicitly. No hardcoded Apple SDK path or implicit switch to ARC is permitted.

**CLI-004 — Ordinary source compatibility.** Supported Objective-C++ source without C++L constructs MUST retain the meaning it has under the equivalent native compiler invocation. Ordinary identifiers and Objective-C selectors MUST NOT become reserved merely because they resemble C++L vocabulary. Existing C++L recognition precedence remains authoritative.

**CLI-005 — Shared frontend.** Implementation MUST reuse the existing Clang integration and C++L recognition, AST, obligation and evidence machinery. It MUST NOT add a separate parser or verification pipeline for Objective-C++.

### 4.2 Recognition and proof erasure

**CLI-006 — Existing syntax only.** Existing C++L constructs MUST retain their current grammar and meaning within supported C++ contexts. This RFC introduces no keywords, annotations, contract operators or Objective-C-specific proof forms.

**CLI-007 — Context-sensitive recognition.** Recognition MUST account for Objective-C syntax, including message expressions, selectors, directives, literals, blocks and declarations. Text in comments, strings, macros and ordinary native contexts MUST NOT be incorrectly recognized as proof syntax. Existing restrictions on macro-generated C++L constructs remain applicable.

**CLI-008 — Erasure correctness.** Only recognized proof-only constructs MAY be erased. Objective-C syntax, ARC qualifiers, attributes, native declarations and executable semantics MUST be preserved. Native compilation of erased source MUST retain Objective-C++ mode even when temporary filenames or standard input would otherwise select another mode.

**CLI-009 — Source identity.** Diagnostics and available source mappings MUST refer to original source locations, including mixed-language files and headers. Erasure MUST NOT make a failed verification appear to originate solely in generated source.

**CLI-010 — Native artifacts.** Generated artifacts MUST retain the native ABI and linkage, including Objective-C metadata, C++ mangling, target-dependent layout and native exception/cleanup behavior. No C++L runtime dependency or mandatory runtime proof instrumentation may be introduced by this feature.

### 4.3 Verification and trust boundaries

**CLI-011 — Existing checked subset.** Supported C++ functions in Objective-C++ translation units MUST receive the same obligations and assurance rules as equivalent C++ functions in ordinary C++ translation units, subject to effective language-mode semantics. Compilation compatibility MUST NOT imply expanded verified semantics.

**CLI-012 — Fail closed.** Any unsupported operation with a potentially relevant effect in a checked region MUST be rejected or handled through an existing, explicitly permitted trust boundary. Unsupported AST nodes MUST NOT be skipped, treated as effect-free or replaced with unconstrained success.

**CLI-013 — Native calls into checked code.** Calls from unchecked Objective-C++ code into verified C++ MUST NOT be represented as checked satisfaction of preconditions. Function-level guarantees remain conditional on their established assumptions. This RFC does not introduce mandatory runtime contract checks.

**CLI-014 — Calls out of checked code.** Native calls from checked code MUST follow existing call-summary, contract and trust rules. Where a call has unsupported semantics, an existing explicit unsafe or trusted mechanism MAY be used only where current rules permit it. An annotation alone MUST NOT turn unverified behavior into a checked theorem.

**CLI-015 — Effects at boundaries.** Unchecked operations MUST conservatively invalidate or weaken affected facts according to existing effect and resource rules. The analysis MUST account for possible mutation, escape, reentrancy, lifetime changes and exceptional control flow, or reject the operation when those effects cannot be soundly represented. Leaving an unsafe region MUST NOT automatically restore prior capabilities.

**CLI-016 — Objective-C dispatch.** Message sends, dynamically resolved methods, forwarding, swizzling and callbacks MUST NOT be interpreted as ordinary statically resolved C++ calls without a sound model. Objective-C method bodies are outside the initial checked subset.

**CLI-017 — Implicit operations.** Verification MUST consider implicit ARC retain/release operations, destructor calls, block captures, conversions and other compiler-generated effects when relevant. A region containing unsupported implicit effects MUST NOT be classified as fully checked simply because it contains no explicit Objective-C message send.

**CLI-018 — Exceptions and cleanup.** Objective-C exceptions, C++ exceptions, ARC cleanup and autorelease behavior MUST retain native semantics. Checked code MUST reject unsupported exceptional paths or account for them soundly through existing rules; normal-return evidence MUST NOT be extended to exceptional paths without justification.

**CLI-019 — Trust reports.** Existing trust reporting MUST distinguish checked C++L regions from unchecked native Objective-C++ code, identify relevant boundary dependencies and preserve existing distinctions between established and assumed claims. Reports MUST NOT imply that an entire translation unit or program is verified merely because one function is checked.

**CLI-020 — Evidence identity.** Cached verification results, certificates or summaries MUST NOT be reused across incompatible language modes or semantic configurations. Existing evidence identity and linking mechanisms MUST account for relevant mode, target, type layout, ARC/runtime and dependency differences; a second certificate format MUST NOT be introduced solely for Objective-C++.

### 4.4 Memory safety profile integration

**CLI-021 — Shared resource model.** When the proposed memory safety profiles are implemented, Objective-C++ support MUST reuse their authoritative storage, lifetime and capability model. This RFC does not independently introduce ownership syntax or memory propositions.

**CLI-022 — Profile coverage.** The compiler MUST NOT silently exempt Objective-C methods or other native regions from an enabled memory safety profile. Until their semantics are supported, a profile invocation covering those regions MUST reject them or require an existing explicitly permitted and reported unsafe boundary. Strict mode MUST reject unchecked memory-safety dependencies according to the memory safety RFC. If an existing boundary cannot express the necessary scope, the input MUST be rejected rather than inventing new syntax under this RFC.

**CLI-023 — ARC is not proof.** ARC qualifiers and native ownership operations MUST NOT automatically establish C++L `owns`, `alive`, `borrows`, `readable` or `writable` claims. Any future integration requires checked rules for their precise semantics, including bridging, zeroing weak references and runtime-dependent lifetime effects.

### 4.5 Tooling and compatibility

**CLI-024 — Existing tooling.** Applicable compiler, formatter and language-server functionality MUST use the same recognition and language-mode decisions. Unsupported editor features MAY be documented as such, but MUST NOT report misleading verification success or corrupt ordinary Objective-C syntax.

**CLI-025 — Build integration.** The initial release MUST document one reproducible mixed-language build using the existing C++L invocation and native compiler options. CMake/Xcode integration examples SHOULD be supplied where validated. Native dependency generation and linking MUST work for the supported configuration.

**CLI-026 — Platform evidence.** The initial release MUST include portable frontend/negative fixtures and a real macOS native compilation and execution test with an available Apple SDK. Linux parsing or syntax-only checks MUST NOT be presented as evidence of Apple ABI or runtime compatibility. iOS support MUST be described as validated only after an appropriate iOS SDK build and integration test.

**CLI-027 — No regression.** Existing C++ language support, proof erasure, soundness gates, trust reporting and compatibility fixtures MUST remain intact. Performance measurements MUST compare equivalent inputs and distinguish native compilation from verification cost.

**CLI-028 — Accurate publication.** Documentation and release notes MUST state the supported language modes, checked subset, validated targets and known limitations. Experimental support MUST NOT be described as full Objective-C verification or whole-program memory safety.

### 4.6 Native interfaces and distribution

**CLI-029 — Native C interfaces.** A verified function declared with C language linkage in a supported C++ or Objective-C++ unit MUST keep its unmangled symbol, visibility, calling convention and the layout of its parameter and result types exactly as the native compiler gives them, so that C, Objective-C and any language with a C foreign-function interface can call it without C++L installed. Its contract is checked at its definition. A call from such a consumer is an unchecked caller under CLI-013. Erasure MUST NOT change the symbol table, type layout or visibility of any declaration.

**CLI-030 — Native libraries and bound evidence.** Objects compiled by C++L MUST be ordinary native objects that the native toolchain archives or links, unchanged, into static libraries, shared libraries, macOS dynamic libraries, frameworks, XCFrameworks and Windows DLLs, on every platform profile the release advertises. C++L implements no packaging of its own and requires no C++L runtime. A library's contract evidence MUST be bound to the implementation it describes: each exported interface record MUST identify, by digest, the object that defines its symbol, and a library's interface MUST identify, by digest, the built library and each object it was built from. A consumer MUST NOT rely on a record unless validation establishes that the library or object actually linked is the one the record identifies and that it defines the record's symbol. A record whose binding is missing, stale or unchecked MUST be refused. A binary, a symbol name or a header alone is not evidence. Binding checked at build time does not cover a library substituted at load time; the trust report MUST state that the loaded implementation is assumed to be the bound one (`SPEC.md` Annex L.5).

**CLI-031 — One trust policy.** This RFC adds no trust rule of its own for any language. Trust classification, boundaries and evidence identity for Objective-C++ units, C interfaces and native libraries are those of `SPEC.md` and `TRUST.md`, and RFC 0031 governs them exactly as it governs C++ units: independent evidence checking (MSP-048), compilation-domain and linked-domain closure (MSP-041, MSP-042), binding to the actual native implementation (MSP-043), classification of library and foreign models (MSP-053), strict rejection of unresolved dependencies (MSP-044), invalidation after unchecked execution (MSP-026, MSP-054) and the sequential execution restriction (MSP-032). An Objective-C callback, block or message send reachable from checked code is unchecked execution: checked code MUST NOT assume it free of interference with checked state, nor rely on any fact it could invalidate.

**CLI-032 — Shared headers.** A header shared between C++L and native consumers MUST be usable by them unchanged where it carries no C++L construct. For a header that carries C++L constructs, C++L MUST emit on request an erased header: the same declarations, linkage, macros, conditional structure and includes, no C++L construct, accepted by native C, Objective-C, C++ and Objective-C++ compilers and by binding generators, and identical for identical input and configuration. The contracts the original declares remain available to C++L consumers through bound interface evidence (CLI-030), never through the erased header. Evidence checked for a header under one language mode or configuration MUST NOT be reused under another (CLI-020).

**CLI-033 — Native iOS and Swift validation.** The release MUST include a test in which a Swift program calls verified C++L functions through an Objective-C++ bridge that C++L compiles, including a function with C linkage (CLI-029) declared in a shared header (CLI-032). The test is built and run on macOS, and built, linked and run on the iOS simulator, and its results are compared with native compilation of the same sources. A configuration the test cannot run is reported as skipped, never as passed.

## 5. Illustrative source

The following example uses existing C++L syntax; it illustrates intended support, not a claim that the current compiler already accepts `.mm` files.

```cpp
#import <Foundation/Foundation.h>

verified int clamp(int value, int maximum)
    expects (maximum >= 0)
    ensures (result >= 0 && result <= maximum)
{
    if (value < 0)
        return 0;
    if (value > maximum)
        return maximum;
    return value;
}

@interface Calculator : NSObject
- (int)calculate:(int)value;
@end

@implementation Calculator
- (int)calculate:(int)value {
    return clamp(value, 100);
}
@end
```

The verifier checks `clamp`. The Objective-C method is ordinary native code; the call from it is not itself a checked proof of the precondition. Native compilation must preserve the class and method behavior. The proof-only portions of `clamp` are erased without altering its executable body.

### 5.1 Unsupported operation in checked code

```cpp
#import <Foundation/Foundation.h>

verified int inspect(NSNumber* number)
    ensures (result >= 0)
{
    return [number intValue];
}
```

This must not be accepted as fully verified under the initial proposal. The message send and any relevant implicit effects lack a checked model; additionally, the claimed result property need not hold. A native compiler accepting the code is not evidence that the C++L obligation is discharged.

### 5.2 Ordinary Objective-C remains ordinary

```objc
@interface Vocabulary : NSObject
- (void)proof;
- (void)verified;
- (void)unsafe;
@end
```

These selectors must not be erased, reserved or mistaken for C++L constructs.

## 6. Implementation strategy

### 6.1 Audit before adding mechanisms

Inspect the current driver, language selection, preprocessing, recognition, Clang invocation, AST extraction, erasure, diagnostics, trust reporting and evidence identity. Record where C++ mode is assumed. Reuse existing abstractions and repair hardcoded assumptions at their authoritative source. Do not duplicate the frontend or create speculative multi-language interfaces.

### 6.2 Parallel workstreams

| Workstream | Deliverable |
| --- | --- |
| A: Driver and language modes | `.mm` / explicit mode selection, option preservation and native artifact production. |
| B: Recognition and erasure | Objective-C lexical/context compatibility, header handling and correct source mapping. |
| C: Verification boundaries | Unsupported AST and implicit-effect rejection, trust reporting and evidence identity. |
| D: Integration and fixtures | Portable tests, native macOS build/run, documentation and regression measurements. |
| E: Native interfaces and distribution | C-linkage fixtures, library evidence binding and link validation, erased headers, Swift and iOS simulator tests. |

Workstreams may proceed concurrently once shared interface assumptions are agreed. The final integration gate is mandatory; passing one workstream does not authorize publication of the feature.

## 7. Acceptance matrix

| Test | Required outcome |
| --- | --- |
| Ordinary `.mm` with classes, selectors and messages | Native behavior preserved. |
| `.mm` with supported verified C++ function | Checked and erased correctly. |
| False postcondition in `.mm` | Rejected by the same verification rules as C++. |
| Objective-C selectors named `proof`, `verified`, `unsafe` | Preserved. |
| Strings/comments containing C++L tokens | Preserved. |
| Explicit `-x objective-c++` with a nonstandard filename | Effective mode honored. |
| ARC enabled and disabled in supported configurations | Native semantics and invocation preserved. |
| Unsupported message send in a checked function | Rejected or explicitly classified according to permitted existing trust rules. |
| ARC-qualified local or implicit lifetime effect in a checked region | Soundly modeled or rejected; never silently ignored. |
| Unchecked caller violating a verified function precondition | No checked caller guarantee asserted. |
| Foreign callback mutating or invalidating storage | Effects conservatively handled or operation rejected. |
| Objective-C/C++ exceptional cleanup | Native behavior preserved; unsupported checked paths rejected. |
| Framework headers, macros and shared C++ headers | Correct recognition, native compilation and dependencies. |
| Changed target, mode or ARC configuration | Incompatible verification evidence not reused. |
| Memory-safe profile over unsupported native code, once implemented | Fail closed according to selected profile. |
| Mixed `.cpp`, `.mm` and native `.m` build | Correct native linking with documented toolchain. |
| macOS SDK compile/link/run | Pass on a documented supported target. |
| Verified `extern "C"` function in `.cpp` and `.mm`, called from C and Objective-C | Symbol, visibility and layout identical to native compilation; contract checked at the definition. |
| Static library, shared library, framework and DLL built from C++L objects | Built by the native toolchain; a consumer relies on a contract only through evidence bound to the library it links. |
| Interface record for a different, rebuilt or missing object or library | Refused; nothing reused. |
| Header with C++L constructs consumed by a C compiler | Erased header accepted; declarations, linkage and macros preserved. |
| Swift caller through an Objective-C++ bridge, on macOS and the iOS simulator | Built, run and matching native compilation; skipped configurations reported as skipped. |
| Existing C++ regression suite | Pass without weakened assurance. |

Tests should include malformed source, nested Objective-C constructs, blocks, autorelease pools, ARC-qualified aggregates and native exceptions. Native behavior should be compared against equivalent ordinary Clang inputs. Platform-specific tests should clearly report skipped configurations rather than counting them as passes.

## 8. Formal assurance

This RFC does not require changing the logical kernel or introducing Objective-C axioms. The implementation must preserve existing proof-checking guarantees and ensure that frontend changes cannot discharge obligations merely by changing language mode.

Where existing formal models do not cover Objective-C-specific operations, rejection or an already permitted explicit trust boundary is the required behavior. Any later addition of checked Objective-C operations must provide precise semantic rules, appropriate soundness arguments and adversarial tests under a separate reviewed extension. Coq-backed resource reasoning remains governed by the memory safety RFC.

## 9. Future language compatibility

| Candidate | Potential extension | Not included here |
| --- | --- | --- |
| C | Native C inputs and proof contracts for a supported C subset | C memory, integer and object-model verification |
| Objective-C | Direct verification of supported Objective-C methods | Dispatch, ARC and runtime modeling |
| CUDA C++ / HIP C++ | Host-side compatibility followed by checked device subsets | GPU address spaces, synchronization and device execution proofs |
| Swift / Rust | Consumption through C interfaces and Objective-C++ bridges is in this RFC (CLI-029, CLI-033) | Verification of Swift or Rust source |

The driver should represent effective language mode without hardcoding C++ everywhere, but no speculative frontend framework or additional language implementation is required. Each candidate needs its own scope, semantics and acceptance gates.

## 10. Alternatives considered

- **Keep all verified code in separate `.cpp` files:** viable today where native interfaces permit it, but increases integration friction and prevents direct mixed-file adoption.
- **Introduce Objective-C-specific proof syntax now:** rejected; unnecessary for the initial use case and expands grammar prematurely.
- **Implement full Objective-C verification immediately:** rejected for this RFC; dynamic dispatch, ARC and implicit lifetime semantics substantially expand the trusted semantic surface.
- **Treat all Objective-C constructs as harmless in verified regions:** rejected as unsound.
- **Build a generic multi-language verification framework first:** rejected; extend the existing architecture only where concrete interoperability requires it.

## 11. Release gates and open decisions

The initial feature is complete only when CLI-001 through CLI-033 applicable to the initial delivery are satisfied, the acceptance matrix passes for the supported configuration, and documentation accurately describes coverage. Requirements conditional on the future memory safety profiles become binding when those profiles are integrated; they are not claims of current support.

The exact driver spelling beyond native language selection, supported SDK/toolchain versions, first validated target architectures and build integration details must be established through repository inspection and executable tests. C++L 1.2.0 is held until this RFC's requirements for the initial delivery are met. iOS simulator validation is required by CLI-033; broader Objective-C verification is not implied by it.

## 12. References

- [Clang compiler user manual](https://clang.llvm.org/docs/UsersManual.html)
- [Clang command-line reference](https://clang.llvm.org/docs/ClangCommandLineReference.html)
- [Clang Objective-C Automatic Reference Counting specification](https://clang.llvm.org/docs/AutomaticReferenceCounting.html)
- [Clang language extensions](https://clang.llvm.org/docs/LanguageExtensions.html)
- [Apple Xcode build settings reference](https://developer.apple.com/documentation/xcode/build-settings-reference)

## 13. Proposed decision

Accept Objective-C++ as an additional supported C++L compilation environment, with checked C++ regions and explicit native trust boundaries. Preserve the existing grammar, proof engine, resource architecture and native ABI. Extend support incrementally only when the corresponding semantics and assurance can be established.
