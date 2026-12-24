# Clang integration and C++ constructs

[Implementation status](../STATUS.md#c-integration-status)

## Contextual words and names

In the ordinary C++ path the driver leaves compilation to Clang. A type
named `verified`, `pure` or `unsafe` can precede a declarator with repeated
GNU attributes or an assembler label. A declaration using a type named
`ghost` can have C linkage. The recognizer resolves ordinary uses of
`ghost` before checking prefixes on declarations it would erase. A C++
specifier, attribute or template header on an erased declaration is refused
so it cannot attach to the next declaration. See `conformance_words_as_cpp`,
`conformance_target_standard_isolation` and `negative_linkage_specification`
(CXX-001 to CXX-004, WORD-015, WORD-018, FFI-011).

A Law states one `proves` conclusion after any number of `expects` premises,
which conjoin in source order (CONTRACT-024).
`ensures` is invalid here (LAW-001, `GRAMMAR.md` 3). Compilation discards a
malformed declaration together with its proof body, including a malformed
`trusted law`. The next valid declaration keeps its own proof
(`unit_recognizer_test`, `e2e_applied_laws`, `e2e_class_laws`).

## Semantic bridge

The bridge records Clang's declaration identities, chosen overloads,
specializations, conversions, layouts, locations and control flow for
the verified subset. The selected driver's release must agree with the
loaded libclang before verification can consult the proof cache. The
driver's effective target and language mode still apply independently.
`negative_analysis_target` checks a release mismatch after successful
reuse, a missing release, a different effective target and configuration
files. `conformance_target_standard_isolation`, `e2e_character_types`,
`e2e_verified_templates` and `unit_abi_snapshot_test` cover target,
instantiation and layout differences (CXXTYPE-001, ARITH-014,
ARCH-CLANG-001 to ARCH-CLANG-004). The translation remains trusted.

For supported declarations, refinement indices, proof arguments and
contracts leave the native signature and object layout unchanged.
The driver compares exported verified definitions with a second
Clang parse of the erased bytes before publishing their contracts.
`unit_abi_snapshot_test` distinguishes layouts behind direct pointers
and references even with the same size, alignment and symbol. C clients
link to C-linkage definitions using ordinary declarations and erased
headers in `e2e_abi_equivalence` and `e2e_erased_headers`. An external
declaration alone supplies no verified contract (ABI-001 to ABI-005,
TCB-ABI-001). The tested targets and execution coverage are recorded
under [Proof erasure](../STATUS.md#proof-erasure-status).

Native interoperability covers the ordinary Clang ABI with matching
target and standard library settings. `e2e_native_interop` links a C17
caller, a C++L unit and a separately built native archive containing C
and C++ objects. A vector returned by the library crosses the C++ ABI.
The verified length query uses the public library model. The program and
its projection compiled separately by Clang run in C++17, C++20, C++23 and C++26
with the default library and with `-stdlib=libc++`. The two sides of each
link use the same library. Cross-library ABI compatibility is untested.

Source mapping follows Clang's presumed file and line. The lexer decodes
the preprocessor's byte escapes once and the analysis projection restores
the same path in a single directive. Written columns are recovered where
the source still spells the tokens. Macro expansions and the runtime
program use preprocessed columns. Physical offsets identify declarations
even when their displayed positions coincide. An offset names a declaration
only in the unit's own text: a declaration of a header imported as a module
has none there, so it is never read as the declaration the unit marks at the
same offset (REFINEOBL-001, MODULE-001; `e2e_imported_offsets`,
`negative_imported_offsets`, `unit_imported_offsets_test`). `unit_lexer_test`,
`unit_projection_test`, `e2e_erasure_source_mapping` and
`e2e_erasure_positions` check include flags, repeated locations, UTF-8,
escaped names, diagnostics, debug information and executable observations
(ERASE-017, ERASE-018).

For the supported declarations Clang resolves names, dependent calls,
overloads and specializations. A concept named `verified` or `pure`
can constrain a placeholder, including in an imported declaration. An
arrow inside a compound requirement stays in the constraint. A constraint
supplies no proof evidence, and a function with an explicit C++L contract
still owes it. `conformance_ordinary_cpp` checks argument-dependent lookup,
specialization, constrained overloads, constant evaluation and a failed
constraint alongside a failed contract. `e2e_verified_templates` checks
each instantiated contract, including an instantiation where it fails.
`constexpr` follows Clang in the selected mode. A call in a specification
still needs its formal interpretation.

## C++ language modes

The [language modes](../STATUS.md#c-standard-compatibility) cover ordinary
C++ interoperability on Linux x86-64 with Clang 22 (CXX-001 to CXX-004).
[`conformance_standard_modes`](../../tests/conformance/standard_modes.sh)
compiles the [same client and provider](../../tests/fixtures/standard_modes)
under `c++98`, `c++03`, `c++11`, `c++14`, `c++17`, `c++20`, `c++23` and
`c++26`. It checks `__cplusplus`, contextual identifiers, template
lookup, an overloaded callback, a returned aggregate and an exception
caught across the object boundary. Both directions of the native link
must run. On Linux the objects must match Clang's byte for byte, including
the provider rebuilt from the erased projection.

Each mode proves a scalar contract and a reflexive proposition. The
contract must import in the matching mode. A different effective standard
or GNU dialect, a keyword used as a proof name and a false postcondition
must all fail. C++98 and C++03 allow `nullptr` as a name. C++11 and C++14
exercise variadic templates and generic lambdas respectively. Clang 22's
C++26 mode checks pack indexing. Later standards need their own evidence.

`conformance_ordinary_cpp` also checks aligned aggregates and `noexcept`
callbacks in C++17/20/23/26, constrained overloads from C++20 and both arms
of `if consteval` in C++23 and C++26. `conformance_words_as_cpp` imports a native
module declaring C++L words and concepts in C++20, C++23 and C++26.
See also `conformance_target_standard_isolation` and `e2e_abi_equivalence`.
In C++20, C++23 and C++26, `e2e_named_modules` imports a module-owned
function into its implementation unit and an exported `extern "C++"`
function into a different named module. Both consumers state a matching
contract. The latter also restates two Laws and the three trusted
assumptions of their proofs. Evidence is rechecked and the report names
the local assumptions, including the transitive dependency through a
proof. A missing assumption, changed precondition, false caller or missing
verification record prevents object emission. A native importer runs the
linked program (MODULE-002, TUBOUND-004). Other targets, standard libraries
and ABI guarantees have separate status.

## Templates and constraints

A contract may name types a template supplies, including dependent names
spelled through one, because each clause is projected under the header its
declaration stands under. A contract on a template itself is parameterized by
the template's own parameters and means what it means after substitution, so it
is checked per specialization (`SPEC.md` 42 TEMPLATE-001).

Clang performs the substitution and selects the specialization; what is checked
is each specialization it produced. A specialization is reached from the uses
that instantiated it, because an implicit instantiation is not a declaration of
the translation unit. Each carries its own instantiated contract: the clause
probes are declared under the same header, and the body names them at its own
template arguments, so C++ instantiates a function's contract alongside the
function at exactly the arguments Clang substituted. A non-type parameter inside
a clause is the value the specialization was instantiated at, read back from
Clang rather than substituted here.

Proof identity separates the specializations structurally rather than by a rule
of its own: obligations are keyed by the name the bridge gives each declaration,
which is Clang's USR while one declaration of the unit carries it. A USR embeds
the template arguments and so distinguishes `f<4>` from `f<5>`. It does not
tell every declaration apart: Clang prints two closure types of one scope alike,
and two local classes of one name in one inline function, and leaves out an
`enable_if` attribute and a trailing requires-clause that tell two overloads
apart. Each further declaration that carries a USR is named by the USR and the
symbol it is linked as, so evidence for one specialization or overload cannot
discharge another (TEMPLATE-003, DECLCOVER-016; `e2e_declaration_names`,
`negative_declaration_names`). A contract that is true at one argument and
false at another
fails only where it is false. A template nothing instantiates has no
specialization to check, so it is refused rather than reported as verified: an
uninstantiated contract states nothing this unit discharged.

A C++ constraint remains a C++ constraint. It controls which specialization
Clang selects and never becomes a formal premise (TEMPLATE-002).

An explicit specialization is one concrete function, not an instantiation of
the primary. It states its own contract at its own declaration, so it is
checked directly: its arguments are already fixed, its contract probes are
ordinary functions rather than templates, and nothing has to be instantiated to
reach them. The primary's proof never covers it, so a specialization that
replaces the body with one its contract does not describe is refused by name,
with the goal stated at its own arguments (TEMPLATE-003).

The bridge tells a specialization the program writes from one Clang
instantiates by where it stands and by the declaration walk having met it,
never by its template arguments: libclang reports an integral argument by its
value without its type, so `width<2>` and `width<'\2'>` carry one list. A
written specialization is never collected as an instantiation of its template,
whether an expression names it or only an instantiated body does. One that is
not marked `verified` states no contract: it is an ordinary function, and a
verified function that calls it is refused as one calling any other that
states none (DECLCOVER-027). `e2e_specialization_arguments`,
`negative_specialization_arguments` and `unit_specialization_kinds_test`
check both kinds, and two specializations whose arguments libclang reports
alike, each against its own contract.

An explicit instantiation, `template unsigned f<4u>(unsigned);`, instantiates
the body in this unit, so the specialization it names is checked here, whether
its arguments are written or deduced from the declared type, as in
`template int g(int);`, and whether the name is in parentheses, is overloaded or
names a member function template. The body is found by the contract it names, as
every instantiated body is. libclang exposes no cursor for the instantiation,
so where it names a function outside a class with template arguments, the
projector emits a reference to the specialization, of the declared type, into
the analysis text alone, and a refinement among those arguments is refused where
it is written (STDMODEL-020). The runtime text keeps the instantiation the
author wrote, and the reference reaches no object file. The arguments written
for a member function template are not read, since its name may have no access
where the reference stands: a refinement among them is not refused, and the body
is verified at its base type. A reference by a qualified name does not state the
declared type, whose names C++ looks up in the scope of that name. So
`template int n::g<int>(int);` is refused where two templates `n::g` leave open
which one is meant; written inside the namespace, or without its arguments, it
is accepted. Each instantiation is its own specialization: a contract true at
one argument and false at another is refused whichever order they are written in.
`extern template` is an instantiation declaration rather than a definition, so
it instantiates nothing here and is still reported as uninstantiated
(TEMPLATE-001). `negative_bracketed_declarators` checks these forms.

A variadic template is checked the same way, at each pack it is instantiated
at (`SPEC.md` G.9). The body names its probes with each pack expanded,
`&ensures_1<Values...>`, so C++ instantiates the contract at exactly the pack
the function was. libclang reports that an argument is a pack and nothing of
its elements, so a specialization is paired with its probes by the argument
list Clang prints for it; a list that cannot be read pairs nothing, and the
contract is refused as not resolved rather than read for another
specialization. What is verified is what Clang expanded. A fold is the nested
operations with C++ grouping, `(... - v)` being `(v0 - v1) - v2`, and an empty
pack leaves the initial value, `true` for `&&`, `false` for `||` and `void()`
for a comma (G.10 TEMPLATE-004); each expanded operation owes its own
obligations, so a signed fold owes each addition and a fold of shifts each
count. A comma fold is a sequence of statements, or, where its value is used,
yields its last operand. An expansion in call arguments or a braced list is one
argument or element per element of the pack, each owing what the callee or the
element owes, and in a contract one argument per element of a `pure` call.
`sizeof...` is the pack's length. A fold that is the whole condition of an `if`,
which Clang instantiates without the fold's parentheses, is read as that
condition. An element of an expanded parameter pack is named as C++26 indexes a
pack, `values...[1]`, in diagnostics and counterexamples
(`e2e_fold_expressions`, `negative_fold_expressions`; RFC 0022 rows
CONSTRUCT-079 and CONSTRUCT-081). This is part of
`cppl-verification-12`. C++26 pack indexing, `values...[0]`, is refused.
A verified member template or member of a class template is checked for
each instantiated specialization. Abbreviated parameters can be constrained,
including by an earlier parameter. A declaration and definition can stand
apart (`template_members.cpp`, `abbreviated_templates.cpp`,
`abbreviated_definitions.cpp` and their refused twins).

Contract checking per instantiated function template is `IMPLEMENTED`
(TEMPLATE-001 to TEMPLATE-004). `e2e_verified_templates`, the positive and
negative `fold_expressions` and `cross_tu` suites and the generic lambda
cases in `lambda_initializers.cpp` check independent instantiations. In
particular, a safe unsigned specialization cannot justify a signed
addition in another specialization. An explicit specialization declared
with its own contract crosses translation units through a verification interface
like any function (TUBOUND-004); `f<4>`'s record never serves `f<5>`, even when
the two state the same contract. A specialization of a template a unit only
declares is not instantiated there, so its contract cannot be stated to compare
with a record, and it is refused rather than guessed.

## Lambda expressions

Lambda support in verified bodies is `PARTIAL` (`SPEC.md` B.23 EXPR-029, F.13,
COVERAGE-071, COVERAGE-072, CONSTRUCT-078; `TRUST.md` "Lambdas, as
implemented"). A call of a lambda is a member call whose callee, the lambda's
body, carries no contract, so the body is verified where each call stands, as
Clang resolved the call: for a generic lambda, the specialization that call
runs, variadic ones included. Its arguments are evaluated where the caller
stands, a default argument as if written there; a parameter by value holds its
argument and one by reference binds the place its argument names; a refined
parameter is owed where the call binds it and a refined result where the body
returns it; and every operation and call of the body owes there what it owes
anywhere. A copy the lambda captures, explicitly, by `[=]` or by an
init-capture, holds the value where the closure is created, and no later write
or alias reaches it; a capture by reference is the caller's own storage, so the
body's writes are the caller's and owe what any write owes, the refinement of a
refined local among them; `this`, captured, is the caller's implicit object.
What a called body writes is carried by any loop around the call, including a
call in the loop's condition or increment, and a call in an expression writes,
for the expression's sequencing, every local its body names by reference. A
lambda is followed where the body creates it as a local, `const` or not, and
calls or locally copies it, or calls it where it is written. Modeled class values can
be copied into the closure, passed and returned. `[*this]` copies the
receiver, `[&r = x]` binds the original storage and a captured pack gives
one capture per element. A loop owes its invariants and measure anew at
each call. A return inside a loop or switch exits the lambda. A closure
cannot escape, be named in unsafe code or be called recursively.
Immediate init-captures are `IMPLEMENTED` for the same value and reference
initializers supported on a local closure. The expression walk includes
their reads where the closure is created. Mutable lambdas without captured
copies are `IMPLEMENTED`, including generic call operators and repeated
calls through a reference capture. The two `lambda_initializers.cpp`
fixtures check aliases, a refined destination, a loop and an unordered
sibling write in C++17, C++20, C++23 and C++26.

Private state of mutable local and immediately invoked lambdas is
`IMPLEMENTED` for modeled captures. Successive calls share their copies,
including calls of different generic specializations. Distinct closures
have distinct state. A loop carries the places a call can change.
`lambda_state.cpp` and its negative twin check these cases, orders of
evaluation, overflow and the distinction between the source and its copy.

Direct nonvolatile lvalue references to local closures share the owner's
captures through alias chains. Named calls of `operator()` use the resolved
receiver and explicit arguments. `e2e_verified_observations` distinguishes
writes through an alias from writes to a copied closure, checks a generic
specialization, and rejects an escaping alias and a stale result.

Direct local closure copying is `IMPLEMENTED` for references, scalars and
objects copied memberwise with tracked scalar leaves (EXPR-029,
CONSTRUCT-078). Each copy starts with the current values of the source
and retains its reference bindings. Both `lambda_copies.cpp` fixtures
cover generic operators, mutable counters, nested records, `[*this]`,
refined writes and chains of local copies. Copies into static storage
and copies requiring user-defined copy operations remain unsupported.

C++23 static lambda calls in operator notation are `IMPLEMENTED` for
local and immediately invoked lambdas (CLASS-012, CLASS-015). The two
`lambda_static.cpp` fixtures exercise zero arguments, generic operators,
reference writes and a signed overflow.

Short-circuit calls and conditional arms are `IMPLEMENTED` for direct
lambda calls in nested `&&`, `||` and `?:` expressions that supply a scalar
initializer, assignment value, returned value or Boolean `if` condition
(EXPR-015, EXPR-029). Built-in negation preserves the call's effects.
Each selector runs once. Only the selected operand incurs its calls and
their obligations. The positive and negative `lambda_choices.cpp` and
`lambda_routes.cpp` fixtures check guarded division, private state, writes
through references and a selector that changes the caller's state.

Other refusals include a capture with unmodeled effects, a body with
`goto`, `throw`, `try`, inline assembly, ghost or unsafe code, a C variadic
call operator, a conditional call nested beside other operands, a selection
with further effects in an arm or its arguments, or a call whose body calls a function
or reaches storage through a pointer or `this` beside anything else of its
expression that may reach storage; a call while a local whose destructor the
body runs is alive, or of a body that declares one; a lambda in a clause or in
a `pure` function's definition, a closure a parameter holds,
a copy of a variable not yet assigned, and the
standard library's algorithms and `std::function`. `e2e_lambdas` proves the
accepted forms at C++17, C++20, C++23 and C++26 and runs the program and its erased
text, and `negative_lambdas` refuses each false claim at its line and each
unmodeled form by name. `e2e_lambda_statements`, `e2e_lambda_objects`
and `e2e_lambda_captures` check control flow, object values and captures.
A lambda spelled to resemble the text a capability probe is projected to grants
no capability either, because a capability comes from the recognized
`readable`/`writable` form and never from what the projection happens to emit.

## Overloaded operators

A subscript `o[i]`, a call `o(x)` and a conversion of `o` to an integer, `bool`
or an enumeration -- implicit, written as a cast, or the condition of an `if` --
that Clang resolves to a verified member function of the program's own class is
verified as that member function called on `o` (CONSTRUCT-056, CONSTRUCT-061,
CONSTRUCT-063; `TRUST.md` TCB-OPERATOR-001). The operator call's first argument
is the implicit object and the rest are the function's own arguments, and from
there the call takes the path a named member call takes: the callee's contract
composed at the call, its default arguments, the object's members as the
arguments of its implicit object, and what it may write of the object left at
the post-state its contract states. A conversion function is a verified member
function whose `result` is a value of the type it converts to, whichever of
`explicit` and `verified` is written first (WORD-015). Refused by name: any
other overloaded operator; an operator of a library type the model lacks
(STDMODEL-001); a lambda's call operator other than where a verified body
creates the lambda and calls it (CONSTRUCT-078), and `std::function`
(STDOBL-027); a subscript or call operator returning a reference
(CONTRACTCOMP-012); a conversion to any other type, a virtual conversion
function and a deduced one; a call through an operator that writes its object
inside a larger expression; and an object that is a temporary, other than one a
verified constructor makes. `e2e_operator_calls` proves the accepted forms at C++17,
C++20, C++23 and C++26 and runs the program and its erased text against each other,
and `negative_operator_calls` refuses each false claim and each unmodeled form.

## Runtime type information

The verified subset supports direct comparisons of `typeid` for named
classes, aliases, by-value parameters and their direct polymorphic base
views. A pointer `dynamic_cast` compared with `nullptr` can observe a
typed null or a known complete parameter through unique public bases.
The bridge checks Clang's canonical declarations, the built-in address
operation and the base hierarchy. A failed cast gives a null result.
Neither outcome grants permission to access memory (TCB-OBJ-015).

`e2e_verified_observations` follows a chain of public cast views to a live
complete parameter. It checks successful reference and pointer casts,
Boolean tests of a pointer result, cv-qualified reference type-ids and
unevaluated nonpolymorphic dereferences. It rejects a null polymorphic
operand, an unknown dynamic type and a throwing reference cast.

In C++17, C++20, C++23 and C++26, `e2e_rtti` links a separately compiled native
caller with the checked code and with an optimized build of the erased
projection. It tests success, failure, cross-casts, casts to `void*`,
typed nulls and type identity. The caller also exercises `std::bad_cast`,
`std::bad_typeid` and an unevaluated operand in ordinary C++. The checked
tests reject wrong contracts, inaccessible bases, unknown origins, a
pointer type-id mistaken for a class name and RTTI disabled by Clang.
`negative_objective_cpp_interfaces` rejects reuse across different RTTI
modes in both directions for C++ and Objective-C++. It also varies C++
exceptions independently, including reversed flag order. Matching modes
accept the same contract. `negative_cross_tu` rejects interfaces from
before either distinction even when the verifier source digest matches
(TUBOUND-005, TUBOUND-013).

General `std::type_info` values, throwing reference downcasts and arbitrary
dynamic lifetimes remain outside this subset. The complete language goal
in COVERAGE-029 remains open.

## Assembly, OS calls and FFI contracts

`e2e_ffi_platform` links a [C17 caller](../../tests/fixtures/interop/platform_caller.c)
to [C++L wrappers](../../tests/fixtures/interop/platform.cpp) on Linux
x86-64 in C++17, C++20, C++23 and C++26. It checks GNU register output with a
memory clobber, simultaneous observation of the POSIX `read` return
value and destination byte, a bound, an out-of-range byte, EOF and an
invalid descriptor. Both the checked and erased builds run the same
caller. All three contracts retain their unsafe dependency, including
the indirect dependence through a verified call. The text and JSON
reports identify the unchecked boundaries. Negative cases cover
unmodeled assembly exits, an untracked parameter, stale register data
and an unguarded byte. `negative_cross_tu` rejects interfaces from
before the assembly checks.

`e2e_ffi_contracts` compiles a [caller](../../tests/fixtures/interop/ffi_caller.c)
against the same prototypes it uses to generate C17 and C++20 requests.
It runs both clients, compares the request digest with an independent
hash and checks that reordering JSON object fields leaves the report
unchanged. It checks two definitions, replays evidence, compares object
bytes and reproduces a Linux shared library. It changes a native signature,
precondition, postcondition, verifier identity, target, request shape,
proof, object and library separately. The [format and commands](../../tools/cppl-vir/README.md#check-an-ffi-contract)
cover the scalar source adapter. An unchecked declaration in a VIR
module remains an inventory item and cannot discharge a call obligation.
`e2e_vir_interchange` checks adapter discovery. The standalone build
refuses both request commands.

## JNI, Node-API and WebAssembly

These are ordinary runtime boundaries (FFI-001 to FFI-003). An
`UNVERIFIED native_entry` records a possible caller through a plain
external symbol. The entry and the function's obligations have separate
statuses. `unit_trust_report_test` checks both on the same definition.
`e2e_trust_report_json` checks a namespace-scoped C export and an
outgoing call inside another entry. Neither an internal function nor
`main` is listed as a native entry. No fact about a caller, a VM handle
or an imported function follows from the symbol. The [examples](../../tests/fixtures/interop)
run with C++17, C++20, C++23 and C++26.

* `e2e_jni` generates a JNI header with `javac -h`, checks the dynamic
  symbol and loads both shared libraries under `-Xcheck:jni`. The bridge
  handles null and empty arrays, copies one integer and calls a checked
  clamp. The JVM exercises both integer limits.
* `e2e_napi` loads both Node-API v8 modules in Node. The callback rejects
  wrong arity, non-number values, non-finite numbers, fractions and values
  outside the checked helper's precondition. Both host tests check the
  trust report and compare the C++L build and optimized erased build
  against the same expected results. `e2e_native_interop` separately
  rejects a missing precondition and an unjustified foreign bound.
* `e2e_wasm` compares wasm32 objects byte for byte and checks opposite
  proof outcomes for wasm32 and wasm64. It changes each width or byte
  size independently on both targets and checks rejection. A direct
  foreign call and an unguarded imported result are also rejected.
  `e2e_wasm_runtime` instantiates both freestanding wasm32 builds in Node,
  checks the exact function imports and exports, and exercises a missing
  import, a throwing host call, clamping and unsigned wraparound. Only
  the clamp depends on an unsafe call. The arithmetic proof is independent
  of the host.

The [compatibility profiles](../COMPATIBILITY.md#58-jni) describe the
required SDKs and target. Missing runtime dependencies fail the
[Linux integration preset](../CI.md#c-integration-release-check) and
produce explicit skips in portable builds. These checks cover Linux
x86-64 native libraries and freestanding wasm32 modules. Wasm64 has
compile-time coverage only.

## Interoperability

The C boundary uses ordinary C linkage (FFI-001 to FFI-003).
`e2e_objective_cpp_c_linkage` and `e2e_erased_headers` cover C clients,
layout and exported symbols. In `e2e_native_interop` a checked export
calls a wrapper that reads a C function through an unsafe block. Its
bound follows from the branch after the block. The report retains the
unsafe dependency on both contracts. The suite rejects an unwrapped
foreign call, a bound claimed without the branch and an unguarded index.
The foreign implementation and the C caller remain unchecked.

On Linux x86-64, [`e2e_c_interop`](../../tests/e2e/c_interop.sh) builds the
[bridge](../../tests/fixtures/c_interop/bridge.cpp) in C++17, C++20,
C++23 and C++26. For each build, Clang compiles a native client in C90, C99, C11,
C17 and C23. GCC builds a second client in each mode, using C2x when
the installed GCC lacks `-std=c23`. Each runs against a static archive
and a shared ELF library. Checks cover struct layout and return by value,
callbacks with context, null and nonempty buffers, unsigned limits and
boolean results from C99 onwards. The suite compares native and driver
objects byte for byte with the same Clang, then checks the conditional
contract import and final link binding for a C++L consumer. A shared
library retains a runtime loader assumption.

[`negative_c_interop`](../../tests/negative/c_interop.sh) exercises a
declaration invalid only in C23, conflicting language flags, stale
reports and requests for C++L artifacts on native inputs. A file named
`.cpp` explicitly selected as C cannot acquire C++ proof metadata.
`integration_driver_inputs` checks the default `clang++` behavior in a
mixed build. Use `-x c` or an explicit C standard for native C.

The supported Objective-C++ profile uses Linux x86-64, Clang 22 and GNU
libobjc (RFC 0032, `SPEC.md` 35.1, FFI-004 to FFI-013). It checks C++
regions only. No claim covers Objective-C or whole-program memory safety.
A unit named
`.mm` or `.M`, or one that `-x objective-c++` or `-ObjC++` selects, is compiled
by `cppl`: its verified functions, laws and proofs are checked as in a C++ unit
and erased, and the unit is then the code Clang makes of it without its C++L,
compared with native compilation at `-O0` and `-O2` in `c++17`, `c++20` and
`c++23`, under ARC and without it. Checked code refuses every Objective-C
construct and every Objective-C value by name. A unit compiled as C or
Objective-C is refused for any C++L it holds, and is otherwise Clang's. A
verified function with C linkage keeps its native symbol, visibility and
layout for C, Objective-C and Swift callers, which are unchecked. Verification
interfaces and trust reports are bound to the unit's language mode, its
Objective-C runtime, ARC, blocks and exceptions included, and a trust report
says of each Objective-C++ unit that only its C++L is checked. The language
server reads a document in the language its build compiles it in.

The driver and language server honor an explicit `-x` before the global
`-ObjC++` selection. The latter selects source mode even for `.c`, `.m`
and `.h`. The driver and editor tests check that choice. On Linux,
`e2e_objective_cpp` checks erasure against Clang and the reported scope.
`negative_objective_cpp` checks the same false contract and counterexample
under all three suffixes in each supported standard mode. Both memory
safety profiles reject native methods and a C++ definition compiled in
Objective-C++ mode that would otherwise be covered. Text and JSON reports
name each Objective-C++ input, even for an explicit language override.
`e2e_objective_cpp_programs` checks the same C export as both a verified
definition and an unchecked entry point for Objective-C callers.

`ci-linux-interop` requires the [mixed program](../DEVELOPER_GUIDE.md#building-an-objective-c-bridge)
and `e2e_objective_cpp_libraries` to run. The latter calls Objective-C++
classes from a native Objective-C translation unit, links the same checked
contract through a static archive and a shared library and refuses to
substitute one for the other. The shared link reports the assumption that
the loader supplies the bound implementation.

`e2e_objective_cpp_arc` also compares assembly for macOS and iOS
simulator targets on arm64 and x86-64 without SDK headers. The
[Apple release checks](1.2.0.md#rfc-0032-acceptance-matrix) require real
SDKs. In `ci-macos-llvm`, Foundation with and without ARC and Swift
through the Objective-C++ bridge on macOS and the iOS simulator must run.
Linux provides no evidence of Apple runtime compatibility.

Contracts on Objective-C methods are unsupported. With no language
override, Clang reads `.m` and `.c` directly and refuses C++L in them. A unit read from
standard input is passed to Clang unread; an interface proven in one language
mode is refused in the other; a column in a diagnostic on a line whose macro
expansion changes its length may be off; `cppl-format` refuses `.mm` files, and
leaves exactly as written C++L that follows an unexpanded macro the file does
not define as something C++L reads past; the editor
extensions do not send Objective-C++ documents to the language server by
default, and its navigation, hover and completion read a document as C++, so
they answer nothing of its Objective-C. The memory safety profiles do
not certify Objective-C++ implementations (RFC 0032 CLI-021 to CLI-023).
