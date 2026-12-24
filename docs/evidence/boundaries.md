# Assumptions, erasure and native output

[Implementation status](../STATUS.md#proof-erasure-status)

## Trusted Laws and relative evidence

`PROVEN` and `TRUSTED` are distinct implemented states, and `UNRESOLVED` is the
fail-closed default. A `trusted law` is assumed rather than proved and is named
in the trust report with its location and a content-derived identity; writing a
proof for one is refused, since the declaration would ask both to assume and to
prove it.

A proof uses a trusted law by naming it in `exact`, `apply`, `rewrite` or
`contradiction` (`SPEC.md` TRUSTED-006 to TRUSTED-009, PROOFSRC-005). The proof
is then established relative to it: its evidence is closed over the law's
proposition as a premise, and the kernel checks the claim under exactly the
premises its verdict names, so a claim cannot use an assumption it is not
reported as resting on. The law's own premise is still owed, and the law is not
a premise anywhere it is not named. A proof that uses such a proof rests on the
same laws, an omitted case rests on those of the proof it is written in, a
runtime path claimed not to occur rests on those of the proof it names, and a
verified function's contract rests on those of the obligations of its body and
of every contract it calls, closed to a fixed point over recursive calls. Each
proven law, proof declaration, proof of a law instance, contract, omitted case
and impossible path is reported with its closure, marked as named directly or
reached through what it uses, and each category is split into
`assumption-free` and `relative to trusted laws`. Trusted laws nothing rests on
are listed as unused. A dependency the report cannot attribute is an internal
error, not an omission.

A call to a function whose unsafe code may write what it is handed -- one that
holds an unsafe block, calls such a function, or is recorded by an imported
interface as resting on one -- is modeled as writing every reference, pointer
and view it hands over, whatever their constness: the callee's contract
describes each at the value the call leaves there, temporaries included, so no
caller keeps a fact about a `const` argument that `const_cast` in the block
could break (`TRUST.md` TCB-UNSAFE-004, `negative_unsafe_callees`). Beside what
it is handed, such a call changes whatever an unsafe block standing in its place
could: what a reference, a pointer or `*this` designates, and each object whose
address unsafe code was left with earlier, by a block, by an argument, as the
object of a member function, as a returned object or as a class parameter taken
by value. That holds wherever the call runs, a destructor, a default argument,
a loop and another unit included, and the failed claim names the call and the
block (`negative_unsafe_reach`). A local no unsafe code was handed, a `const`
object, and the length of a container of which only an element was handed keep
what is known of them.

A runtime path claim can introduce a trusted logical premise into a verified
body. An explicit entry request introduces a trusted storage permission.
Both propagate through calls. A recursion group closes to a fixed point
over its cycle, which `tests/unit/trust_closure_test.cpp` exercises with trusted
laws and unsafe blocks. Across translation units, a verification interface
carries each recorded contract's closure, each category apart: a claim proven
through an imported contract rests on that record, as an external verified
dependency, and on the trusted laws, library models, unsafe blocks and further
imported contracts its proof rested on, each named in the report with the
interface and record it came from (`SPEC.md` TUBOUND-002, TUBOUND-006). Such a
claim is never assumption-free, and whenever an interface was imported the
report says that interface provenance is unauthenticated (`TRUST.md`
TCB-XTU-010). A verified call to a function defined in another unit whose
interface is not imported is refused, so no claim rests on an assumption this
unit cannot list.

Both reports identify each checked proof by the SHA-256 digest of its
canonical portable evidence and associate the obligations with the claims
they support. They also list possible external boundaries in the non-system
runtime AST with source locations and scan completeness. The JSON document
names, for each claim, the
proven claims its proof uses directly (`proof_dependencies`, `TRUST.md` Annex
C.2), so the proof-dependency graph is discoverable from it. The report is written as text by
`--cppl-trust-report` and as a JSON document for tools by
`--cppl-emit-trust-report=<file>` (`DEVELOPER_GUIDE.md` 12.2): one summary
rendered twice, each claim classified by one predicate in both, and every count
and claim list of one checked against the other (`e2e_trust_report_json`,
`unit_trust_report_test`). The document states of each claim whether its trusted
closure is empty (`TRUST.md` Annex C.5), records the build, and is written only
once a compile has verified; a compile that does not verify removes one an
earlier compile left at its path. Runtime validation sites are reported, each
`RUNTIME-CHECKED` with the claims resting on it (`SPEC.md` RUNTIMECHECK-013,
RUNTIMECHECK-014), and cross units in their own interface category.

## Trusted memory propositions

Run `ctest --test-dir build/dev -L '^trusted_memory$' --no-tests=error --output-on-failure`
after a development build. To include all [C++ safety checks](storage.md#safety-obligations)
in the same run, use `-L '^(cpp_safety|trusted_memory)$'`.

A trusted Law can admit `readable` or `writable`. Its declaration is
`TRUSTED` and grants nothing by itself. A verified function can begin
with a request such as `readable(data, count) by source(data, count);`.
The [fixture](../../tests/fixtures/trusted_memory_use.cpp) exercises
reads, writes and verified calls. `e2e_trusted_assumptions` checks the
premise, argument binding, access direction, prefix, zero length,
invalidation, profile refusal, erasure and transitive reporting. It also
checks separate read and write extents on the same storage, repeated
applications of one Law and the absence of a caller permission.
`unit_trust_report_test` checks the declaration identity, original request
location and direct or inherited use in JSON. `e2e_trust_closure` checks
indexed counts, template instantiation and refusal of standalone evidence.
`negative_trusted_dependencies` rejects malformed argument lists and keeps
memory assumptions out of logical proofs. `unit_memory_safety_test` checks
that strict mode rejects even an unused memory declaration.
`unit_interface_safety_test` checks the same policy on imported records.
See TRUSTED-010 and [RFC 0038](../rfcs/0038-trusted-memory-use.md)
for the distinction between entry requests and proposed nested uses.

An indexed parameter restricts the declaration's domain. Its index must
be defined even without a premise or explicit count. Membership conditions
appear in the trust report and participate in the assumption identity.
A global evidence name shared with a proof, a trusted logical Law or
another trusted memory Law is ambiguous (TRUSTED-009).

Every proven claim is listed in the trust report with the content identity of
what it states (`TRUST.md` 36.1): under `Trust-dependent claims` with each
trusted law it rests on, or under `Assumption-free claims`. A law named twice,
or reached both directly and through a proof, is one dependency, marked direct;
a law reached through another law's written proof is reached through a proof it
uses (`fixtures/trust_closure.cpp`).

## Unsafe code

`unsafe` marks a runtime boundary (`SPEC.md` 26). A block `unsafe { ... }` and an
`unsafe` function declaration are recognized under the same C++-first rule as
every contextual word: in a unit that uses the word for anything else, both stay
ordinary C++, and a warning says so where an unsafe boundary could have been
meant: on a declaration, and on a block in a verified body or whose braces hold a
statement (`WORD-018`). `unsafe{};` elsewhere is a temporary, and nothing is
said about it. Both erase to the C++ they mark: the keyword
leaves, and the function, the block's braces and every statement in it stay and
run as written (`fixtures/equivalence/unsafe_boundaries.cpp`).

In a verified body a block's statements are not verified: nothing they compute
is known after the block, and they establish no fact (UNSAFE-003, UNSAFE-005).
Every place the block could have written gets a fresh value no earlier fact
describes and that keeps no refinement (`TRUST.md` TCB-UNSAFE-002,
TCB-UNSAFE-003): what a pointer designates, the storage a reference parameter
designates, and every local whose address the body takes or that any unsafe
block of the body names, since a block may keep an address and write through it
later from a block that never names it. A name a structured binding declares is
the member or element it designates, and a copy's decomposition is an object of
its own that a block naming one of its names may reach whole, an array's next
element included; a write through a binding reaches its object as a write
through a reference does (`negative_unsafe_exits_adversarial`). A parameter the
body does not follow that a block may rebind is refused, and writing a member or an element of one,
taking its address, binding a reference to it or calling a member function on
it is rebinding it: a member is part of its object. No memory capability of the
contract holds
after a block, for a dereference or for a verified call. Control may leave a
block by a `return`, a `goto`, or a `break` or `continue` of an enclosing loop
or switch, at a moment nothing checked chooses: each such exit is a path of its
own, taken or not as an unknown condition says, that leaves from the block's end
state, where every place the block may have written is unknown. It owes what
that jump owes anywhere: the postcondition and the result type's refinement at
a return, the invariant and the decrease at a `continue`, what follows the
label or the loop otherwise. A value it returns is unknown within the result
type, member by member for a record; a record type that states a refinement is
refused there, since nothing owes it of that value. A `break`, `continue` or
`goto` that stays inside the block is not an exit. Refused by name: a computed
`goto`, whose target is not known, and a jump to a label before the block,
which forms a loop that states no invariant (`clang/src/unsafe.cpp`,
`e2e_unsafe_exits`, `negative_unsafe_boundary`). An exception may leave a block
too, and since its statements are not lowered, what may raise one is read from
them: a `throw`, a `new`, a `dynamic_cast` to a reference, a `typeid`, a call
to a function not declared not to throw or to any override a virtual call may
run, and what Clang runs there that no call spells, a default argument, a
default member initializer and the destruction of an object or temporary whose
destructor may throw; a default argument is read wherever a call stands. The
block is read closed: a statement or expression this implementation does not
read as unable to throw, a `delete` of a class object, a range-based `for`, a
structured binding, a lambda, a `try` block, and the initialization of an
object whose class, a member's or a base's declares a constructor, a
constructor template or a destructor, or that is a closure, is itself a site,
taken to be able to throw, and so are a value of a class that converts by a function of
its own, which a braced list may apply out of sight, and a use of a
`thread_local`, by name or as a member, whose dynamic initialization runs
there or that this unit does not show initialized. A specialization of a
class template is read as Clang instantiated it
(`negative_unsafe_exits_adversarial`). An exception
leaving the block runs the destructor of every verified local alive, or of what
a constructor constructed, each owing its precondition there, and enters a
handler around the block; nothing the block may have written keeps a fact. A
`throw` in a block of a constructor is refused where the destruction of what it
constructed is not modeled. A function whose block holds any of them may itself
end by an exception, and its caller is treated so. Not so one declared not to
throw, a destructor, where the exception ends the program, or a block inside a
`try` whose `catch (...)` catches it
(`negative_unsafe_exits_adversarial`, `e2e_unsafe_exits_adversarial`). Proof
syntax inside a block is refused. A contract proven across a block is partial
correctness only, since nothing says the block terminates. What follows a block
is established only by explicit means (UNSAFE-004): a runtime check on the path
after it, or a claim that the path cannot occur, which may rest on a trusted
law.

An `unsafe` function is neither verified nor pure, however its declarations are
spelled, and states no contract; a verified body calls one only inside an unsafe
block, and a proposition cannot mention one. A `pure` function holding an unsafe
block is not pure. Unsafe functions are recognized at namespace scope; one
declared in a class is refused. Each refusal is a fixture of its own
(`negative_unsafe_boundary`).

The trust report lists every unsafe boundary a unit writes, each outermost block
with the verified function that holds it and each unsafe function once however
often it is declared, whether or not anything rests on it. Every claim that rests
on one is listed under `Unsafe-dependent claims` with each block, marked as in
its own body or reached through a verified call: a contract whose body or any
verified callee's body holds a block, and a claim that a path or a case of such a
body cannot occur. Such a claim is counted `relying on unsafe code` and is never
listed as assumption-free, whatever else about its function is proven
(`TRUST.md` TCB-REPORT-005). An unsafe block is not a trusted assumption and
adds none (`fixtures/unsafe_boundary.cpp`). An editor colors `unsafe` where the
compile of the unit recognized it.

## Trust reporting

The JSON `trust_model` object and the five `TCB` lines of the text
report distinguish logical, correspondence, runtime, artifact reuse
and reporting dependencies (TCB-LAYERS-001). The reports identify the
kernel, list its primitive axioms separately from explicit assumptions,
and distinguish an interface read from a contract relied on through it.
The active dependencies include models, validation sites, the memory
profile checker and loaded libraries where applicable.
`unit_trust_report_test`, `e2e_trust_report_json` and
`e2e_memory_safety_profile` cover these distinctions. The small-kernel
architecture refers to the dependency and authority boundaries in
[Proof system status](../STATUS.md#proof-system-status).

No solver or automation is trusted directly. The text count and JSON
inventories record that policy. The FFI inventory reports potential calls
without a visible definition, indirect and dynamic calls, Objective-C
messages and assembly as `UNVERIFIED` in non-system runtime syntax.
It records incomplete scans and makes no whole-program absence claim.
`e2e_trust_report_json` checks solver authority and distinguishes a local
definition from external and indirect calls and assembly.

Only a named, explicitly trusted Law can receive a logical assumption
verdict (TRUSTED-001, TRUSTED-004, TRUSTED-005). The verdict, trust closure
and publication checks reject a record combining that authority with
proof dependencies. A kernel acceptance for the same proposition cannot
change a trusted declaration into a proven claim or replace refused
written evidence (STATUSPROMO-002). `unit_verdict_test`,
`unit_trust_closure_test`, `unit_evidence_authority_test` and
`negative_trusted_dependencies` cover these boundaries.

The TCB is stated in `TRUST.md` 4 and 5. There are no primitive axioms. A
`trusted law` (`SPEC.md` 27) is the one implemented way to admit a proposition
without proof: it is stated to the formal core, given status `TRUSTED` rather
than `PROVEN`, never counted among proven laws, and named individually in the
trust report with its source location. Declaring a law trusted and also writing
a proof for it is refused. A build with no such declaration reports zero trusted
axioms, because that is true of it. The trust report prints counts it can
substantiate, and says _not analysed_ where C++L does not yet look.

Transitivity and per-claim closure are described under
[Unsafe and trusted boundary status](../STATUS.md#unsafe-and-trusted-boundary-status). The
closure of a claim is the set of premises the kernel checked it relative to,
joined across verified calls; the reporting code that computes and prints it is
reporting TCB (`TRUST.md` TCB-REPORT-006) and fails the build rather than
report a claim it cannot account for.

See [TRUST.md](../TRUST.md).

## Erasure theorem and source projection

The [ERASE-005 proof](../../formal/rocq/ErasureSemantics.v) starts from
preprocessed units with contextual roles resolved. The source reader
walks the syntax in order. `ErasureLayout.syntax_layout` and
`language_erasure` prove agreement with masking and replacing spans.
`erasure_correct` connects this erasure to the actual bytes in each
accepted M6 record. `observable_erasure` proves that every observation of
the complete ordered program is possible before erasure exactly when it
is possible after erasure, for the same C++ interpretation. This includes
observations of lifetime, exceptions and divergence. For a unit with
mathematical declarations, `ErasureSource.written_unit_erasure` starts
from the unit as written: each declaration math mode replaced is one whole
declaration, and the fragment in its place is erased.

The [trusted correspondence](../TRUST.md) still includes preprocessing,
contextual recognition, ghost and template admissibility, faithful capture,
binding the recorded file to Clang's input and native execution. The
theorem does not prove that the frontend always classifies raw source
correctly or that Clang implements the chosen interpretation. M7 concerns
the native proof kernel.

The separate [scalar certificate](../../tools/formal/REFINEMENT.md#checking-scalar-execution-after-erasure)
checks the recorded analysis AST, VIR and a separate AST of the emitted
C++ for the admitted integer and Boolean fragment, including calls and
pure helpers. Rocq proves that the three evaluators agree.

Erasure currently removes law and trusted-law declarations, proofs, contracts,
loop invariants and measures, ghost declarations whole, the `verified`, `pure`
and `unsafe` specifiers and the `unsafe` keyword of a block, which leaves the
block's braces; reduces a
claim that a path cannot occur to the empty statement its `;` leaves; and lowers
a refinement type declaration to the alias it means. The implementation checks a
strong property rather than asserting success: the runtime program must be the
analysed program with every proof-only span blanked, keeping only its newlines,
each runtime-bearing declaration replaced by the canonical C++ recomputed from
that declaration, and nothing else changed, with line numbering unchanged
(`TRUST.md` 29). The text Clang compiles is written only after that check, from
the text checked. Ordinary compilation runs this structural check.
M6 build replay additionally runs the extracted Rocq checker on both
records.

A preprocessor directive inside a C++L construct -- a `#pragma`, a `_Pragma`
operator's, a line marker after a long comment -- stays in the runtime program
where it stands, the validator refuses a runtime program that lost one, and the
analysed program is subject to it at the same point
(`tests/e2e/erasure_directives.sh`, `SPEC.md` `ERASE-017`). One inside an
expression or a statement C++L states is refused. `cppl-format` leaves a
construct that holds a directive as written. The fixtures of this section are
excluded from the format check for another reason: one writes a macro that
expands to a `_Pragma` between two clauses, and the formatter would join its
line to the clause before it.

Erasure keeps every column as well as every line: a refinement's lowering is
padded to its declaration's length, a validation calls a validator whose name
fits where `validate<R>` was written, and the validator refuses a runtime
program in which code after a lowering moved; a refinement whose validator
cannot fit before code on its line is refused. The analysed program resumes
ordinary C++ after everything it generates at the line and column the program
has it at, so a position C++ observes, as a template argument included, is the
same in the program verified and the program run
(`tests/e2e/erasure_positions.sh`, `SPEC.md` `ERASE-018`). Columns are those of
the preprocessed text, which writes a run of whitespace between two tokens as
one; that is a known limitation for a unit using C++L (`COMPATIBILITY.md` 13).

The analysed text declares no Law where ordinary C++ can find it: each Law and
proof is projected into a formal namespace with a reserved name, which only
Laws and proofs look into (`SPEC.md` `LAW-008`). A Law that would otherwise be
the better overload, hide a function or satisfy a detection idiom changes
nothing the program verified, and a template is verified at the arguments the
program instantiates it at (`tests/e2e/erasure_equivalence.sh`,
`tests/negative/erasure.sh`). A Law is named only by an unqualified name in a
Law's or a proof's proposition, from the namespace it is declared in and every
namespace nested in that one, and from the namespace enclosing an unnamed or
inline one it is declared in; a qualified name such as `geo::area(x)` is
refused as naming nothing.

Nor does proof-only text instantiate what the program does not (`SPEC.md`
`ERASE-019`). A Law, a proof's statements, a contract or loop clause, a
refinement predicate, a ghost declaration, a claim or a case split that names,
calls or reads a template of the program's own, or a class with a member
template, or a standard template at one, or calls a function a template of the
program's shares a name with, is refused where it does so: a class template's
instantiation is kept for the rest of the unit, and a friend it defines changed
a detection idiom in the program verified alone. Standard templates, templates
of data alone and the program's own classes stay usable in all of them, and a
clause restates the parameters of a function it is defined with
(`tests/negative/proof_instantiation.sh`). A class of the program's own may
hold, as a base or a data member declared outside proof-only text, an implicit
specialization of a template of the program's: its definition completes that
specialization in the program run too, so only what the template defines on
demand is followed, and a template declaring besides data members initialized
by literals, member types and enumerations only member functions neither
virtual nor assignments and friends that are functions and no templates
completes nothing more where the class is used. Its arguments and the types it
holds its data members at are checked as any other use's, and a use naming the
specialization or a member of it is held to the rule as before
(`Checker::completed_specialization`). The rule is otherwise conservative: a
use of a specialization the program has already instantiated before it is
refused too.
The standard library is trusted not to change with where it is instantiated at
the program's types (`TRUST.md` `TCB-SOURCE-010`).

## Erasure validator and equivalence tests

The validator checks the recognizer's spans against lexical tokens for
modifiers, Laws, proofs, contracts, loop clauses, ghost declarations and
standalone path claims. `unit_projection_test` varies the metadata and
projected bytes together, including a `verified` span widened over `static`.
It also checks an expression shortened inside nested parentheses and a
proof body extended past its matching brace. `e2e_abi_equivalence` calls
a function with a dependent parameter and result through an ordinary
function pointer, including an unchecked native call outside its contract.
The computed index and ghost local disappear in the native program.

Each construct family also has a C++L fixture and
its erasure written by hand, and the two must print the same and compile to
identical assembly at `-O0` and `-O2` in `c++17`, `c++20` and `c++23`
(`tests/e2e/erasure_equivalence.sh`). ABI equivalence is tested the same way for
a library whose interface uses refinements and contracts, and by linking an
ordinary C++ client, compiled by Clang alone, against it
(`tests/e2e/abi_equivalence.sh`). The runtime comparisons cover the
supported constructs on the host. A separate native client exercises 256
refined inputs, aligned returns, a callback and C linkage at both
optimization levels, with Microsoft x64 and the platform calling convention
on Linux x86-64. The assembly comparison for `abi_targets.cpp` also covers
Linux x86-64 and AArch64, Windows x64, and macOS x86-64 and arm64 in all
three standards. Cross-compilation supplies code comparisons only.
Platform runtime coverage remains a separate release criterion.

Units that use one another's
contracts through verification interfaces compile to exactly the code of their
erasures written by hand, and each links with the other's plain C++
(`tests/e2e/cross_tu.sh`): an interface is never compiled and reaches no object.

## Shared headers

A header shared with native consumers is erased on request by
`cppl --cppl-emit-erased-header=<file> <header> [Clang options]` (RFC 0032
CLI-032, `SPEC.md` 44.1, TU-005 to TU-010). The erased header is the header
with each C++L construct's written text replaced by spaces, so every
declaration, linkage specification, macro, include, conditional directive and
comment stays on its line and column, and a header with no C++L comes out byte
for byte as it went in. The header is read as C++, Objective-C++, C and
Objective-C under the command's one configuration; a mode Clang cannot
preprocess it in is skipped with a warning, and C++ must read it. The erased
form is written only once each mode that read the header reads it as the
header with its C++L removed, with no construct or domain left, and Clang
accepts it in that mode. Refused with a diagnostic, and nothing written: a
construct a macro spells, a macro whose replacement holds C++L, a construct
partly in another file or around a line its reading skips, C++L on a line no
mode reads in the configuration, a line directive, a refinement type, a
validation, a case split, clauses on a function that is not `verified`, and an
erased form Clang refuses, as one still including a header that carries C++L.
`tests/e2e/erased_headers.sh` erases a header with C-linkage declarations,
macros, nested conditionals, includes and an Objective-C section in `c++17`,
`c++20` and `c++23`, compares the result with its reference byte for byte and
twice with itself, compiles it with plain Clang in all four languages, links C
and C++ callers with the object C++L wrote for its definitions and runs them,
and shows a C++L caller relying on the contracts only through the header with
C++L and the defining unit's verification interface: refused without the
interface, through the erased header, and with an interface of another
standard or of another configuration of the header's macros. Objective-C and
Objective-C++ readings are recognized in the Objective-C++ dialect, so a
contract right after an `@end` is erased. `tests/negative/erased_headers.sh` runs each refusal and each refused
command; `unit_header_erasure_test` holds the checks to hand-written readings.
Erasure uses one configuration (TU-008). If no language reads a branch
containing C++L, the command refuses the header. Each reading gets the unit
validator's token checks. An inner clause word supplied by a macro is refused
even if the first and last tokens are written directly. The scanner joins
continued directives, recognizes `%:` and checks replacement lists and line
directives after splicing. The native test generates C declarations from
Clang's AST of the emitted header and uses them alone to compile, link and
run a client of both scalar and typedef-based functions (TU-007). Third-party
binding generators have no separate compatibility guarantee.

## Runtime and explicit validation

On the Linux x86_64 profile, `conformance_ordinary_cpp` exercises ordinary
sources and `e2e_abi_equivalence` and `e2e_erasure_equivalence` compare
the native output with ordinary C++ (ERASE-005, ERASE-006).
`e2e_sequenced_calls` links the emitted object with Clang and separately
compiles the erased source at `-O2`. Both executables run the same checks
in C++17, C++20 and C++23. Its negative twin checks that a failed
verification leaves no executable.

Runtime refinement validation is ordinary C++ and nothing else. A condition the
program writes is kept byte for byte, and a crossing it selects is proven, not
checked. A validation expression the program writes lowers to a call of a
validator its refinement's declaration lowers to, in the same translation unit,
and is kept; no library, runtime support or check the program did not request
is added (`SPEC.md` RUNTIMECHECK-001, RUNTIMECHECK-009, RUNTIMECHECK-021,
ERASE-012, ERASE-013). Which claims rest on a validation is reported (Refinement
status).

## Fuzzing

Every build replays the saved corpora in `tests/fuzz`. The [CI fuzz
preset](../CI.md#11-fuzzing) requires a successful replay before running
each search under AddressSanitizer and UndefinedBehaviorSanitizer.
The tests add no kernel rules, trusted premises or production dependencies.
Only the kernel accepts proof evidence.

The [independent model](kernel.md#equality-and-written-proofs) checks
`kernel_proof`, `kernel_arithmetic` and `kernel_terms`.
`kernel_definitions` compares a family indexed by a recursive call with
independent iteration and tests rollback on malformed equations.
`kernel_model_oracle_test` requires both accepted and rejected derivations,
including coverage of each proof constructor.

`kernel_certificate` checks integer certificates against points in a finite
box. `kernel_evidence` generates valid scaled sums, integer splits and
disjunction cases using the current kernel and core versions. The same
statement appears as a closed proof, an explicit assumption and a proof
relative to that assumption. The reader must preserve the terms and the
rechecker must distinguish all three results. `evidence` and `certificate`
exercise the proof and resource document readers, including saved refusals.

`frontend` checks token spellings and positions, repeatable diagnostics,
analysis mappings and runtime bytes across lowerings. `erasure` constructs
source and expected C++ together, independently of the recognizer's spans.
It compares the complete output, including directives, validators and the
empty statement left by a path split. Every build checks 1,024 fixed
combinations each for `erasure` and `kernel_evidence`. The [runtime equivalence
tests](../STATUS.md#proof-erasure-status) cover execution and ABI.
These finite checks establish regression coverage. They cannot establish
universal soundness.

## Release metadata

`cppl --cppl-version` is the release record (`docs/INSTALL.md`): the compiler
version, the Git commit, tag and tree state it was built from, the compiler
that built it, the verification semantics and their digest, the kernel, formal
core and interface format versions, the libclang that analyses and the Clang
driver that compiles, and the target, language mode and standard library that
driver selects for the arguments given. It names no path and no time, and a
driver that cannot be asked makes it fail
(`tests/integration/release_metadata.sh`). Release archives carry a SHA-256
file each, checked by `integration_installed_package` and `tools/release.sh`.
CPack fixes the timestamps of Linux release archives.
`integration_installed_package` packages the same build with different
staging paths, input timestamps and time zones, then compares both archives
and their checksum records byte for byte. This check covers the same
toolchain, ownership and file modes. The tagged release build and GitHub
attestation remain separate release checks. No attestation was made here.
