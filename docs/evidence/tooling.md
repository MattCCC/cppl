# Driver, editor and artifact coverage

[Implementation status](../STATUS.md#developer-tooling-status)

## Verification IR and archives

The compiler uses in-memory VIR for the verified C++ subset.
Before collecting observations or definitions, the generator checks the
structure of the entire module, including unused bodies, redeclarations
and nested proof steps. It reports the source position of an invalid node
and leaves the module without obligations. Tests cover invalid widths,
missing operands, a malformed continuation after a valid declaration,
duplicate identities, a call effect with no corresponding argument and a
contract capability with conflicting provenance (`unit_vir_test`,
`unit_contracts_test`, TCB-VIR-004, VERIFIED-001, VERIFIED-003).

Propositions (`Universal`, `Implication`, `Connective`, `FormalEquality`),
control flow (`Conditional`, `Loop`, `Iterate`, `CaseSplit`,
`PathContradiction`) and the storage state model (`PlaceVersion`, `PlaceRef`,
`UnknownVersion`, `InitializedRead`, `ReturnState`, call effects) are VIR nodes
(`vir/include/cppl/vir/expr.hpp`) that obligation generation consumes.
The scoped checks still establish binder visibility, version validity,
path coverage and the preconditions of each call. Cross-unit tests compare
contracts by meaning. The cache and independent replay tests exercise
changes to these obligations (`unit_cross_unit_contracts_test`,
`unit_quantified_propositions_test`, `unit_proof_cache_test`,
`e2e_proof_evidence`). Additional C++ constructs and formal correspondence
have their own open entries.

The [VIR archive](../../vir/include/cppl/vir/archive.hpp) serializes and
deserializes the complete `vir::Module`. Its deterministic SHA-256 covers
the version and every field, including types, control flow, storage,
assumption provenance, declarations and written proofs. The reader bounds
allocations and nesting and checks canonical encoding, integrity and
structure. Tests exercise all expression and proof step alternatives,
digest changes and malformed inputs with recomputed hashes
(`unit_vir_archive_test`, `fuzz_vir_archive_replay`, `e2e_vir_interchange`).
Archive inspection makes no verification claim.

The [`cppl-vir` tool](../../tools/cppl-vir/README.md) also accepts a portable
JSON profile for verification. It checks submitted models, imports closed
Law proofs and rechecks provider function contracts. Examples cover C++L,
C17, C++20 and a TypeScript producer of integer obligations
(`e2e_vir_interchange`, `fuzz_vir_wire_replay`). Source correspondence
remains `UNVERIFIED`. The `CPPL_VIR_ONLY` configuration exercises package
replay and rejects source commands (`vir_standalone`). On Unix with Bash,
`vir_standalone_interchange` also covers scalar loop entry, preservation,
descent, partial correctness and undefined updates. The resource example
checks an independent certificate with and without a summary assumption.
The portable JSON profile excludes addressable storage and external side effects.
The resource example also links a caller and provider transferring a
pointer and release token. It checks changed permissions, identity,
configuration and stale pins. The kernel goal example replays a product
type Law in a second namespace and rejects a substituted proof.
`vir_native_binding` compares C17 and C++20 objects, refuses an altered
body, stale evidence and inline definitions, and repeats C++L lowering.
On Linux it reproduces the single-input shared link, compares the full
library and dynamic symbols, and checks that loading remains unverified.

The [SDK test](../../tools/cppl-vir/sdk/conformance.ts) exercises two
specializations of addition, a billing contract, transitive Law imports,
detached publisher signatures and a checked proof-search cache hit.
`vir_standalone_sdk` compares the C and Rust clients with the TypeScript
client under the `vir-standalone` preset. It changes each nonempty string
field in a pinned bundle separately and checks that the original still
replays after those refusals. The interchange test also exercises selective
exports, conditional Law application, graph order, bundle extraction and
a resource unit with matching logical evidence. Neither matching symbols
nor matching evidence shows that two models have the same behavior.

The [sum example](../../tools/cppl-vir/examples/sums.json) exercises
optional values, value/error results and repeated variant alternatives.
The [nested loop example](../../tools/cppl-vir/examples/nested.json)
checks inner breaks, outer updates and descent on continuing paths.
Both interchange tests replay each bundle and pass the proof evidence
to `cppl-recheck`. Negative cases cover missing or duplicated arms,
out-of-scope payloads, a false postcondition on a break path, undefined
updates and a nondecreasing inner or outer counter.

The SDK test imports a Law about optional values across Rust and TypeScript model
namespaces with different type names. It rejects a change of payload
signedness. It also checks a simultaneous break update that stores the
old counter in an optional, and the four-level loop nesting limit.

Obligation identities still come from the core representation.
The proof-search cache keys a search
by the kernel's goal and definitions, which every compile generates again, and
the search never sees VIR (`ARCHITECTURE.md` 71.1). VIR marks a trusted law as trusted and an unsafe block as an
`UnsafeRegion` node on the path that passes through it; both are read by
obligation generation and the trust closure, never by the kernel.

## Installation and driver

`cmake --install` installs `cppl`, `cppl-lsp` and `cppl-format`, relocatable
and naming no file of the source or build tree; the canonical formatting style
is built into the formatter. An installation uses the LLVM it was built against,
found by the paths recorded at build time (`docs/INSTALL.md`). The release
archive holds exactly the install, with its SHA-256 beside it.
`integration_installed_package` installs to a fresh prefix, moves it, and from
an environment with nothing but a minimal `PATH` prints the release record,
compiles ordinary C++ and verified C++L, has a false Law refused, formats a
file and drives `cppl-lsp` through `initialize`, a refused document,
`shutdown` and `exit`. It is `PARTIAL` because only Linux x86_64 with LLVM 22
has been installed and tested; no archive is produced for another platform.

The driver is Clang-compatible: `cppl` takes the arguments `clang++` takes. A
first argument of `build`, `check`, `prove`, `explain` or `trust-report`, and only the
first, names a command (`DEVELOPER_GUIDE.md` 18.4); every other first argument is
Clang's, so `cppl file.cpp -o out` compiles exactly as before. `cppl build` is
that compile. `cppl check`, `cppl prove`, `cppl explain` and `cppl trust-report` run the same
pipeline with Clang told `-fsyntax-only`, keep every other flag, drop each
option that names an output (`-o`, `-c`, `-MD`, `-MF`, ...), refuse an option of
C++L's that writes a file, and verify every translation unit given even after
one fails. `prove` adds a line per obligation: where it is, its status, its
claim, its id, and the strategy and trusted grounds that decided it or why it
is not proven, and then a count by status. The lines stand under the law, proof or
contract they belong to, and a contract says what became of it, such as `UNRESOLVED, 2 of 3
obligations proven`. Where something was refused that is no obligation, the report ends with
`not complete:`, since it then leaves something out. `explain` prints, for each
obligation that is not proven, or for the one `--cppl-obligation=<id>` names,
its claim, the variables it quantifies over, its hypotheses, the goal they must
establish, its context lines, why it is not proven and any counterexample. These
four are `PROTOTYPE` because the driver is. `explain` gives the goal twice: in
the words of the source, as `assuming:` and `to prove:` lines, and in
the kernel's form as `kernel goal:`, where a variable is its position `#k` and "for all:" lists
the name it stands for (`e2e_cli_commands`). It also walks a law's written proof: before each
statement it shows what is given and what is left to prove, with each arm of a split as a goal
of its own, and says which statement was refused or which goal no statement was written for. A
statement `closes the goal` only in a proof the kernel accepted. At most 2000 goals of one
proof are shown, and the report says when there were more (`e2e_explain_proofs`).
`check`, `prove` and `explain` print JSON
with `--cppl-json` (`negative_counterexamples`): the claims with their obligations, the goal in
both forms, the states of each proof, the counterexample, and `complete`, which is false
where the text says `not complete:`.
`cppl trust-report` prints the text `--cppl-trust-report` prints beside a compile or, with
`--cppl-json`, the JSON document of `--cppl-emit-trust-report=<file>`. It prints a report only
when every file given verifies and Clang accepts it, and otherwise fails and says that there is
none (`e2e_cli_commands`). The report counts partial-
correctness contracts and loop-invariant obligations separately, lists every
proven claim with the content identity of what it states, apart by whether it
rests on trusted laws and, if so, with each law it rests on, and lists every
trusted law with its identity and the ones nothing rests on.
`--cppl-emit-trust-report=<file>` writes the same report as a JSON document
(`DEVELOPER_GUIDE.md` 12.2). Both include checked evidence hashes (`TRUST.md` 36.2).

## Language server

`cppl-lsp` implements `initialize`, `shutdown`, `exit`, incrementally synced
`textDocument/didOpen`, `didChange` and `didClose`, and
`textDocument/publishDiagnostics`. Diagnostics come from the ordinary compile
pipeline over the live buffer (`driver::compile_buffer`), so the server has no
decomposition, exhaustiveness or verification engine of its own; a structural
linter adds contextual C++L checks over the same recognized syntax rather than
re-recognizing it. The buffer compile names the buffer by the document's own
path, so a diagnostic is shown where it was written, at the column its author
wrote it at, and one located in an included header is shown on the document's
`#include` that brought the header in, with the header's location as related
information. Compiles run in the background, a change's once typing pauses for
300 ms, so requests are answered while one runs. Each edit clears the
previous verification result. Only the latest request for the open document
can publish diagnostics, even after reopening identical text. A client
advertising version support receives the matching document version.
Malformed change batches are discarded as a whole. These cases are
covered by `lsp_document_test`, `lsp_server_test`, `lsp_transport_test`
and `lsp_background_test`. A request withdrawn while it waits its turn is answered as
cancelled, each compile is reported as work in progress to a client that shows
it, and after a compile the client is asked to fetch its code lenses and
semantic tokens again. Each document is compiled, and read by its editor unit,
with the
flags its build gives it in the nearest `compile_commands.json`, followed by
the server's `--clang-arg` flags, and with the verification interfaces that
entry imports, checked as the CLI checks them. A quoted `#include` is looked for beside the
document. Transport is separate from analysis, and the library is tested
without an editor. The server also advertises
`documentFormattingProvider`, `documentRangeFormattingProvider` and
`documentOnTypeFormattingProvider`, backed by one shared `compiler/formatter`
engine that also backs the standalone `cppl-format` CLI: `expects`, `ensures`,
`invariant` and `proves` clauses are relocated onto their own canonically
indented line, ordinary C++ layout is delegated to `clang-format`, and a
`check_style` pass reuses the same clause-placement rule to add style warnings
to `publishDiagnostics`. `codeActionProvider` serves the same engine's syntax
migrations as quick fixes where their edits land, and canonical formatting as
`source.fixAll.cppl`, computed only when asked for rather than as the cursor
moves. A split missing arms is offered them as a quick fix, from the coverage the
compiler's case engine recorded for the current text. Completion and hover count
an arm the engine matched to a state, alias or not, while that arm is written.

Every diagnostic carries a category, which the CLI prints in brackets and the
editor shows as the diagnostic's code. Only Clang's own diagnostics are
`cpp-semantic`. The Clang bridge gives each refusal of its own a category too:
C++ that Clang accepted and that lies outside the modeled fragment, such as an
ordinary function returning a refined value, refined storage built outside a
verified body, a refinement written as a template argument or proof-only text
that may instantiate a template (`ERASE-019`), is `unsupported-semantics`; a
refinement whose application it could not resolve is `elaboration`; and a
failure of libclang's own queries is `internal`
(`negative/diagnostic_categories.sh`).

For rejected mathematical types, the text and JSON diagnostics use
`@Seq`, `@Set` and `@Map` even inside nested template arguments.
A rejected quantifier binder keeps the reason for the inner type's
refusal, including the applicable rule for a reference element or
an unresolved index precondition (`negative_integer_domains_adversarial`,
FORALL-001, EXISTS-001, CXXTYPE-005, PURE-008).

## Completion and hover

`completionProvider` and `hoverProvider` are advertised and serve C++L's own
syntax: inside a `cases`/`decompose` arm block, completion offers each state
the subject's provider lists that the statement has no arm for yet — the
residual state included, since it is a real semantic state and not a catch-all
— and each item inserts an arm carrying the provider's own binder names. Hover
names the subject's resolved representation, its provider, and the full
partition with written arms marked; an omitted case is marked as claimed
impossible, not as proven. Both read the states the compiler's case
engine recorded while elaborating the buffer (`elaboration::SubjectStates`),
so the server still has no decomposition or exhaustiveness engine of its own;
where the compiler has not confirmed a subject's states, they offer nothing
rather than guess. Elaboration runs on publish rather than per keystroke, so
offered labels may lag the buffer by one edit. A case split in a verified body
is served the same way, from the states the compiler recorded while elaborating
the body.

Outside a case block, completion offers what Clang would accept at the position,
matched against what has been typed and ranked by Clang's own priority, with a
call's parameters as snippet placeholders for a client that takes snippets, and
never a name the projection generated. C++L's own words are offered as snippets
where the compiler's recognizer says they may be written: declarations at
namespace scope, proof statements at a statement's start, the assumptions in
scope, trusted Laws and proofs a statement can name after `exact`, `apply`,
`rewrite` or `contradiction`, and the clauses a declaration may still take.
The recognizer reads text still being written through its draft mode, which
keeps a Law or a proof not yet written whole and reads past a statement it
cannot read; the server reads no C++L grammar of its own. A draft has no
authority (ARCH-LSP-007): nothing only a draft keeps is offered as evidence,
and elaboration refuses a syntax that holds any of it.

`signatureHelpProvider` shows, while a call's arguments are written, every
declaration Clang says the call could resolve to, with the argument being
written marked.

`documentSymbolProvider` outlines the document: every declaration Clang finds
whose name the document writes outside a function body, nested as declared,
with each Law, proof and refinement type the compiler's recognizer finds placed
among them where it is written. A declaration the projection generated is never
in it. A client that cannot nest an outline gets a flat list naming each
entry's container.

`foldingRangeProvider` folds what Clang parsed:

- each body between its braces;
- each run of `#include`s, as imports;
- each branch of a conditional directive, as a region, paired from the
  directives Clang lexed.

It also folds each C++L proof body, arm block, arm body, bodiless Law and
refinement type that the recognizer found, and each comment block or run of
whole-line comments that the frontend's lexer passed over.

`inlayHintProvider` labels each argument with the name of its parameter and
each variable declared `auto` with its deduced type, from Clang, where the text
was written. An argument that already spells the name, a default argument, an
overloaded operator's operands and a call a macro's body writes get none.

`selectionRangeProvider` grows a selection from the token under the cursor. It
goes through each construct Clang parsed and each C++L span the recognizer
recorded: clause, statement, arm, body, declaration. The server reads no
structure from the text itself.

Outside a case block, hover describes any name. For C++ it shows what Clang
reports: the declaration's kind and qualified name, the declaration without a
body, a variable's type, a constant's value where Clang evaluates it, a type's
size and alignment, the declaration's comment, and the file it is declared in.
For a name that stands for a C++L declaration -- a Law, a proof, a refinement
type, a verified function, a name `assume` binds -- it shows the declaration as
written rather than what the projection generated for it. `result` and `self`
are explained, not shown as the generated parameters they are to Clang.

## Code lenses and semantic tokens

`codeLensProvider` states, over each Law, proof and verified function the
document writes, what became of its obligations in the last compile, and hover
over any of them lists each obligation's status, goal, trusted premises and
evidence, or why it is not proven. The compile copies these out of the
verdicts after the kernel has decided (`driver::ObligationRecord`), so an
editor says `PROVEN` only where the trust report would. It also names, beside a
PROVEN verdict, everything the report says the claim rests on, wherever that
arrives from. That means its trusted laws, the imported contracts, the library
models, the unsafe blocks and the runtime validations, including those that
come through a proof it uses or a verified function it calls (`TRUST.md` 36.3).
A verdict is shown only for the buffer version it was computed for. Hover states a goal in
the words of the source, and for a trusted law about memory, which has no goal, the accesses
it admits. Hover over the keyword of a proof statement shows the proof's state there: the
facts that stand, the goal, and the goals the statement leaves, as `cppl explain` does
(`lsp_proof_state_test`). A proof cannot be edited through its state, hover does not say
what a pointer may access or a function may write at a place, and C++L written through a
macro gets neither navigation nor hover. A counterexample, when the bounded
search finds one (Automation status, Counterexample extraction), is shown in
hover as `Counterexample:` beside the verdict, and as related information of
the diagnostic. It is the only counterexample UI: there is no view of the
instance evaluated, and nothing is shown where the search finds none. The row
Counterexample UI is `PROTOTYPE`.

`semanticTokensProvider` colors every name by what it names, for a whole document, a range
of it, or as what changed since the client's last answer (`lsp_semantic_tokens_test`,
`lsp_transport_test`).

- **C++ names come from Clang.** The types are namespace, type, class, struct,
  enum, type parameter, parameter, variable, field, enumerator, function,
  method and macro. The modifiers are declaration, readonly, static member,
  deprecated and system-header.
- **C++L comes from the recognizer.** Every C++L word is a keyword. The names of
  Laws, proofs and refinement types are declared, and so is each name `assume`
  binds. The names proof statements use are colored as the compile resolved
  them.

Positions are the ones recorded in the buffer as written, and a name inside a
Law's proposition is where the Law writes it. This includes the proof
statements the editors' TextMate grammar cannot tell from C++ declarations,
such as `exact h;` and `contradiction name;`. A `contradiction` statement in a
verified body is reported only when the compile
of the whole unit, headers included, also recognized claims, since a header
that names `contradiction` makes the statement ordinary C++ (WORD-002). A case
split in a verified body, with the keywords of its arms, is reported on the same
terms, when the compile of the whole unit recognized splits (WORD-012).

## Navigation, indexing and rename

`definitionProvider`, `declarationProvider`, `typeDefinitionProvider` and
`implementationProvider` are answered by Clang, through libclang, over an
editor unit per document: the analysis projection the compiler makes, made from
the buffer as written so that its `#include`s stay directives, kept with a
precompiled preamble and reparsed after an edit. A header that holds C++L, and
every other open buffer, is read as its projection. The projection records
where it kept written text in place and where it copied written text into a
declaration it generated, so a name inside a Law's proposition, a Law's
parameter, a parameter named in a contract, a Law named by a proof's `proves`
clause and a refinement type all lead to what was written; a position Clang
reports in generated text that stands for nothing written is not shown.

A name a proof statement uses (`exact p;`, `apply p;`, `rewrite h;`,
`contradiction e;`, the evidence of an omitted case) is not C++. Elaboration
records what it resolved each one to, a proof, a trusted Law or an `assume`
binding, and where that is declared (`elaboration::ResolvedName`), as a
byproduct nothing in the compiler reads; the server navigates and lists
references from those records, and only where the buffer still spells the name
where it was recorded.

`referencesProvider` and `documentHighlightProvider` are answered from the same
units: every open document's unit reports where a name, identified by Clang's
USR, is written in it and in the headers it includes, and a parameter the
projection repeats in several generated declarations counts as the one the
author wrote. Highlights mark declarations, reads and writes.

A workspace index (`lsp::WorkspaceIndex`) reads every other file of the folders
the client opened, and each file a compilation database there lists. It reads
each as an open document of it would be read, several at once at a lower
priority than the editor's requests: by Clang through its projection with its
build's flags, and by the compile as far as elaboration. Files edited, added or removed on disk are read again within 2
seconds. References reach those files, and `workspace/symbol` lists every
declaration an outline would show in the open documents and the index. An open
document always answers as the editor holds it (ARCH-LSP-009), and each pass
that reads files is reported as progress.

Rename (`textDocument/prepareRename`, `textDocument/rename`) rewrites every
place references finds, declarations and a class's constructors and destructor
included, whole or not at all. It refuses, with the reason, a new name that is
no C++ identifier or is a keyword, a place in a file neither open nor indexed,
a place that no longer spells the name, a use a macro's body spells, a C++L
word written inside C++L, and any edit after which the recognizer reads a
file's C++L differently (ARCH-LSP-010). It also refuses a new name that changes what some
name means. Clang reads each file the rename edits before and after: there must be no new
error, and two places must name one thing after exactly when they did before. A name a proof
already uses, and a Law's or proof's name the file already has, refuse it too
(`lsp_rename_test`). Only the files a rename edits are read again, so a file that merely
includes one of them is left to its next compile.

## Proof cache

`--cppl-proof-cache=<dir>` keeps what automation's proof search found, keyed
by the goal and everything its answer depends on, and offers it to a later
search for the same question (`TRUST.md` 32.4, `ARCHITECTURE.md` 71.1). It
saves the search and never the check: every compile still generates every
obligation, and every proof, recalled or found, is put to the kernel for the
goal now asked. A stale, corrupt, foreign or forged entry is refused or
rejected and costs a search. Over every fixture, a compile given the cache it
filled itself writes the same verdicts, diagnostics, trust report, interface,
evidence and object file as without one, and answers from it every search the
first compile recorded (`tests/e2e/proof_cache_corpus.sh`).
`--cppl-proof-cache-stats=<file>` writes how the cache was used; nothing else
mentions it, and the trust report has no cache category. Tests:
`tests/unit/proof_cache_test.cpp`, `tests/unit/proof_cache_invalidation_test.cpp`,
`tests/e2e/proof_cache.sh`, `tests/e2e/proof_cache_corpus.sh`, the
`proof_cache` fuzz target and the cache mutations.

The optional `--cppl-proof-cache-memory=<bytes>` store shares the same
canonical answers between translation units of a single invocation.
`e2e_proof_cache` checks reuse at the exact byte budget, FIFO eviction
one byte below it, an entry larger than the budget, cold starts, changed
contracts and refusal of a false postcondition. The budget limits retained
entry bytes. The index has a separate limit of 4096 entries.
The directory can also take a byte limit with `--cppl-proof-cache-limit`.
It counts pre-existing evidence and skips writes that would exceed the
budget. Neither mode skips the kernel checks or persists a verdict.

The key includes transitive definitions by name and content and their
relative admission order. An unrelated declaration can renumber a
definition without invalidating the proof. A changed premise, a changed
dependency, a different admission order or a template argument that
changes the question prevents reuse. `unit_proof_cache_test` tests these
boundaries, including a weaker assumption under the same name and
incompatible evidence, kernel and core versions.

On the development tree with the cache implementation of `a1359bb5`,
all three `e2e_proof_cache_corpus_*` groups passed. The 238 root, 128
subset and 914 negative cases compare three compilations each, without
a cache, while filling one and on reuse. `e2e_proof_cache` also tests
corruption, stale entries, concurrent publication and both byte budgets.
The directory limit requires cooperating writers. A third party can
supply a valid proof the local search would miss. Reproducing such a
build can require the same cache (`TRUST.md` TCB-CACHE-009).

## Build integration

The installed `CpplVerification.cmake` module tracks headers and the
transitive interface closure. `e2e_incremental_verification` builds four
units, checks a no-op rebuild, changes a provider header, checks that
the independent sibling is untouched and compares the consumer's object
and report byte for byte. It exercises missing interfaces, damaged cache
entries, a false postcondition and recovery. `e2e_trust_report_json`
checks evidence links across units and both report formats.
Incremental scheduling is at translation-unit granularity. Within a unit,
the cache saves proof search only. There is no remote cache. The wider goals remain in
[Scalable Verification](../ROADMAP.md#180---scalable-verification).
