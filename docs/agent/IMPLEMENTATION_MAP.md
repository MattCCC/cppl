# Implementation map

Maps normative rules to the components that must realize them. Component paths
are where the work lands; `docs/ARCHITECTURE.md` explains why the boundaries sit
where they do.

An agent should never be told to read all of `docs/SPEC.md` and implement a
feature. It should be given a feature's rules, its components, and its required
behavior.

## Component vocabulary

[Grammar coverage](GRAMMAR_COVERAGE.tsv) follows each EBNF production in
`docs/GRAMMAR.md` from recognition and AST nodes through semantic analysis,
proof representation, verification and erasure. The `vir` column names
VIR for ordinary and concrete Laws. For `schema` rows it names the
typed `SchemaNode` representation used before lowering to a kernel goal.
General Laws bypass ordinary VIR. Each stage cites a source path and an
identifier. The last field records the reviewed right-hand side, including
alternatives and optional syntax. The memory profile rows apply only within
that profile. Use `cppl-spec-rules grammar` to detect drift and
`ctest -L grammar` in the build tree to run the cited suites.

```text
frontend        compiler/frontend/          recognition, projection, syntax
elaboration     compiler/elaboration/       formal elaboration
obligations     compiler/obligations/       obligation generation, contracts, status, goals
                                            in the words of the source (readable.cpp,
                                            value_names.cpp), the states of a written
                                            proof (generate_states.cpp)
analysis        compiler/analysis/          semantic analysis
automation      compiler/automation/        proof search, evidence
refutation      compiler/refutation/        arithmetic refutation search, untrusted
decomposition   compiler/decomposition/     case and product decomposition
erasure         compiler/erasure/           lowering to ordinary C++
diagnostics     compiler/diagnostics/       failure explanation, structured proof goals
                                            and counterexample search results for CLI and LSP
kernel          kernel/                     trusted proof checking
vir             vir/                        verification IR
```

---

## refinement-types

Manifest: `features/refinement-types.yaml`

Normative sources: `REFINE-*` (SPEC §17), `REFINEOBL-*` (Annex I), `DEP-*`
(SPEC §18), plus `STORAGE-*`, `CALL-*`, `ERASE-*` and `ABI-*` where they apply.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| kernel | Form fixed-carrier families and specialize their predicate at the resolved indices and value. Keep the index requirements separate from the membership premise (DEP-007, DEP-009). | `kernel/derived/family.cpp`, `compiler/obligations/src/contracts_membership.cpp`, `compiler/obligations/src/generate_propositions.cpp` |
| frontend | Recognize refinement declarations, `self`, indexed refinements. Keep the words contextual. Read an index list as the header of the template its family lowers to; a refused family states no predicate, so a probe is found by its refinement type (`Projection::refinement_probe`), never by position. | `compiler/frontend/src/recognizer_laws.cpp`, `compiler/frontend/src/projection_refinements.cpp`, `compiler/frontend/src/template_headers.cpp`, `compiler/frontend/include/cppl/frontend/syntax.hpp` |
| selection offsets | Name a declaration by its offset in the unit's own text. A declaration of another file, which a module brings without its text, gets a value formed from its file and offset that no offset of the unit equals, so it is never read as a refinement, a predicate or a function the unit marks. A declaration a macro of the unit expands to stands where the macro is expanded (REFINEOBL-001, MODULE-001). | `clang/src/refinements.cpp` (`physical_offset`, `offset_elsewhere`) |
| refinement indices | Read the indices of an application from the declaration, alias or expression that writes it, following a type together with its owner and the values its alias template was given. Clang passes over an alias of a reference, and over one whose type carries an attribute, to the type behind it: an owner that names the family in another place than that type stands in gives no index, and the application is refused. A refinement no use leads to, because its base type is a reference or carries an attribute, is refused where it is declared (REFINE-001, REFINE-003, REFINE-015, DEP-002). | `clang/src/refinements.cpp` (`named_refinements`, `exact_index_application`, `named_types`, `value_refinements`, `hidden_refinement_refusals`), `clang/src/written_types.cpp` (`written_element_type`) |
| default indices | Match the generated alias by physical declaration, check each expression for ERASE-019 and complete the typed index list at the declaration before specialization (REFINE-066, REFINE-067). | `clang/src/refinements.cpp`, `clang/src/proof_instantiation_hazards.cpp`, `formal/rocq/CoreDependentRefinements.v` |
| places | Designate storage: a root plus a path of projections. One access resolver, one read, one write. | `vir/include/cppl/vir/place.hpp`, `clang/src/places.hpp` (`Local`, `ResolvedAccess`), `clang/src/access.cpp` (`resolve_access`, `read_place`), `clang/src/writes.cpp` (`BodyLowering::write`) |
| capabilities | Carry `readable`/`writable` as context hypotheses, never as kernel propositions. Gate every dereference. Read what a pointer or a reference designates through an alias, an alias template, a template parameter and `decltype`, with the refinement its spelling names; refuse a spelling that is not followed to its declaration, and a parameter written as an array that the function or its contract names, which is a pointer no contract grants access through. | `vir/include/cppl/vir/capability.hpp`, `compiler/frontend/src/formal_projection.cpp` (`capability_form`), `clang/src/formed_places.cpp` (`resolve_storage`, `pointee_bounds`), `clang/src/refined_pointees.cpp` (`BodyLowering::pointee_type`), `clang/src/written_types.cpp` (`written_pointee`, `spelled_canonically`), `clang/src/access.cpp` (`reference_value_type`), `clang/src/passed_objects.cpp` (`array_parameter`) |
| objects | Owe a refinement stated of a whole record or array of every version of an object tracked member by member: at its initialization, at each assignment, compound assignment, increment and decrement, at a call that writes it, at an unsafe block and at the next statement boundary at the latest; refuse one left default-initialized. | `clang/src/refined_objects.cpp` (`owing_objects`, `owing_in_turn`), `clang/src/places.hpp` (`Local::refinement_owed`), `clang/src/control.cpp` (`lower_statements`), `clang/src/declarations.cpp` (`lower_object`), `clang/src/writes.cpp`, `clang/src/nested_effects.cpp`, `clang/src/selections.cpp`, `clang/src/aggregate_effects.cpp` |
| argument and index steps | Form a braced list a call takes for a record parameter by value or `const&` as a local's initializer is, each member owing its refinement where the element enters it; lower a writing call computing a subscript's index as a step after the object, the element selected at the value it returned owing its bound; record what a call inside an expression writes for the sequencing check (TRUST.md TCB-EFFECT-006). | `clang/src/effect_calls.cpp` (`writes_of`, `braced_arguments`), `clang/src/nested_effects.cpp` (`Walk::call`, `Walk::indexed`), `clang/src/effect_steps.cpp` (`lower_effects`) |
| Ordered writing calls | Bind the return value once, invalidate possible aliases and check object refinements before continuing a comma or braced list. From C++17 form the assignment target, its bounds and a compound read after the right operand (EXPR-019, VERIFIED-040, STORAGE-010). | `clang/src/nested_effects.cpp` (`ordered_operands`), `clang/src/effect_steps.cpp` (`sequence_evaluated`), `clang/src/writes.cpp` (`assignment_operand`), `clang/src/payload_writes.cpp` |
| assigned parameters | Read from a function's definition which reference parameters it assigns for its caller; enter each holding no value in the callee, owed assigned at every return; let a caller hand such a parameter an unassigned local and suppose it assigned after the call (TRUST.md TCB-EFFECT-007). | `clang/src/out_parameters.cpp` (`assigned_parameters`, `assigns_handed`), `clang/src/lowering.cpp` (`extract_body`, `completed`), `clang/src/calls.cpp` (`evaluate`) |
| elaboration | Elaborate the predicate into a formal proposition over the base type. | `compiler/elaboration/src/elaborate_contracts.cpp` |
| obligations | Emit a membership obligation at every semantic crossing. | `compiler/obligations/src/generate_propositions.cpp`, `compiler/obligations/src/contracts_build.cpp`, `compiler/obligations/src/contracts_evaluation.cpp` |
| conditional locals | Split a body into return paths on the condition of a local given a conditional, each arm under its own condition, so a crossing or a call in one arm is owed there although nothing reads the local. Record at the first path beneath the condition what the function returns with the local left open; compose the paths over that value, wherever and in whatever order it reads the locals (VERIFIED-019, VERIFIED-027). | `compiler/obligations/src/contracts_routes.cpp` (`bind_conditional`), `compiler/obligations/src/contracts_build.cpp` (`build`), `compiler/obligations/include/cppl/obligations/contracts.hpp` (`DecidedLocal`), `compiler/automation/src/composition.cpp` (`assemble`) |
| analysis | Track logical versions; invalidate facts on possible-alias mutation. | `compiler/analysis/src/analyze.cpp` |
| automation | Discharge predicates from path facts where possible. | `compiler/automation/src/evidence.cpp` |
| erasure | Erase to the ultimate C++ base representation. | `compiler/erasure/src/erase.cpp` |
| diagnostics | Explain which crossing failed and which predicate was unproven. | `compiler/diagnostics/src/diagnostic.cpp` |

### Required behavior

```text
base -> refinement            requires evidence for the predicate
refinement -> base            requires no proof
refinement -> refinement      requires implication over the same base type
every write                   creates a new logical version and re-establishes
                              the predicate
possible-alias mutation       invalidates facts about earlier versions
refined return                creates a membership obligation on every normal
                              return
refined member or element     preserves the predicate on every construction and
                              write path, at the member's own place, owed where
                              the value enters rather than at the next read
refined whole object          a record or array whose type states a refinement
                              owes it of the value every update of any member
                              leaves, at the update
semantic validity             is recursive: a record is valid when its
                              refinement-bearing subobjects are
refined parameter             supplies the predicate as an entry premise, not an
                              ABI check, recursively for its subobjects
disjointness                  is proved from Clang's resolution only, never from
                              a type-based aliasing argument
erasure                       uses the ultimate C++ base representation
no path                       inserts hidden runtime validation
```

### Crossings that owe an obligation

Every one of these is a crossing; missing any of them is an incomplete
implementation, not a partial one.

```text
local initialization
parameter entry into verified reasoning
function argument binding
return
assignment and compound update
member initialization and member write
array/element write
construction, copy and move
verified call post-state
```

### Interactions

```text
refinement x aliasing            STORAGE-*, MEM-*
refinement x calls               CALL-*, CONTRACTCOMP-*
refinement x members             CLASS-*
refinement x elements            STORAGE-*
refinement x templates           TEMPLATE-*
refinement x virtual dispatch    CLASS-*
refinement x exceptions          EXCEPT-*
refinement x erasure             ERASE-*, ERASEMATRIX-*
refinement x ABI                 ABI-*
refinement x overload erasure    ABI-*, ERASE-*
```

### Existing surface

```text
tests/negative/refinement_types.sh       refinements that must be refused
tests/negative/verified_storage.sh       storage crossings
tests/fixtures/verified_storage.cpp
tests/e2e/braced_arguments.sh            a braced list a call takes, refined members owed
tests/e2e/indexed_calls.sh               an element at the index a writing call returns
tests/e2e/sequenced_calls.sh             bounds, aliases and refinements after a writing call
tests/e2e/conditional_locals.sh          locals given a conditional, read in any order or never
tests/e2e/out_parameters.sh              a local a call assigns for its caller
```

---

## case-analysis

Manifest: `features/case-analysis.yaml`

Normative sources: `CASE-001`–`CASE-010` and `CASE-017`–`CASE-020` (SPEC §20),
`WORD-012` (SPEC §3), `ERASE-016` (SPEC §36), `TCB-DECOMP-*` (TRUST §19).

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| frontend | Recognize `cases` and `decompose` with their arms; a label is an id-expression whose parts may carry template arguments. Project each subject and label as an expression Clang resolves, and request completion of a subject's type so a specialization reached through a reference is instantiated. | `compiler/frontend/src/recognizer_proofs.cpp`, `compiler/frontend/src/projection_declarations.cpp` |
| bridge | Model each resolved type's representation: identity, components and access, template arguments, enumerators at the underlying type's width and signedness, and an unscoped enumeration without a fixed type at the narrowest width and signedness holding them (`unfixed_values`). Refuse bases, unions, reference members and incomplete types by name; mark a member its class keeps private. | `clang/src/types.cpp` (`convert_type`), `clang/src/enumerations.cpp` |
| decomposition | Providers state the partition, each case's discriminator and binders, and which case a Clang-resolved label denotes; nothing else. | `compiler/decomposition/src/scoped_enum.cpp`, `compiler/decomposition/src/structural.cpp`, `compiler/decomposition/src/boolean.cpp`, `compiler/decomposition/src/registry.cpp` |
| elaboration | The one engine: match arms to cases, check exhaustiveness, derive the residual, scope binders, and nest. | `compiler/elaboration/src/elaborate_cases.cpp` |
| analysis | Resolve binder types to a fixpoint for nested statements. | `compiler/analysis/src/analyze.cpp` |
| obligations | Split the goal on each discriminator in turn; the residual branch holds when none does. | `compiler/obligations/src/generate_cases.cpp` |
| kernel | Check projections of abstract nominal values; no representation-specific rule. | `kernel/src/term.cpp`, `kernel/src/types.cpp` |
| erasure | Remove every construct, binder and arm; a split on a runtime path becomes an empty statement, checked as a lowering. | `compiler/erasure/src/erase.cpp` |
| formatter, lsp | Lay arms out canonically; complete labels and binders and show case sites from the compiler's own elaboration. | `compiler/formatter/src/format_arms.cpp`, `src/lsp/src/decomposition_view.cpp` |

A split on a runtime path runs through the same components with these
additions:

| Component | Responsibility | Paths |
| --- | --- | --- |
| frontend | Recognize `cases`/`decompose` at a statement's start in a verified body, word by word C++-first; admit only nested splits and claims in arms; record each claim and omission in its arms as the split's. Project a block per split: marker, subject, labels, and per arm its marker, its binders declared from a never-defined function, and its nested blocks. That function, and the class templates that ask whether the subject's type is complete and name a binder's, are declared before the whole declaration of the verified function, as members where it is one, with no name the program could have. | `compiler/frontend/src/recognizer_statements.cpp`, `compiler/frontend/src/recognizer_settle.cpp`, `compiler/frontend/src/projection_paths.cpp` |
| bridge | Read the subject and labels through the ordinary reads at the versions current there; lower each arm as the path continued through the rest of the body; read an arm binder as the value it names, never as storage. Take a specialization of a class template declared for a split for no function to verify, and such a member for no template of the program's. | `clang/src/path_markers.cpp` (`lower_split`), `clang/src/collect.cpp` (`specialized_template`), `clang/src/proof_instantiation.cpp` (`member_candidates`) |
| analysis | Resolve a split's binder types from the subject type the body lowering recorded. | `compiler/analysis/src/analyze.cpp` |
| elaboration | Match arms by the proof side's rules, substitute each binder by its case's value, and refuse a binder read at a type its case does not bind. | `compiler/elaboration/src/elaborate_cases.cpp` (`convert_split`) |
| obligations | Walk each arm under exactly the proof-side split's facts for its case, after checking every state has exactly one arm; an omission is an omitted-case obligation checked against the path. | `compiler/obligations/src/contracts_conditions.cpp` (`split_path`), `compiler/obligations/src/generate_cases.cpp` |

### Required behavior

```text
a provider              states states, conditions and label meaning only
the residual            is derived by the engine as no named condition holding
an arm                  is present for every case, or its case is omitted by a
                        checked contradiction; there is no wildcard
a binder                is a projection or alias of the existing object
a label                 is resolved by Clang, so an alias, alias template or
                        class template member names the same case
a subject               is one value for the statement; its type must be
                        complete, and C++ instantiates it where it can
a sum and a product     never stand in for each other
the construct           erases completely
a split on a path       reads its subject at the versions current there and
                        continues the path once per arm, under that case's
                        facts; a later write gives the storage a version no
                        case fact describes
every state             keeps its path: exactly one arm each, checked where
                        the path is walked
```

### Interactions

```text
provider x provider, nested              CASE-006
cases x omitted cases                    CASE-004, CASE-011
cases x quantified goals and laws        FORALL-*, LAW-*
subject x templates and aliases          TEMPLATE-*, CASE-002
cases x erasure                          ERASE-*
```

---

## verification-ir

See `features/verification-ir.yaml` for the rules and tests.

| Component | Responsibility | Paths |
| --- | --- | --- |
| Structure | Check local type and operand shapes, distinct Law and proof IDs, nested statement arguments, contract capabilities and both continuations before generation (ARCH-VIR-001). | `vir/src/structure.cpp` |
| Portable scalar modules | Validate typed inputs, reject unsupported semantics, recheck imported proofs and function bodies, preserve explicit assumptions and source mappings (TU-004, TRUSTED-002). | `tools/cppl-vir/`, `compiler/artifact/src/portable.cpp` |
| Whole-module VIR archives | Preserve all fields and identities in canonical bytes, bound decoding and check structure before returning a module (ARCH-VIR-001, ARCH-VIR-002). | `vir/include/cppl/vir/archive.hpp`, `vir/src/archive.cpp`, `vir/src/archive_fields.hpp` |
| Lowering | Diagnose the original position, reject the complete malformed module and preserve the existing checks at each use of a value, effect, path or premise (VERIFIED-001, VERIFIED-003). | `compiler/obligations/src/generate.cpp`, `compiler/obligations/src/contracts_conditions.cpp` |

---

## counterexamples

See `features/counterexamples.yaml` for the rules and tests.

| Component | Responsibility | Paths |
| --- | --- | --- |
| Candidate selection | Try literals, linear solutions and arithmetic boundaries within deterministic limits. | `compiler/automation/src/candidates.cpp`, `compiler/automation/src/model.cpp` |
| Evaluation | Check every premise and the failed conclusion using the modeled operations (CEX-001). | `compiler/automation/src/counterexample.cpp`, `compiler/automation/src/model_values.cpp` |
| Diagnostics | Retain names, values, collection restrictions and unresolved status independently of search success (CEX-002). | `compiler/automation/src/evidence.cpp`, `compiler/driver/src/result_json.cpp` |

---

## math-schemas

See `features/math-schemas.yaml` and [RFC 0049](../rfcs/0049-parametric-laws.md).
The following paths locate existing components and future obligations.
They do not certify coverage.

| Rules | Component and responsibility |
| --- | --- |
| SCHEMA-001 through SCHEMA-014 and SCHEMA-018 through SCHEMA-040 | `compiler/driver/src/math_*.cpp` parses schema inputs, specializes arguments and emits guarded concrete Laws. Audit the entire formation and definedness contract at that boundary. |
| FORALL-003 and SCHEMA-015 through SCHEMA-017 | `compiler/frontend/src/formal_projection.cpp` splits a clause at the formal connectives `==>` and `<==>` outside brackets; `->` stays a C++ token. `compiler/driver/src/math_mode.cpp` lowers recognized Laws without a selector. |
| SCHEMA-066 through SCHEMA-069 | `compiler/driver/src/math_general.cpp` preserves rigid sorts and graph membership. See `tools/math/ports/ObservationBridges.lean` and the Observations module in `tools/math/ports/rocq-bridges.sh`. |
| SCHEMA-001, SCHEMA-002, SCHEMA-066 through SCHEMA-068 | `math_encode.cpp` encodes source nodes as typed slots. `math_typed.cpp` emits structural proofs and explicit substitutions. `evidence_schema.cpp` reconstructs their required goals. `TypedLawReplay.v` relates uniform proofs to arbitrary atom interpretations. |
| SCHEMA-070 through SCHEMA-075 | [RFC 0055](../rfcs/0055-written-proofs-of-mathematical-laws.md). `math_proofs.cpp` turns each proof statement into a claim over the sequent in force and records the steps. `evidence_schema.cpp` replays the steps (`take_steps`, `advance`) and closes the cut by `assumption`. `TypedLawReplay.v` proves `written_sound` and `pure_cut_sound`; `replay_driver.ml` runs the extracted `pure_cut`. |
| SCHEMA-076 | `math_encode.cpp` `collection_notation` turns `Form::Index` and a non-dictionary `Form::Member` into the `at`/`size`/`contains` call both `Encode::expr` and `Elaborator::expression` (`math_expressions.cpp`) then check and encode; `Encode::implicit_witness` picks the witness of a read written without one from `Encode::facts` (branch cases there, named premises from `encode_sequent`), else from `Encode::guards` (`Encode::guarded`, a `guard_witness` the reader's `Witnesses::resolve` in `evidence_definitions.cpp` resolves from its own guard list); `Elaborator::observation` accepts the same reads (`guarded`, `supplies`). |
| SCHEMA-086 through SCHEMA-088 | [RFC 0064](../rfcs/0064-typed-quotients.md). `math_scalar.cpp` `scalar_declaration` keeps a quotient over scalars with a quantifier-free relation scalar; `math_typed_quotient.cpp` handles every other quotient and the lifts over it: `add_typed_quotient_unit` states the equivalence and independence Laws (SCHEMA-096 says what proves them), `quotient_type` writes `(quotient ...)` into the definitions block and returns `(quot k)`. At the reader `evidence_quotient.cpp` holds `TypedDefinitions::read_quotient`, `mark` (equality as `quotient_eq`, refused observations), `bind` (a binder's carrier, and no quotient value in its type), `open` (QR2 and QR4 against the prefix claims, `require_claims`) and `pair_type`; `TypedDefinitions::expand` in `evidence_definitions.cpp` turns `quotient_eq` into the relation and reduces `fst`/`snd` of a typed pair. `check_quantified` in `evidence_schema_types.cpp` admits only an ordinary type for a quantifier's variable (SCHEMA-031), so a quotient value is quantified only over an ordinary carrier. The driver encodes the body of a definition (`Encode::definition` in `math_encode.cpp`) and a term of evidence (`Encode::evidence_term`, SCHEMA-077) with `Encode::representatives` set: `Encode::seen` then gives a quotient value the type of its carrier, as the reader reads both. It is not set for a statement or a relation, where `Encode::construct` in `math_constructions.cpp` builds nothing from a quotient value. |
| SCHEMA-096, SCHEMA-040 | [RFC 0064](../rfcs/0064-typed-quotients.md#claims-by-written-proof). In `math_typed_quotient.cpp` `Declaration::state` handles each claim as a Law of the unit: `Declaration::earlier` looks for the first earlier typed Law whose context, premises and conclusion equal those that `proof::Body::read` has the reader build for the claim; `TypedLaws::conclude` then writes the cut over that Law alone, and `TypedLaws::automatic` proves the claim where there is none. The explanation of the obligation and the refusal say what the claim states. `TypedLaws::publish` makes a proven Law or claim citable by its name. The names: `independence_name` and `Elaborator::run` in `math_elaboration.cpp` reserve them against declarations, `state` refuses an earlier typed Law, and `TypedLaws::claimed` with `beside` in `math_mode.cpp` refuses every other Law of the namespace that the declaration stands in, also for a scalar quotient. |
| SCHEMA-086 through SCHEMA-088 (reference checker) | `TypedLawReplay.v` models a quotient as its carrier with a relation code (`qdecl`, `ldecl`, `quotient_check`: the claims of `equivalence_claims` and `independence_claims`, `qform` for the positions of quotient values) and proves `quotient_check_sound` (every formula is invariant under related representatives), `class_reading`, `pair_components` and `pair_sigma`; `replay_driver.ml` `quotient_law` decodes a Law whose definitions block declares a quotient, with codes of the declarations resolved across blocks, and the earlier typed Laws of either reading as its claims; `quotient_places` refuses before that a value of a quotient that stands where the reader's `TypedDefinitions::mark` and `bind` refuse it, in every node of the statement; `ReplayAudit.v` audits the theorems. The reader parts are `TypedDefinitions::open` in `reduce_schema` and `detail::pair_type` in `infer`. |
| SCHEMA-085 | [RFC 0062](../rfcs/0062-collection-constructions.md). `math_constructions.cpp`: `Encode::construct` checks the operands of a construction call (dispatched in `Encode::encoded` after bound names and definitions); `size_of` and `membership` write `size` and `contains` of a construction over its operands; `Encode::settled` (called by `Encode::operand` on every encoded node) lifts each read of a construction in a comparison, membership or predicate into guarded cases (`Encode::lift`, guard indices moved by `shifted`) and keeps a construction only under an observation or another construction; `Encode::equality` makes `==` with a construction extensional (`extensional`); `implicit_witness` takes the witness of the exact bound (`bound_of`, `witnessed`). For a conjunctive membership guard after map erasure, `stated` matches the entire run of guards and `in_scope` checks that the last one encloses the comparison. The certificate of an observed construction holds only `size`, `at`, `contains` and their guards. |
| SCHEMA-093 | [RFC 0062](../rfcs/0062-collection-constructions.md). `math_constructions.cpp`: `Encode::membership` writes the membership of a sequence as `some` over the index with the read witnessed by its `and` guard; `Encode::construct` checks the definedness of `slice` (`witnessed`), `size_of` and `lift` give its size and read. `math_encode.cpp`: `Encode::operand` admits a construction where `size`, `at`, `contains`, `==` or another construction observes it; elsewhere it is a value (COLLECTION-004), and `construction_term` refuses a slice there. `math_mode.cpp`: the typed-unit classifier takes an unqualified call of `construction_name` in a Law with a domain parameter. |
| COLLECTION-001 | [RFC 0062](../rfcs/0062-collection-constructions.md). `math_constructions.cpp`: `Encode::dependent_read` takes a read whose collection or index reads a construction. `Encode::stated` finds the named witness, case, premise or run of guards that is the bound as `Encode::read_bound` writes it at each guard depth; the read then carries an `awaiting_witness` with that fact. When `Encode::lift` writes the cases of the inner read, `Encode::resolve_reads` joins the bound owed in a case to its condition, names that guard as the witness and refuses a fact inside the comparison. No `awaiting_witness` reaches a certificate, and the reader resolves every guard itself (SCHEMA-076). |
| COLLECTION-002, COLLECTION-003, COLLECTION-004, COLLECTION-005 | [RFC 0062](../rfcs/0062-collection-constructions.md), [RFC 0068](../rfcs/0068-collection-terms.md). `math_parser.cpp` reads `@Seq<T>{...}`, `@Set<T>{...}`, `@Map<K,V>{}` and `{}`. `math_mode.cpp` sends a declaration with one to the typed reading, `TypedLaws::accepts` and `TypedLaws::scalar_declaration` keep its Law off the scalar certificate, and `refuse_literal` (`math_expressions.cpp`) names a literal in a declaration that is no typed one. `math_constructions.cpp`: `Encode::literal_value` types the elements, `empty_of` gives `{}` the type of its context, `typed_literal` refuses one without, and `size_of`, `membership` and `Encode::lift` observe a literal by its elements; `Encode::implicit_witness` marks a bound below a numeral size as evident. `math_collection_values.cpp`: `Encode::expr` makes a construction that nothing observes the collection term it denotes (`Encode::collection_value`, `literal_term`, at most `kTermNodes` nodes). An argument of a Law is applied through `forall_elim` (SCHEMA-067), one of a fact through `Body::close` (SCHEMA-091). |
| COLLTERM-001, COLLTERM-002, COLLTERM-003 | [RFC 0068](../rfcs/0068-collection-terms.md). Reader: `evidence_collection_terms.cpp` `collection_term_type` is the typing judgment, called by `infer_type` and before a term is computed; `bounded_predicate` decides finiteness, `choice_type` decidability; `Witnesses::resolve` (`evidence_definitions.cpp`) scopes the body of `within` under its guard; `evidence_schema_io.cpp` admits up to 64 segments. Writer, not trusted: `evidence_collection_terms_builder.cpp` behind `cppl/artifact/collection_terms.hpp`. Model: `CollectionTerms.v`, audited by `AuditCollectionTerms.v`. Reference checker: `replay_driver.ml` scopes `within` in the skeleton of `gcheck`; a terminal edge whose Law mentions a term, and a quotient Law with a term over a variable or a definition, are left to the native reader. |
| COLLTERM-004, COLLTERM-005, COLLTERM-006, COLLTERM-007, COLLTERM-008, COLLTERM-009, COLLTERM-010, COLLTERM-011, COLLTERM-012 | [RFC 0068](../rfcs/0068-collection-terms.md). `evidence_collection_terms_rules.cpp` `collection_terms`, the one hook at the end of `TypedDefinitions::expand`; what a rule writes is charged to the expansion budget and expanded again through `TermHost` (`evidence_collection_terms_host.cpp`). `sequence_total` computes a size (004), `Rules::read` a read and its canonical witness (005, 012), `Rules::lift` with `liftable` and `evaluated` the cases of a longer read (006), `Rules::sequence` with `split` and `viewed` the normal form (007), `Rules::member` a membership (008, 010), `Rules::equality` an extensional equality (009) and `Rules::lookup` a map read (011). Model: the theorem of each rule is named in the RFC. |
| SCHEMA-027 (value conversions) | `math_encode.cpp` `Encode::conversion` encodes `@Z(e)`/`@N(e)` of a non-numeral by the operand's type (`Encode::type_of`, from `Encode::slot_types` that `bind` records): `toInt` or the value itself, `@N` of an integer refused; `Elaborator::expression` (`math_expressions.cpp`) states the conversion in the projected clause. |
| SCHEMA-094 | [RFC 0067](../rfcs/0067-congruent-reads-in-sequence-equations.md). Reader: `evidence_schema.cpp` `reduce` reads the second bit of a `numeric` slot as the congruent reading (`SequentMode::congruent`); `evidence_scalar.cpp` `Observations::formula` replaces a required equality at a type without a scalar reading by `sufficient_equality`, and `Observations::observe` adds `read_congruences` for each scalar read; `evidence_reads.cpp` `Search::sufficient` takes the paths of the equations in force, the operands of one read or one call (`congruent_operands`) and the exact instances of universal equations in force (`Search::instance`: matched terms typed in the context, the instance computed with `rebase` as `check_instance` computes it and compared with the given side again), charged by nodes to `CongruentReads::steps` for the whole sequent ("congruent equality search limit"); `evidence_quantifiers.cpp` `branches` splits a conjunction only where `opens_universal`. Driver: `math_typed.cpp` `TypedLaws::emit` asks for the congruent slot after the plain scalar reading stopped at such an equality, at its branch limit or at its reading without SCHEMA-068, and keeps it only with imported evidence or a proof from `automation::propose` that the kernel accepted; otherwise the slot is restored and the plain refusal is reported. Model: `TypedLawReplay.v`, section `ReadCongruence` (`sufficient_sound`, `read_congruence`) with `read_witness_irrelevant` and `sufficient_strengthening`, the instances by `premise_instance`; all four listed in `tools/formal/ReplayAudit.v`. |
| SCHEMA-095 | [RFC 0070](../rfcs/0070-boolean-term-cases.md). Driver only. `math_proofs.cpp` `TypedLaws::automatic` calls `proof::Body::generalize` after the direct reading and the arms of an inductive parameter left the Law unproven, and restores claims, obligations and budget when it fails. `math_proof_statements.cpp`: `enclosed` lists the calls, reads, members, choices and matches outside binders, innermost first; one `Body::read` (else `Body::truth_value` per term) keeps those the reader types `boolean`; `Body::generalize` writes the generalization with `abstracted` (the substitution of SCHEMA-080), claims it with `Body::proven`, where `TypedLaws::emit` asks for the `cases` edge and the reader splits the binder (`evidence_inductive.cpp` `Cases::specialize`), or by one nested generalization, and closes the sequent with `Body::close`: the automation, else the `instance` edge through `Body::instantiated` (SCHEMA-091). `Body::settle` proves with `automation::propose` a claim that the scalar reading leaves to the kernel, so a term stands only with every claim proven. `Body::split` names the exhaustiveness fact of a truth value and states it at the term with `Body::instance` when its closing claim fails. No change in `compiler/artifact`, `kernel/` or `formal/rocq`. |
| SCHEMA-097 | [Selecting instances of quantified premises](../rfcs/0050-typed-law-replay.md#selecting-instances-of-quantified-premises). Driver only. `math_proof_selection.cpp` `Body::selected` introduces the binders and the antecedents of the goal (`Body::open`, `Body::antecedent`; an antecedent is a named premise under a name no source can write, so that `Encode::implicit_witness` finds it for a read it guarded), offers each premise that the reader does not read as `all`, then each universal premise as it stands and else its instances (`instances`: each variable of the binder's type, the last first, then `nat_lit` or `int_lit` zero, sixteen kept per binder; the substitution is `artifact::rebase_schema` and `Body::restated` restates a guarded read), and keeps a candidate where `TypedLaws::observable` (`math_typed.cpp`: a trial `numeric` reduction by `artifact::reduce_schema` that claims nothing) reads the selection. It claims the selection with `TypedLaws::emit`, each selected instance with `TypedLaws::conclude` and the reader's `instance` edge (`Terminal::read` carries the terms as read), and the sequent with the `forall_elim` edge that `applied` writes at the binders in scope (`Application::claim`). `Body::settle` requires a proof that the kernel accepts for every one of these claims and `Body::finish` makes the cut. A failure restores claims, obligations, budget and location, and the first failure is reported. Callers: `Body::proven` (`math_proofs.cpp`) for a claim that a body leaves to the automation, and the end of `TypedLaws::automatic` for a Law without a body. No change in `compiler/artifact`, `kernel/` or `formal/rocq`. |
| SCHEMA-098, SCHEMA-099 | [Citing Laws that are no typed claims](../rfcs/0055-written-proofs-of-mathematical-laws.md#citing-laws-that-are-no-typed-claims). Driver only. `math_mode.cpp` files every Law that `mathematical` does not select, with the reason `uncited` gives against a citation, and every Law that is read as mathematical but is no typed claim (`ordinarily`) in `TypedLaws::untyped`. `math_citation.cpp` `TypedLaws::cite` is asked by `Body::inferred`, `Body::close` (`math_proofs.cpp`) and `Body::rewrite` (`math_proof_statements.cpp`) for a name that is no typed claim: it takes the one Law of that name before `TypedLaws::horizon`, reads its text with `parse_concrete` (`math_parser.cpp`) and `concrete_statement` (`math_concrete.cpp`), proves it with `TypedLaws::prove` where the Law has a written proof and else with `TypedLaws::bodiless`, settles it with `Body::settle` and publishes it; a failure restores claims, obligations, budget and names. In `math_concrete.cpp`, `Reading::proposition` and `Reading::value` write out the implicit parts, `Reading::owe` collects the bounds that no condition states, `Reading::guarded` puts them before the part that owes them, and `concrete_statement` makes those of a whole premise or conclusion premises. `TypedLaws::scalar_declaration` (`math_scalar.cpp`) leaves one `exact` of a scalar Law to the typed claim where the scalar certificate does not state the citing Law. No change in `compiler/artifact`, `kernel/` or `formal/rocq`. |
| SCHEMA-008 (which Laws are mathematical) | [Which Laws are mathematical](../rfcs/0055-written-proofs-of-mathematical-laws.md#which-laws-are-mathematical). `math_mode.cpp`: `mathematical` selects a Law by its form or by a proof of one application. `claimed_evidence` finds the evidence of a written proof that only a claim can be, with `frontend::evidence_candidates`. A Law that it finds some for is kept in the unit as a node of `Form::List`; when its turn comes, after the Laws before it are claimed, it is read with `read_law` where one of them is a claim, refused by the reason of `uncited`, or left as written, which `Elaborator::run` skips. The refusals of a bare numeral are in `Encode::encoded` (`math_encode.cpp`) and `math_scalar.cpp`, those of `/` and `%` in `lex` (`math_parser.cpp`), and that of a scalar quotient outside a parameter in `Elaborator::resolve`. |
| SCOPE-001, SCOPE-002, SCHEMA-018 (mathematical declarations) | Driver only. `auxiliaries` in `math_mode.cpp` reads `@def`, `@inductive`, `@structure`, `@quotient` and `@lift` at namespace scope: `frontend::keeps_namespace_scope` tells the brace of a namespace, a linkage specification or an export block from any other. `visible` divides the names of a unit by `frontend::sees` for the namespace a declaration stands in, and `detail::check_scope` (`math_elaboration.cpp`) refuses one that is not seen, in a statement and a declaration (`lower_general`) and in the expressions of a proof (`Body::parsed`, `TypedLaws::add_scalar`), which `drop_own` leaves the names of its own terms. `Elaborator::reserve` keeps the names distinct in the whole unit. `beside` finds the Laws that may not have the name of a claim of a quotient (SCHEMA-040). |
| SCHEMA-100 | [Taking claims from an interface](../rfcs/0050-typed-law-replay.md#taking-claims-from-an-interface). `exported_laws` (`compiler/obligations/src/law_exchange.cpp`) finds the claims that a certificate names with `named_claims` (`compiler/artifact/src/evidence_claims.cpp`, used by the writers alone), and `selected` records the Laws of the unit's own source file first and each claim with all that it names or not at all. `record_laws` (`compiler/artifact/src/interface_laws.cpp`) holds the bounds `kMaxLaws` and `kMaxLawEvidenceBytes`; the Laws that it refuses are named (`ExportedLaws::omitted`, the `omits` lines of the interface, `Imports::omitted`). A certificate does not say whose claim it is, so a record has the name of each Law that it is the claim of (`LawRecord::aliases`, the `also` lines, `claim_of`), each counted against `kMaxLaws`, and `name_claims` takes a claim for a step of the Law whose name it has and of no other. `joined_laws` does the same for a library: first the Laws of the source files of its units, which their interfaces name (`Interface::own`, the `own` lines), then those of headers, each by name, and of two records of one statement the `preferred` one, so that the order of the units changes nothing. `omitted_law` writes the reason of the refusal and `omitted_laws` (`pipeline_diagnostics.cpp`) the warning, which `warn_omitted_laws` gives on a unit and `run_bound_link` (`library_binding.cpp`) on a library. `TypedLaws::recorded` holds the imported records by each of their names. `TypedLaws::bodiless` (`math_exchange.cpp`), which `TypedLaws::add` and `TypedLaws::cite` ask for a Law without a written proof, asks `exchanged` and then `automatic`. `exchanged` reads the records of the name (`issued`), drops those that another of them names, and has `Exchange` issue each claim that is left: `gather` collects the claims that it names, and `issue` writes a certificate with `rename_claims`, reduces it, compares the proposition with the recorded one and adds claim and obligation. Where the parameters, premises or conclusion are not those that `Body::read` gives for the Law, `Attempt::undo` takes everything back. `TypedLaws::take` asks for a Law that `math_mode.cpp` would hand to `add_scalar` or leave to its concrete form. `untaken_claim` (`law_exchange.cpp`) writes the note on a Law that has no typed claim here, in `add_scalar` and in `take_recorded_laws` (`law_evidence.cpp`). No change in the reader, `kernel/` or `formal/rocq`. |
| SCHEMA-077 | `math_proofs.cpp` `Body::inferred` asks the reader for the proposition of a binding without one: `Body::read` (`artifact::expanded_schema`) reads the sequent and the written terms in the reader's form and `Body::stated` instantiates the fact, checking each term's type; for an earlier Law `TypedLaws::concluded` (`artifact::applied_schema`, `evidence_schema.cpp` `instantiate`) returns the instantiated conclusion. `Restated` names the case, the named fact or the guard around the read that states the condition of each guarded read; the body of a collection term is under the guard of its `within`. `encode_sequent` (`math_typed.cpp`) restates an established premise where binders were introduced since (`artifact::rebase_schema`). The claim is the ordinary claim of SCHEMA-070; the reader gains no rule. Where such a proposition observes a quotient value, `state_over_carriers` (`math_carriers.cpp`) has the reader open the whole sequent, with the places of the computed propositions in `SchemaReading::computed` (`TypedDefinitions::open` marks no equality and no observation there; a certificate has no such place), and `add_definitions` keeps only the definitions that the statement still names. `Body::instantiated` claims a Law over quotients as it is written, by the cut over an `instance` claim. |
| SCHEMA-078 | `math_proofs.cpp` `Body::type` reads the annotation of a `let`: a type former, `bool`, an inductive type, a type parameter or a family in scope makes the binding a term, and `refuse_quotient_type` in `math_typed_quotient.cpp` refuses a quotient there (SCHEMA-086). `Body::define` has the reader compare the type of the initializer with the type written (`artifact::expanded_schema`, `SchemaReading::types` and `sorts`) and records the definition; `Body::parsed` reads every later expression through `unfolded`, which substitutes the term, renames the binders the term mentions and reduces an applied function literal. `Body::run` ends the scope of a definition with its body. Nothing is encoded for the binding itself. |
| SCHEMA-079, SCHEMA-080, SCHEMA-081, SCHEMA-082, SCHEMA-083, SCHEMA-084 | `math_proof_statements.cpp` derives each statement from claims and cuts that `TypedLaws::emit` and `TypedLaws::conclude` already emit; no edge, rule or trust is added. `Body::instance` reads a written fact at terms and owes its antecedents; `Body::contradiction` claims the evidence, then `false`, then the goal; `Body::rewrite` abstracts the left side (`abstracted`), proves the rewritten goal with the rest of the body and carries it back with `Body::transport`, which takes implications, negations, conjunctions, disjunctions and quantifiers apart so that every claim is positive; `Body::split` flattens a disjunction into `alternative<i>` cases or claims the exhaustiveness of an inductive type over `match` projections, checks coverage (CASE-004) and proves each arm as an implication through `Body::proceed`; `Body::decompose` introduces the variables of an existential and the conjuncts as named facts. `math_proofs.cpp` `Body::proceed` dispatches them. |
| SCHEMA-089, SCHEMA-090, SCHEMA-091, SCHEMA-092 | Driver side of RFC 0066 (reader side: the two edges in `compiler/artifact/src`, interface in the RFC). `math_proof_induction.cpp` `Body::induction` builds the motive from the goal and the facts about the subject, proves its base and step through the arms (`Body::proceed`, the hypothesis an unnamed fact) and closes `forall x, motive` with the `induction` edge through `TypedLaws::conclude` and its `Terminal`. `math_proofs.cpp` `Body::close` compares the goal with a fact's instance as substituted, else as the reader reads it (`Body::computed`), and falls back to `Body::instantiated`, the `instance` edge at the written terms, when the automation does not prove it; `Body::settle` proves a claim of the scalar reading at once, so that one it cannot prove falls back too; `Body::concluding` and `Body::spelled` give the written form of an earlier Law's conclusion and of an inferred binding (`Body::readable`), which `rewrite`, `cases`, `decompose` and `induction` read. `Body::split` treats `bool` as `true`/`false`. |
| SCHEMA-007, SCHEMA-018, GRAMMAR 3.1 | `TypedLaws::automatic` in `math_proofs.cpp` proves a Law without a body: the direct reading with a `match` on an inductive binder opaque to the scalar reading, then `induction` on each binder of an inductive type the Law reads (an enumeration splits into its constructors in `Body::induction`), then the scalar reading. `TypedLaws::emit` in `math_typed.cpp` offers the `cases` edge only for a binder the sequent reads or a leading binder of the goal. `bind_name` in `math_elaboration.cpp` refuses every shadowing binder at its token. `lower_general` in `math_mode.cpp` refuses each malformed declaration once at its own token and reads on; the unit stays refused. |
| SCHEMA-006, SCHEMA-009, SCHEMA-026, SCHEMA-029, SCHEMA-067 | `math_instances.cpp` proposes applications of universal hypotheses after definition expansion. `SelectionReplay` in `evidence_quantifiers.cpp` rebuilds the selected facts and the equality links in the current telescope. |
| SCHEMA-010, SCHEMA-029, SCHEMA-031 | `Reduction` in `evidence_schema.cpp` reads two finite indices of one type and the equation of their values as one atom (`restricted`, `carriers`), links the indices of each value equation in scope (`relate`) and closes an index equality through a chain of value equations. `TypedLawReplay.v` proves `restricted_by_value`, `finite_index_by_value`, `finite_index_congruence`, `finite_index_transport` and, for subtype carriers, `restricted_carrier` and `restricted_carrier_guard`. |
| SCHEMA-029, SCHEMA-060, SCHEMA-074 (equalities that the premises state) | [RFC 0050](../rfcs/0050-typed-law-replay.md#equalities-that-the-premises-state). Reader: `Relations::extensional` in `evidence_relations.cpp` takes for the equality of two sequences the universal premise that states equal reads under both bounds (`below`, `inside`), beside the one over conditional values (`read`), with the sizes from `path` or from one sized type. `Reduction::state` in `evidence_schema.cpp` records the equations that an assumption in force can give, `concluded` puts an antecedent in force for its own conclusion, and `sufficient` joins an equation to its sufficient condition where one of them gives it. Driver: `Body::close` in `math_proofs.cpp` closes a goal by a fact without terms with the `assumption` edge where the automation does not prove the claim. `TypedLawReplay.v` proves `collection_sequence_guarded`, `sequence_check_sound`, `required_sound`, `stated_sequent_sound` and `assumption_required`; `whole_sequence` in `replay_driver.ml` decodes such an equality for `sequence_check` and leaves to the reader a Law whose premises can state the sequences or their sizes otherwise (`inert`). |
| SCHEMA-015, SCHEMA-068 | `listed_premises` in `math_mode.cpp` selects a Law over mathematical domains or Boolean parameters whose `expects` has a top-level comma, so the parser reads ordered premises instead of the C++ comma operator. `numeric`, `calculated` and `scalar_claim` in `math_typed.cpp` choose the first-order reading for strict order, literals and `toInt` only when the structural one does not prove the Law. |
| SCHEMA-007 | `Cases::specialize` in `evidence_inductive.cpp` splits a `boolean` slot into `decide(top)` and `decide(bottom)`; `TypedLaws::emit` in `math_typed.cpp` offers the `cases` edge for a `bool` parameter as a trial. `TypedLawReplay.v` proves `boolean_cases`, `boolean_decisions` and `boolean_case_split`. |
| SCHEMA-076, SCHEMA-068, SCHEMA-012, SCHEMA-029, SCHEMA-027 | `TypedLawReplay.v` models the guard scoping of `Witnesses::resolve` (`gcheck`, `genter`, `gnegation`) and proves `guard_reads_sound`; for the reader rules of observed calls, quotient calls, rigid congruence and conversions it proves `observed_call_witness`, `quotient_call_slots`, `congruence_derivable_sound` and `integer_conversion_embedding`. `ReplayAudit.v` audits `guarded_read_execution_sound`. |
| SCHEMA-007, SCHEMA-076, SCHEMA-029 | `replay_driver.ml` decodes three typed readings for the extracted checker: a `cases` Law over propositions, `bool` parameters and predicates of them (`case_split_check`: the split of `Cases::specialize`, aligned with the goal by `pure_check`), every read with a guard witness whose collection and index are not themselves read (`gcheck` over the scope skeleton of `Witnesses::resolve`; the witness of any other read is left to the native reader), and a direct Law over finite indices of natural bounds (`index_check`: indices linked through the equations of their values). `TypedLawReplay.v` proves `case_split_check_sound` and `index_check_sound`; `ReplayAudit.v` audits `case_split_execution_sound`. |
| SCHEMA-089, SCHEMA-091 | Reader side of RFC 0066: `evidence_terminal.cpp` `check_induction` requires a goal `all(T, P)` over `natural` or a chain type (`chain`: a constant and a successor that types back to `T`), builds the base `P[zero]` and the step `all(T, P ==> P[succ(ref c)])` by `detail::rebase` and finds both among the premises, raw or after `TypedDefinitions::expand`; `check_instance` substitutes each term into the premise's binders, checking its type with `infer_type`, and compares the result with the goal, raw or after `TypedDefinitions::expand` too. `reduce_schema` in `evidence_schema.cpp` dispatches the two edges after the steps (`terminal_edge`). `TypedLawReplay.v` models both (`induction_check`, `instance_check`, `terminal_check` after `steps_run`) and proves `terminal_check_sound`; `replay_driver.ml` `terminal` decodes the edges for the extracted checker, each operation, relation and constructor by its operands, closed or not; `ReplayAudit.v` audits the soundness theorems. |
| FORALL-001, SCHEMA-009 (unread binders) | `Search::fill` in `math_instances.cpp` completes an instance whose conjunct does not read every binder of its premise with the first Law parameter of the binder's type, only for a type closed in the Law's context; the reader checks each argument's type as for any selected instance. |
| SCHEMA-008, SCHEMA-015, SCHEMA-016 | `math_mode.cpp` maps parser offsets through the frontend token stream. `buffer_compile.cpp` retains the first recognition for the editor when the pipeline erases general Laws. The editor joins the original names with the compiler verdicts. |
| SCHEMA-009, SCHEMA-021, SCHEMA-067 | `Substitution::infer_component` in `evidence_schema.cpp` follows a matched family reference and collection type positions. Recheck the complete specialized signature, including lengths and family indices. |
| SCHEMA-009, SCHEMA-010, SCHEMA-026, SCHEMA-031 | [RFC 0052](../rfcs/0052-finite-index-domains.md) uses `evidence_quantifiers.cpp` and `math_witness.cpp` for independent quantified subgoals, supplied applications, fresh witnesses in conjunctive premises, typed pair instances, scoped domains and symbolic emptiness with natural zero and unit bounds, `remove_unused_binder` in `evidence_schema.cpp` for constant bodies and `evidence_scalar.cpp` for bounded existential replay, including observations of the bound index as universally quantified values under the witness (SCHEMA-068). |
| SCHEMA-019 through SCHEMA-024, SCHEMA-028, SCHEMA-031, SCHEMA-066 | [RFC 0051](../rfcs/0051-family-and-structure-telescopes.md) and [RFC 0053](../rfcs/0053-parametric-collections.md) require ordered arguments in `math_parser.cpp` and `math_typed.cpp`, independent type and guard reconstruction in the artifact reader and constructive interpretation in `TypedLawReplay.v`. |
| SCHEMA-041 through SCHEMA-062 | `tools/math/` owns extraction, provenance, candidates and model work. Each source representation needs its own checked bridge. |
| SCHEMA-063 through SCHEMA-065 | `tools/math/native/terms.cpp` locates proof material. Existing independent replay in `tools/cppl-recheck/main.cpp` checks concrete evidence. General reconstruction and end-to-end binding to source declarations remain open. |

## written-proofs

See `features/written-proofs.yaml` for the rules and tests.

| Component | Responsibility | Paths |
| --- | --- | --- |
| Recognition | Keep the words contextual, check clause order and require a body for a proof. Refuse a clause a Law or a proof does not take where it stands and go on after the declaration. Separate the arguments of a proof at the commas that no list of template arguments holds; two of them may compare, so only a list that cannot be two comparisons is one argument. | `compiler/frontend/src/recognizer_laws.cpp`, `compiler/frontend/src/recognizer_proofs.cpp`, `compiler/frontend/src/template_headers.cpp` (`arguments_end`) |
| Elaboration | Resolve source types including quantified arguments after implications. Keep local evidence in its lexical scope. | `compiler/elaboration/src/elaborate_statements.cpp` |
| Proof bindings | Delimit a `let` annotation by the first `=` outside brackets and no part of `<==>` (PROOF-017). Compute the proposition of `let h = e;` from the evidence at its arguments, restated across induction arms, and check it as a written one (PROOF-018). Read `let s : @D = init;` as `init` in every later statement of its block: the projection declares `s` as a parameter of type `D` there and probes `init` with a `<probe>_type` function giving `D`, and elaboration compares the types and substitutes `init` as an alias (PROOF-019). | `compiler/frontend/src/recognizer_proofs.cpp`, `compiler/frontend/src/projection_declarations.cpp`, `compiler/elaboration/src/inferred_bindings.cpp`, `compiler/elaboration/src/elaborate_statements.cpp` |
| Complementary comparisons | Read a comparison of two integers as the order it states (a false comparison its complement, `a > b` as `b < a`) when converting evidence; build the conversion as a closed linear-arithmetic lemma over two variables, instantiated at the operands (PROOF-020). | `compiler/obligations/src/generate_evidence.cpp` |
| Applications | Instantiate a universal while preserving every preceding implication. Check argument definedness and any premises needed for a binding. | `compiler/obligations/src/generate_evidence.cpp`, `compiler/obligations/src/generate_cases.cpp` |
| Proof statements | Lift free references past goal binders. Consume premises once in order. A rewrite argument from a nested goal must be independent of its local binders. `exact` establishes the premises before its evidence's conclusion in scope, as `let` does (PROOF-016). A refusal names the clauses of the Law it does not establish and calls evidence what its author declared it, a Law's body included; neither reaches evidence (CONTRACT-024, LAW-001). | `compiler/obligations/src/generate_proofs.cpp`, `compiler/obligations/src/generate_exact.cpp`, `compiler/obligations/src/generate_inference.cpp`, `compiler/obligations/src/generate_rewrites.cpp`, `compiler/obligations/src/law_evidence.cpp` |
| Quantified equality | Check the arguments and premises in scope before rewriting the entire quantified proposition. Preserve the inner reading when evidence needs a local binder. | `compiler/obligations/src/generate_rewrites.cpp`, `compiler/obligations/src/generate_cases.cpp` |
| Formal judgments | Construct evidence indexed by its goal and local context. Use checked pure results in partial-correctness proofs. | `formal/rocq/ProofJudgments.v`, `formal/rocq/Hoare.v`, `formal/rocq/AuditFoundations.v` |

## checked-contradiction

Manifest: `features/checked-contradiction.yaml`

Normative sources: `CASE-004`, `CASE-005`, `CASE-011`–`CASE-016` (SPEC §20.2,
§20.6), `VERIFIED-023`, `VERIFIED-045` (SPEC §12.7), `WORD-002`, `WORD-010`,
`WORD-011` (SPEC §3), `ERASE-016` (SPEC §36).

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| frontend | Recognize `contradiction evidence;` at a statement's start in a proof body, and `omit label by contradiction evidence;` inside `cases` only where a label followed by `by` comes after `omit`. Read the statement after `by` with the ordinary statement parser. In a function body, read `contradiction name;` or `contradiction name(...);` at a statement's start as a claim only when the unit uses the word nowhere else outside laws and proofs, and only in a verified body; warn when C++ keeps it. Erase a claim's words and keep its `;`, and give Clang a block of marker declarations where it stood. | `compiler/frontend/src/recognizer_settle.cpp`, `compiler/frontend/include/cppl/frontend/syntax.hpp`, `compiler/frontend/src/projection_paths.cpp`, `compiler/erasure/src/erase.cpp` |
| bridge | Read a claim's block as the end of its path, its arguments at the versions current there, and nothing after it on that path. | `clang/src/path_markers.cpp`, `clang/include/cppl/clang/ast.hpp` |
| elaboration | Resolve an omission's label through the same path as an arm's, so a case is accounted for exactly once. Resolve a claim's evidence name to a proof declaration, reporting a name no proof declares once, where it is written. Refuse a verified body that did not read every claim written in it. | `compiler/elaboration/src/elaborate.cpp` |
| vir | Carry `ContradictionStep` and mark an omitted `CaseArm` explicitly, never by its shape. Carry a claim as `PathContradiction`, a path end with no value. | `vir/include/cppl/vir/module.hpp`, `vir/include/cppl/vir/expr.hpp` |
| kernel | `False` with no introduction rule; falsity elimination closes any goal from evidence for it; linear arithmetic concludes `False` from facts alone. | `kernel/include/cppl/kernel/proposition.hpp`, `kernel/include/cppl/kernel/proof.hpp`, `kernel/src/check.cpp`, `kernel/src/linear.cpp` |
| obligations | State the named evidence and every standing premise, refute them into `False`, eliminate that into the goal, and record each omission as an obligation of its own with an origin-bearing identity. Keep every standing premise at the current depth. State a claim as a partial-correctness condition, the path's facts closed over `False`, and build its evidence by the same refutation once the proofs are lowered; a claim that cannot be given evidence carries its refusal. | `compiler/obligations/src/contradiction.cpp`, `compiler/obligations/src/generate_cases.cpp`, `compiler/obligations/src/contracts_conditions.cpp`, `compiler/obligations/include/cppl/obligations/obligation.hpp` |
| refutation | Propose certificates; never decide. | `compiler/refutation/src/refute.cpp` |
| automation | Submit an impossibility's own evidence and nothing else, never a strategy's, and a claim resting on a callee only once that callee is proven; name each origin in its own diagnostic. | `compiler/automation/src/evidence.cpp`, `compiler/automation/src/composition.cpp` |
| driver | Count omitted cases and impossible paths apart from laws and from each other. | `compiler/driver/src/pipeline.cpp`, `compiler/driver/src/driver.cpp` |
| formatter, lsp, editors | Lay out an omission as one line; present it as omitted, not as an arm. The grammar colors only the whole omission form; the server reports each `contradiction` keyword the recognizer read as a semantic token, a claim only once the compile of the whole unit recognized claims. The evidence a claim or an omission names leads to its declaration, from elaboration's record of what it resolved the name to, never from a lookup of the server's own. | `compiler/formatter/src/format_arms.cpp`, `src/lsp/src/decomposition_view.cpp`, `src/lsp/src/semantic_tokens.cpp`, `src/lsp/src/proof_names.cpp`, `src/lsp/src/server.cpp`, `editors/shared/cppl.tmLanguage.json`, `editors/neovim/syntax/cppl.vim` |

### Required behavior

```text
contradiction            is established from the premises alone, before the
                         goal is considered; a goal that merely follows
                         establishes nothing
an omitted case          is checked under its own discriminator, residual
                         cases included
standing alternatives    require checked evidence for each branch. If the
                         linear certificate search fails, scoped_evidence
                         proves that the named equality implies False. The
                         refutation still applies it to the written evidence.
a missing arm            is non-exhaustive, never an intentional omission
a failed search          is an unproven claim, never an impossibility
an omission              is an obligation of its own: origin OmittedCase, its
                         own identity, goal and kernel-checked evidence
an impossible path       is an obligation of its own under ImpossiblePath; it
                         and an omission never share an origin, identity,
                         diagnostic or report line
a claim on a path        is checked against every fact of the path and ends it;
                         nothing after it on that path owes anything
a claim's evidence       is only the contradiction written for it, and waits
                         for every callee postcondition it rests on
omit, by, contradiction  stay ordinary names outside their grammar positions,
                         and a claim's spelling stays C++ wherever the word
                         means anything else in the unit
the construct            erases completely; a claim leaves its `;`
```

### Interactions

```text
omission x every decomposition provider    CASE-*, TCB-DECOMP-*
contradiction x quantified goals           FORALL-*
contradiction x structured goals           CASE-014, TCB-CORE-017 (any goal, by falsity elimination)
premises x quantifiers introduced later    PROOF-*
words x ordinary C++ identifiers           WORD-*, CXX-*
omission x erasure                         ERASE-*
claim x control flow and erasure           ERASE-016
claim x loops and verified calls           VERIFIED-014, LOOP-*
```

### Existing surface

```text
tests/fixtures/omitted_case.cpp           accepted omissions, and the accepted half of the matched pair
tests/fixtures/contradiction.cpp          the statement under flat and structured goals
tests/fixtures/contradiction_alternatives.cpp  alternatives in proofs, omissions and runtime paths
tests/negative/contradictions.sh          every rejection, written out in tests/fixtures/negative/
tests/unit/contradiction_test.cpp         evidence shape, corruption, and the two origins
tests/kernel/adversarial_kernel_test_falsity.cpp  falsity elimination and how False may be established
tests/fixtures/impossible_path.cpp        claims across branches, loops, calls, versions and an unbraced if
tests/fixtures/contradiction_as_a_cpp_name.cpp  the claim's spelling kept as a C++ declaration
tests/fixtures/contradiction_named_by_a_header.cpp  the same, with the word named only by a header
tests/e2e/impossible_path.sh              claims counted, program run, erasure to an empty statement
tests/negative/impossible_paths.sh        every refused claim, written out in tests/fixtures/negative/
tests/unit/lsp_semantic_tokens_test.cpp   editor coloring of claims, including one a header makes C++
tests/unit/lsp_proof_names_test.cpp       a claim's and an omission's evidence, navigated as the compiler resolved it
```

A grammar cannot tell whether the unit gives `contradiction` another meaning,
so it leaves the runtime form uncolored rather than color a C++ declaration.
The language server colors it instead, from the recognizer's positions in the
buffer as written, and only once the compile of the whole unit, which sees its
headers, has recognized claims.

---

## trust-propagation

Manifest: `features/trust-propagation.yaml`

Normative sources: `TRUSTED-001`–`TRUSTED-010` (SPEC §27), `PROOFSRC-005`,
`PROOFSRC-006` (Annex H), `STATUS-002`, `STATUSPROMO-002` (SPEC §38, §39),
`INTERACT-020` (Annex V.14); `TRUST.md` §25, §35, §36.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| trust model | Classify checker, correspondence, runtime, artifact reuse and reporting dependencies once for both reports (TCB-LAYERS-001). | `compiler/driver/src/trust_model.hpp`, `compiler/driver/src/trust_report.cpp`, `compiler/driver/src/trust_report_text.cpp` |
| report | Link claims by inventory position to checked evidence, unit-local VIR IDs and reachable definitions. List possible external runtime boundaries with the scan scope and completion state. | `compiler/driver/src/claims.cpp`, `compiler/artifact/src/portable.cpp`, `clang/src/runtime_domain.cpp`, `compiler/driver/src/trust_report.cpp` |
| elaboration | Resolve an evidence name to a premise first, then an unambiguous proof or Law. Resolve class members in their own class. | `compiler/elaboration/src/elaborate_statements.cpp`, `compiler/elaboration/src/elaborate_contracts.cpp` |
| vir | Distinguish an ordinary `LawRef`, a `TrustedLawRef` and a proof reference. | `vir/include/cppl/vir/module.hpp` |
| obligations | Collect the trusted laws a proof names and those of every proof it uses; lower each use to the hypothesis for its law; close the evidence over them; discharge a used proof's premises with the user's own hypotheses; close an omission's evidence over its proof's premises, and a runtime path claim's over those of the proof it names; refuse a law with no stated proposition. | `compiler/obligations/src/generate.cpp`, `compiler/obligations/src/generate_evidence.cpp`, `compiler/obligations/include/cppl/obligations/obligation.hpp` |
| status | Require an explicit Law declaration with no proof dependencies for TRUSTED. Check the same identity in the closure and both publication paths. Accept evidence only for the goal under exactly the premises the verdict retains. | `compiler/obligations/include/cppl/obligations/status.hpp`, `compiler/obligations/src/status.cpp` |
| automation | Check written evidence relative to its premises; never suppose a trusted law in a strategy. Accept a partial contract's condition relative to its premises, since its evidence is never composed into another's, and a stage only outright. | `compiler/automation/src/evidence.cpp`, `compiler/automation/src/composition.cpp` |
| trust closure | Give every proven claim its closure and the proven claims its proof uses directly (Annex C.2); join contracts across verified calls to a fixed point; report every unattributable dependency as a fault. | `compiler/obligations/include/cppl/obligations/trust.hpp`, `compiler/obligations/src/trust.cpp` |
| driver | Fail the build on a fault or a proven claim without a closure; print closures, the split per category, and unused trusted laws. | `compiler/driver/src/pipeline.cpp`, `compiler/driver/src/driver.cpp` |

### Required behavior

```text
a Law in a proposition           states its claim and owes its requirements
an ordinary Law used as evidence needs an established proof with all its premises
a recorded Law                    requires local trusted premises and a kernel recheck
a trusted law named as evidence   makes the proof relative to it; the kernel
                                  checks the claim under exactly its premises
a verdict                         never names fewer premises than its evidence
                                  was checked under, nor more
a proof using a proof             rests on every law the used proof rests on
an omitted case                   rests on every law of the proof it is in
a runtime path claim              rests on every law of the proof it names
a contract                        rests on its body's obligations and on every
                                  contract it calls, to a fixed point
a trusted law's premise           is still owed where the law is applied
a trusted law                     is a premise only where a statement names it
an ambiguous evidence name        is refused, never resolved by preference
a law with no stated proposition  cannot be named as evidence
a trusted law                     is TRUSTED, never counted as proven
a dependency no claim accounts for, or a proven claim with no closure,
                                  is an internal error
a unit with no trusted law        reports none, and every existing line keeps
                                  its meaning
```

### Interactions

```text
trusted law x written proofs and proof chains     TRUSTED-006, PROOFSRC-006
trusted law x apply over an expects premise       TRUSTED-007, PROOFSRC-005
trusted law x contradiction and omitted cases     TRUSTED-008, CASE-011, CASE-012
trusted law x runtime path claims                 VERIFIED-023, CASE-016
trusted law x verified-call composition           TRUSTED-002 (TRUST.md 35)
trusted law x circular proofs                     PROOFSRC-007
trusted law x several translation units           TCB-TRUST-005
trusted law x erasure                             ERASE-*
```

### Existing surface

```text
tests/fixtures/trust_closure.cpp          every accepted use, and the accepted half of the matched pair
tests/e2e/trust_closure.sh                the whole closure section, determinism, two units, erasure
tests/negative/trusted_dependencies.sh    every rejection, written out in tests/fixtures/negative/
tests/unit/trust_closure_test.cpp         contract propagation, cycles, and every fault
tests/unit/verdict_test.cpp               the verdict gate under premises
```

A trusted law admitting a memory proposition (`TRUSTED-003`) is elaborated
apart from laws (`vir::MemoryAssumption`), since it has no kernel proposition;
the obligation layer gives it an identity (`TrustedMemoryAssumption`), the trust
closure carries it, and the driver reports it TRUSTED. An entry request
(TRUSTED-010) binds the declaration in `elaborate_contracts.cpp`.
`Conditions::check_memory_use` generates its domain, premise and prefix
obligations. `coverage_memory.hpp` independently reconstructs them.
`close_trust` propagates the applications and marks named assumptions used.
`convert_dependent_parameters` retains ordered
membership applications. In `generate.cpp`, `range_dependent_parameters`
checks their indices and restricts the premise and extent obligations.
Evidence lookup counts memory Laws alongside proofs and other trusted Laws
before deciding whether the unique global candidate is usable.

Not built: carrying a closure across translation units through proof artifacts.

---

## cpp-integration

Manifest: `features/cpp-integration.yaml`

| Component | Responsibility |
| --------- | -------------- |
| C++ modes | `frontend/src/words.cpp` uses the effective standard for erased names. `projection_declarations.cpp` emits the case templates only for proofs with splits. `tests/architecture/cpp_coverage.awk` checks the mode matrix against CTest. |
| C clients | `options.cpp` classifies C standards for the driver, header erasure and compile database. `driver.cpp` keeps native C inputs outside C++L evidence. `header_erasure.cpp` reads each language with its own standard. |
| Driver | `compiler/driver/src/target.cpp` asks Clang for the effective target and language, binds RTTI and C++ exception modes to interface identity and checks the WebAssembly data model before verification. |
| Objective-C++ | `target.cpp` reads the Apple deployment triple from Clang's compile job. `interface_io.cpp` binds it to evidence. `driver.cpp` records the effective Objective-C++ inputs for `trust_report.cpp` and `trust_report_text.cpp`. |
| Clang bridge | `clang/src/runtime_domain.cpp` records possible native entry points separately from outgoing calls and Objective-C messages. Clang owns linkage, layout, calling conventions and foreign declarations. |
| Proof automation | `compiler/automation/src/boolean_cases.cpp` can split a negated equality guarding a computed machine value of the same type. Each branch still needs kernel evidence. |
| Runtime | `tests/fixtures/interop` uses installed JNI and Node-API headers or freestanding Wasm function imports and exports. Foreign handles stay in the unchecked glue. |
| Assembly and OS APIs | `clang/src/unsafe.cpp` invalidates reachable storage and refuses untracked parameter changes and unmodeled assembly exits. The runtime domain records the operations as unchecked. |
| FFI contract checker | `tools/cppl-vir/native.cpp` resolves prototypes and definitions with Clang. `binding.cpp` compares the complete request, replays the model and checks native bytes and symbols. |

---

## unsafe-boundary

Manifest: `features/unsafe-boundary.yaml`

Normative sources: `UNSAFE-001`–`UNSAFE-005` (SPEC §26), `BOUNDARYEX-010`
(Annex O.12), `INTERACT-018` (Annex V.13); GRAMMAR §22, §23; `TRUST.md` §26,
§35, §36.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| recognizer | Read an unsafe block and an unsafe declaration, decided C++-first once the unit is read; refuse `unsafe` with `verified` or `pure`, a contract on an unsafe function, one outside namespace scope, and proof syntax inside a block. | `compiler/frontend/src/recognizer_settle.cpp`, `compiler/frontend/include/cppl/frontend/syntax.hpp` |
| projection | Blank the keyword; open each block of the analysis text with a marker declaration named where `unsafe` was written. | `compiler/frontend/src/projection.cpp` |
| bridge | Never lower a block: give every place it may reach an unknown version, widen what any block names to escaped and unconfined, revoke capabilities on the path after it, refuse control leaving it and a parameter it may rebind unfollowed; record it as an `UnsafeRegion`. | `clang/src/unsafe.cpp`, `clang/src/lowering.cpp` (`extract_body`), `clang/include/cppl/clang/ast.hpp` |
| calls that run unsafe code | Decide which functions may run a block, by what they call, dispatch to, destroy and initialize, to a fixed point, and by the record of another unit's interface; what a call leaves such code an address of; and, with the one function a block uses, what may have changed where the call stands, in a full-expression that does not order it too. Keep why a version is unknown in a table beside the body, for the note of a claim that fails. Every `Call` is formed behind `unsafe_call_refusal` and `ended_capability`, so a new way to form one asks both. | `clang/src/unsafe_effects.cpp` (`UnsafeEffects`), `clang/src/unsafe_calls.cpp` (`unsafe_effect`, `begin_unordered`), `clang/src/object_parts.cpp`, `compiler/driver/src/interface_io.cpp` (`recorded_functions`), `compiler/obligations/src/status.cpp` (`lost_facts`) |
| elaboration | Convert regions; resolve unsafe functions by identity; refuse one as verified, as pure, or as a callee outside a block, and a pure function holding a block. | `compiler/elaboration/src/elaborate.cpp` |
| obligations | Revoke call capabilities after a region, at the loop head too; record each region on its contract. | `compiler/obligations/src/contracts_conditions.cpp`, `compiler/obligations/src/contracts_evaluation.cpp`, `compiler/obligations/include/cppl/obligations/contracts.hpp` |
| trust closure | Join regions across verified calls to a fixed point; give path and case claims of a body the regions of its contract. | `compiler/obligations/src/trust.cpp`, `compiler/obligations/include/cppl/obligations/trust.hpp` |
| driver | List every boundary and every claim resting on one; never count such a claim assumption-free; fail on a region it cannot name. | `compiler/driver/src/pipeline.cpp`, `compiler/driver/src/driver.cpp` |
| erasure | Blank the keyword, keep the block and the function. | `compiler/erasure/src/erase.cpp` |
| editors | Color the keyword once the compile recognized the boundary; offer the declaration specifier. | `src/lsp/src/semantic_tokens.cpp`, `src/lsp/src/server.cpp`, `src/lsp/src/completion.cpp` |

### Required behavior

```text
an unsafe block             establishes no fact; what it may reach is unknown
                            after it and keeps no refinement
a local an unsafe block     is reachable from every unsafe block of the body
names
a call that runs an unsafe  changes what a block at its place would, wherever
block                       it runs, before its postcondition holds
storage handed to unsafe    is reachable from every later block and every later
code                        call that runs one
a capability                does not survive an unsafe block, nor such a call
control                     passes through an unsafe block
an unsafe function          is not verified, not pure, states no contract, and
                            is called from a verified path only in a block
a claim resting on a block  is listed with every block, never assumption-free
an unsafe block             is not a trusted assumption
a unit using `unsafe` as a  keeps every block and declaration ordinary C++
name
```

### Interactions

```text
unsafe x refinement types              UNSAFE-003, TCB-UNSAFE-003
unsafe x storage and aliasing          UNSAFE-005, TCB-UNSAFE-002
unsafe x memory capabilities           VERIFIED-043, TCB-UNSAFE-003
unsafe x loop invariants               INTERACT-018
unsafe x runtime path claims           VERIFIED-023, UNSAFE-004
unsafe x verified-call composition     TCB-REPORT-005, VERIFIED-042, TCB-UNSAFE-004
unsafe x pure                          PURE-005, UNSAFE-002
unsafe x trusted                       SPEC §26.1, ARCH-UNSAFE-001
unsafe x erasure                       ERASE-003
```

### Existing surface

```text
tests/fixtures/unsafe_boundary.cpp                every accepted use
tests/e2e/unsafe_boundary.sh                      the whole unsafe section, determinism, two units, erasure
tests/negative/unsafe_boundary.sh                 every rejection, written out in tests/fixtures/negative/
tests/negative/unsafe_reach.sh                    what a call that runs a block may change, with the accepted twins
tests/fixtures/equivalence/unsafe_boundaries.cpp  erasure against a hand-erased twin
```

Not built: an unsafe member function, which is refused rather than recognized.

---

## mathematical-integers

Manifest: `features/mathematical-integers.yaml`

Normative sources: `CXXTYPE-004` to `CXXTYPE-008`, `CXXTYPE-011` to
`CXXTYPE-016` (SPEC §19.1), `INDUCT-001` (§21), `WORD-004`; KERNEL §3, §5, §11;
RFC 0026, RFC 0036; `TRUST.md` §5.1.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| kernel | Admit `int(0, signed)` as `@Z`: literals within `2^127 - 1`, no representability predicate, exact folds rejecting past the bound, no least or greatest value, unbounded variables in linear translation; recover the claim from the guard `0 <= n` of an induction's own binder, and type an observation at a key. | `kernel/src/types.cpp`, `kernel/src/arithmetic.cpp`, `kernel/src/context.cpp`, `kernel/src/linear.cpp`, `kernel/src/check.cpp`, `kernel/src/proposition.cpp` |
| projection | Refuse every other `@` spelling and a program's `$Z`, `$N`, `$Seq`, `$Set`, `$Map` and `$math`; spell each domain by its `$` name in the analysis text and declare them, with `size`, `at` and `contains`, before the first token; refuse a domain in text the program run keeps. | `compiler/frontend/src/domains.cpp`, `compiler/frontend/src/projection.cpp` |
| recognizer | Read `ghost @Z name = value;` as a ghost declaration. | `compiler/frontend/src/recognizer_statements.cpp` |
| driver and lexer | Protect domain tokens in source, macro arguments, directives and included files before expansion. Keep literal header names intact in directives and header queries. Use Clang's effective trigraph mode before line splicing. Refuse opaque inputs for verification. Restore their spelling and reject an unprotected domain reaching verification (CXXTYPE-008). | `compiler/driver/src/domain_preprocessing.cpp`, `compiler/frontend/src/lexer.cpp`, `compiler/driver/src/target.cpp`, `compiler/driver/src/pipeline.cpp` |
| bridge | Read `$Z` and `$N` as the integer type of width 0; read each declared operator as the exact operation, a literal operand at the domain; read `@Z(x)` and `@N(x)` as conversions; refuse any other machine operand, cast into a domain or cast out of one. Read a collection member call or `operator[]` (`observation_of`) as the observation its functional spelling names; refuse any other member (CXXTYPE-006). | `clang/src/domains.cpp`, `clang/src/collection_types.cpp`, `clang/src/types.cpp`, `clang/src/expressions.cpp`, `clang/src/ghost.cpp` |
| obligations | Lower both domains to `int(0, signed)`; owe no machine condition at width 0; owe `b <= a` for `@N` subtraction and `0 <= x` for `@N(x)`; suppose `0 <= n` of an `@N` binder or parameter. Read a collection through observations, suppose and owe its finiteness and the membership of its elements, keys and values, owe the bound or key of `at`, and state equality extensionally. | `compiler/obligations/src/generate_terms.cpp`, `compiler/obligations/src/definedness.cpp`, `compiler/obligations/src/contracts_membership.cpp`, `compiler/obligations/src/generate_propositions.cpp`, `compiler/obligations/src/math_collections.hpp` |
| automation | Never decide a goal over `@Z` by enumerating values. | `compiler/automation/src/arithmetic.cpp` |
| Finite support | Induct on the length of the supporting integer sequence to bound each entry strictly. Instantiate coverage at the bound to prove absence of that key from a set or map (CXXTYPE-015). | `compiler/automation/src/finite_support.cpp` |
| Collection arguments | Match each occurrence to its resolved family and exact argument positions. Shift earlier binder references under every lookup quantifier (REFINE-015, DEP-006, CXXTYPE-015). | `compiler/frontend/src/indexed_binders.cpp`, `clang/src/collection_types.cpp`, `clang/src/refinements.cpp`, `compiler/obligations/src/contracts_membership.cpp` |
| Index substitution | Resolve statement boundaries using `selection_head` and `for_parts`. Evaluate scalar updates in the computation type and convert back to the declared type (REFINE-015, ARITH-003). | `clang/src/refinement_indices.hpp`, `clang/src/statements.cpp`, `clang/src/conversions.cpp` |
| Automatic induction | Search positive goals including both sides of a disjunction and the instantiated body of an existential. Submit the selected introduction, base and step for kernel checking (INDUCT-005, PROOFSRC-004). | `compiler/automation/src/arithmetic.cpp` (`inductive_evidence`, `Prover::search`), `compiler/automation/src/witnesses.cpp` |

### Required behavior

```text
@Z arithmetic            exact; division truncates and owes a nonzero divisor
@N                       @Z at its nonnegative values: owed where formed,
                         supposed where bound
@Z(x), @N(x)             exact; @N(x) owes 0 <= x
a machine operand        only an integer literal; anything else is refused
induction over @N        P(0) and the step at n >= 0, without an upper bound
a collection             finite, each element, key and value in its domain;
                         equal where every observation is equal
at(s, i), at(m, k)       owes i < size(s), or contains(m, k)
a domain at run time     refused where it is written
the kernel's integers    within 2^127 - 1; a proof past it is refused
```

A proof that the generated propositions describe concrete finite collections remains open.

---

## ghost-state

Manifest: `features/ghost-state.yaml`

For a floating initializer, `ghost.cpp` uses the routes in `selections.cpp`
after checking the whole declaration for effects. Bind each chosen value
before the next declarator and keep its obligations on that path
(GHOST-001, GHOST-002, FLOAT-003).

Normative sources: `GHOST-001`, `GHOST-002` (SPEC §25), `ERASE-011` (SPEC
§36.4), Annex M; GRAMMAR §21; `TRUST.md` §29 (TCB-ERASE-005).

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| recognizer | Read a ghost declaration at the start of a statement, decided C++-first once the unit is read; refuse one outside a verified body, as a statement's body, in an unsafe block, or without a type. | `compiler/frontend/src/recognizer_settle.cpp`, `compiler/frontend/include/cppl/frontend/syntax.hpp` |
| projection | Blank the whole declaration in the runtime text; put a marker declaration before it in the analysis text. | `compiler/frontend/src/projection.cpp` |
| bridge | Before lowering, decide each ghost's type, storage, value and initializer, record its calls, and refuse every reference by code that runs; lower each ghost as a term binding. | `clang/src/ghost.cpp` (`GhostScan`, `lower_ghost`), `clang/include/cppl/clang/ast.hpp` |
| elaboration | Report each ghost error where it stands; refuse a call in an initializer to anything but a pure function. | `compiler/elaboration/src/elaborate.cpp` |
| erasure | Require the whole declaration to have left the program. | `compiler/erasure/src/erase.cpp` |
| editors | Color the word once the compile recognized ghost state. | `src/lsp/src/semantic_tokens.cpp`, `src/lsp/src/server.cpp` |

### Required behavior

```text
a ghost declaration       leaves the program whole
a reference to a ghost    stands only in another ghost's initializer or a
                          specification expression; anywhere else, in a type
                          too, it is an error where it stands, reached or not
a ghost initializer       has no effect and calls only pure functions
a ghost                   records a modeled value without effects, may be
                          uninitialized, never written after declaration
a unit using `ghost` as   keeps every such declaration ordinary C++
a name
```

### Existing surface

```text
tests/fixtures/ghost_state.cpp                every accepted use
tests/e2e/ghost_state.sh                      verification, runtime output, erasure, C++-first
tests/negative/ghost_state.sh                 every rejection, written out in tests/fixtures/negative/
tests/fixtures/equivalence/ghost_state.cpp    erasure against a hand-erased twin
```

Not built: ghost state of class, pointer or array type, which is refused.

---

## termination

Manifest: `features/termination.yaml`

Normative sources: `TERMINATION-001`–`TERMINATION-008` (SPEC §22),
`CORRECT-001`–`CORRECT-007` (SPEC §23), `LOOP-001`, `LOOP-003`, `LOOP-006`,
`LOOP-007` (SPEC §24); GRAMMAR §25–§27; `TRUST.md` §12.1, §17.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| kernel | Check base and successor equations under their own binders and admit only decreasing rows at concrete natural ranks (TERMINATION-002, TERMINATION-007). | `kernel/derived/recursion.cpp`, `formal/rocq/DerivedDefinitions.v`, `formal/rocq/OrderedModel.v` |
| recognizer | Read `decreases` on loops and verified functions; split a measure into its lexicographic components, at the commas that no bracket and no list of template arguments holds: no comparison is a measure, so `f<a, b>(c)` is one component unless a `?` makes a condition possible; refuse an empty component. | `compiler/frontend/src/recognizer.cpp` (`measure_components`), `compiler/frontend/src/template_headers.cpp` (`arguments_end`) |
| projection | A measure declaration per loop component at the head of its body; a probe function of the parameters per function component. | `compiler/frontend/src/projection_declarations.cpp`, `compiler/frontend/src/projection_paths.cpp` |
| bridge | Read every measure component in the loop head's scope; lower `do` loops, deciding at each iteration's end, and `for` without a condition. | `clang/src/loops.cpp` (`lower_loop`, `end_iteration`) |
| elaboration | Read a function's measure into `vir::Contract::measures`, a template's at each specialization's own arguments. | `compiler/elaboration/src/elaborate_contracts.cpp` |
| obligations | Owe a lexicographic descent on every continuing loop path and every call within a recursion group; find recursion groups; state and reserve a group before building it; refuse recursion without a measure and measures of different lengths; settle totality and refuse a `decreases` function that is not total. | `compiler/obligations/src/contracts_termination.cpp` |
| automation | Suppose a group member's contract before it is established; establish a group whole. | `compiler/automation/src/composition.cpp` |
| trust closure, driver | A group member is proven only with its group; count measures and recursive call measures; name each partial-correctness contract, and warn at it with the loops, unsafe blocks and partial callees `settle_totality` recorded. | `compiler/obligations/src/trust.cpp`, `compiler/driver/src/pipeline_diagnostics.cpp`, `compiler/driver/src/driver.cpp` |
| loops that need not end | Tell whether a loop makes a contract of a function with a body here partial: one of its own, one of a callee, or a reason that is not recorded, as an imported contract has none; an unsafe block alone does not count, since no fact is drawn from it. Compile such a unit under `-fno-finite-loops`, put before the options of the command; one command has one list of options, so it holds for each of its units. Refuse what the compile job says that lets Clang or LLVM take a loop to end all the same, and a module interface with such a function of vague linkage (CORRECT-007). | `compiler/driver/src/pipeline_diagnostics.cpp` (`partial_by_a_loop`, `loops_may_not_end`), `compiler/driver/src/target.cpp` (`assumed_end_of_loops`), `compiler/driver/src/arguments.cpp` (`compile_arguments`, `emits_module_interface`), `compiler/driver/src/one_step_link.cpp` |
| loops in an erased header | A header is erased from its text, without an analysis. Find, in the text of each reading, the first loop without `decreases` in the definition of each verified function, a definition apart from the contract found by its name; range-based loops, whose measure is generated, and those of an unsafe block do not count. Refuse the header that writes the contract, the definition or the loop (CORRECT-007). | `compiler/frontend/src/unmeasured_loops.cpp`, `compiler/erasure/src/header.cpp` (`refuse_endless`) |

### Required behavior

```text
a continuing loop path     owes a strictly smaller measure, lexicographically,
                           unsigned or of @N, compared as exact integers
a call within a recursion  owes the callee's measure at its arguments below
group                      the caller's at its entry values
a recursive function       states a measure, of the group's length
a recursion group          is established only when every member is proven
a contract                 is total when every loop and callee terminates
a `decreases` function     that is not total is refused
a partial contract         is warned about, never refused, with every reason
a loop not shown to end    is compiled without assuming that it ends, and what
                           would assume it is refused
a measure                  erases, and no counter is added
```

### Existing surface

```text
tests/fixtures/termination.cpp                every accepted form
tests/fixtures/termination_templates.cpp      measures of function templates, one check per specialization
tests/e2e/termination.sh                      counts, the named partial contract, erasure, determinism
tests/e2e/sequenced_calls.sh                 mixed measures on a dispatched call and a loop with a writing call
tests/negative/sequenced_calls.sh            membership at entry and on the next loop head
tests/negative/termination.sh                 every rejection, written out in tests/fixtures/negative/
tests/e2e/unending_loops.sh                   each form of a loop that does not end runs on at -O2
tests/negative/unending_loops.sh              each way to assume that it ends, refused
tests/fixtures/equivalence/termination.cpp    erasure against a hand-erased twin
```

Not built: structural recursion without a written measure, which is refused.

---

## cross-tu-contracts

Manifest: `features/cross-tu-contracts.yaml`

Normative sources: `TUBOUND-001`–`TUBOUND-014` (SPEC Annex L.1, L.2.1),
`TU-002`–`TU-004` (SPEC §44), `TEMPLATE-003`; `TRUST.md` §31, §31.1; RFC 0017.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| artifact | The interface format: canonical writer, strict bounded reader, entry identity. | `compiler/artifact/` |
| project build | Rebuild changed verified units and their transitive interface consumers, sharing only checked proof search candidates. Run the normal link checks with the corresponding objects. | `cmake/CpplVerification.cmake` |
| build | The verifier semantics digest of every source of the semantic components, generated into a header the driver records and compares; the classification of every source as semantic or not. | `cmake/VerifierSemanticsSources.cmake`, `cmake/ComputeVerifierSemantics.cmake`, `cmake/CheckVerifierSemantics.cmake`, `compiler/driver/CMakeLists.txt` |
| bridge | Resolve external linkage and bind the canonical native prototype, calling convention and direct layouts to the function. Elaboration preserves this identity in VIR for the crossing statement (TUBOUND-004). | `clang/src/bridge.cpp`, `clang/src/abi_snapshot.hpp`, `vir/include/cppl/vir/module.hpp` |
| declaration names | Name each declaration of a parse, for every proof, contract, call, override and interface record: Clang's USR while one declaration of the unit carries it, and for each further one the USR with the symbol it is linked as, or with its place among them where it is linked as none. Clang's canonical declaration decides which declaration a cursor is, in the parse and on the thread libclang indexes it on. A specialization of a function template is paired with its contract probes by the name of the function whose body names them. The scan of the erased runtime finds a definition by its USR and the symbol it is linked as (TEMPLATE-003, DECLCOVER-015, DECLCOVER-016, BIND-001). | `clang/src/symbols.cpp` (`symbol_of`, `erased_symbol`, `SymbolScope`), `clang/src/collect.cpp` (`named_by`), `clang/src/instantiations.cpp` |
| explicit specializations | Tell a specialization the program writes from one Clang instantiates: it stands at none of the template's declarations and the declaration walk met it. It is never collected as an instantiation of its template, where an expression names it or where only an instantiated body does. The walk selects a verified one where it is written, and one that is not verified is an ordinary function (TEMPLATE-003, DECLCOVER-027). | `clang/src/collect.cpp` (`explicit_specialization`, `collect_specializations`), `clang/src/instantiations.cpp` (`collect_instantiations`) |
| explicit instantiations | Find the body an explicit instantiation instantiates by the contract it names, as every instantiated body is. Where the instantiation names a function outside a class with template arguments, write a reference to the specialization into the analysis text, the name at its written place and of the declared type unless it is qualified, so that a refinement among the arguments is refused there (TEMPLATE-001, STDMODEL-020). That reference is no storage of the program, whatever refinement its type names. | `clang/src/instantiations.cpp` (`collect_instantiations`), `clang/src/collect.cpp` (`generated_name`), `compiler/frontend/src/recognizer_functions.cpp` (`try_explicit_instantiation`), `compiler/frontend/src/projection_paths.cpp` (`project_explicit_instantiations`) |
| elaboration | A verified declaration without a definition and with external linkage is `defined_elsewhere` and states its contract; a declaration-only template specialization is refused; each repeated `verified` declaration's contract is read (`redeclared_contracts`). | `compiler/elaboration/src/elaborate.cpp` |
| obligations | The canonical statement identity; restatements compared (TU-003); an external contract established only from a record with the same statement (`import_contract`); a partial record of a measured function refused; recursion through another unit refused; totality as recorded; entries exported with their closure. | `compiler/obligations/src/interface.cpp`, `compiler/obligations/src/contracts.cpp`, `compiler/obligations/src/contracts_termination.cpp` |
| automation | An imported contract is established without an obligation of this unit. | `compiler/automation/src/composition.cpp` (`Composition::established`) |
| trust closure | Imported contracts are no claim; every claim carries the imported contracts it rests on, transitively, with their premises, models, unsafe blocks and runtime validation sites; `rests_on_trusted_laws`, `rests_on_library_models`, `rests_on_unsafe_code` and `rests_on_runtime_checks` decide each dimension over the claim's own closure and the imported ones. | `compiler/obligations/src/trust.cpp` |
| driver | The options; the configuration an interface is bound to, the compiler version included; reading, validating, the library models a record names (`known_library_model`), dependency closure and conflicts; writing after the object, withdrawing on failure; the report, where a claim resting on an imported record is never assumption-free, is listed with each record and its interface and what each rests on, and the provenance of every imported interface is stated as unauthenticated. | `compiler/driver/src/interface_io.cpp`, `compiler/driver/src/driver.cpp`, `compiler/driver/src/pipeline.cpp`, `compiler/obligations/src/interface.cpp` |

### Required behavior

```text
a unit that verified         may record each contract it proved, of functions
                             with external linkage, with its closure
a declaration without a      is established only from a record of the same
definition                   function stating the same contract, or refused
two declarations Clang       are two functions: each is named apart, checked
gives one USR                against its own contract and recorded under its
                             own name, and a call is proven by the contract of
                             the one it runs
an interface                 is refused whole when malformed, of another
                             format version, compiler release, semantics or
                             configuration, naming a model this compiler does
                             not have, or stale
a record                     is used only with every record it rests on,
                             as proven against; conflicting records refuse
a claim through a record     carries it and what it rests on, complete, each
                             category apart; never assumption-free, the
                             record listed with its interface and the
                             provenance stated unauthenticated; never
                             counted as proven there
totality                     crosses as recorded
recursion across units       is refused
repeated verified            must state one contract, compared by meaning
declarations
an interface                 reaches no object and changes no ABI
```

### Interactions

```text
refinements        a refined parameter or result is part of the statement
references         a reference parameter's post-state is part of it
capabilities       owed at every call, part of the statement
termination        the request to terminate part of the statement, the
                   measure not; totality recorded
trusted laws       carried and reported, not re-affirmed
library models     carried and reported, not re-affirmed; a model this
                   compiler does not have refuses the interface
unsafe code        carried and reported
runtime checks     carried and reported as RUNTIME-CHECKED sites, in their
                   own category
templates          explicit specializations only; implicit ones refused
methods            as functions, the implicit object's places among the
                   parameters (verified-methods below)
modules            not built here
```

### Existing surface

```text
tests/fixtures/cross_tu/                  a three-unit program, a rival producer, hand erasures
tests/fixtures/cross_tu/closure*          callees alike but for a trusted law, a model or an unsafe block, direct and relayed
tests/e2e/cross_tu.sh                     recording, use, closure, totality, determinism, erasure, ABI
tests/negative/cross_tu.sh                every refusal, with its accepted twin
tests/fixtures/negative/xtu_*             each refused consumer and interface, written out
tests/unit/interface_test.cpp             the reader and writer
tests/unit/cross_unit_contracts_test.cpp  statement identity, import, totality, recursion, TU-003
tests/fuzz/interface.cpp                  the reader, with a round-trip oracle
```

Not built: evidence transport, interface authentication, modules. Binding
the linked object to the imported interface is `implementation-binding` below.

---

## implementation-binding

Manifest: `features/implementation-binding.yaml`

Normative sources: `BIND-001`–`BIND-008` (SPEC Annex L.2.2), Annex L.5,
`TUBOUND-005`, `TUBOUND-010`; `TRUST.md` §31.1, §31.2 (TCB-BIND-001 to
TCB-BIND-005); RFC 0032 CLI-030.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| artifact | Format version 4: the unit-level `library`, `object` and `relies` lines and each entry's `linkage`, `object` and optional `unexported`, written canonically and read strictly; an entry bound to an object the interface does not name refused, and one marked unexported outside a library's interface; the native symbol in the record identity, and the object and the mark not. | `compiler/artifact/src/interface_binding.cpp`, `compiler/artifact/src/interface.cpp` |
| bridge, elaboration | The native symbol Clang gives a function with external linkage (`Function::linkage_name`), carried to VIR; whether the function has vague linkage, inline or an instantiation of a template, told from an explicit specialization by where it reports itself declared (`Function::vague_linkage`). | `clang/src/bridge.cpp`, `clang/include/cppl/clang/ast.hpp`, `compiler/elaboration/src/elaborate.cpp`, `vir/include/cppl/vir/module.hpp` |
| bridge | Refuse an attribute that asserts of a verified function a fact Clang compiles it by and nothing proves (`noreturn`, `const`, `pure`, `nonnull`, `returns_nonnull`, `malloc`, `assume_aligned`, `alloc_align`, `alloc_size`, `align_value`, `leaf`, `noescape` and the rest of `kAsserting`) and the qualifier `__restrict`, in every spelling, on any redeclaration, a parameter or the call operator of a closure its body calls, and `cleanup` on a variable of its body (`asserting_attribute_refusals`). | `clang/src/asserting_attributes.cpp` |
| bridge | Refuse a body that declares or uses a `__restrict` object, and a function or a body that designates storage by an alias aligned better than its type or by `align_value`, outside unsafe blocks (`restrict_qualified`, `assumed_alignment`, `assumed_storage`). | `clang/src/assumed_storage.cpp`, `clang/src/body_entry.cpp` |
| bridge | Refuse a body that binds a reference or forms a pointer to storage a packed class, a variable or an alias places at a lower alignment than its type has, calls a member function on it, or creates an object there by a function of its class, outside unsafe blocks. Where a member lies is what Clang's layout says (`misaligned_storage`). | `clang/src/misaligned_storage.cpp`, `clang/src/body_entry.cpp` |
| driver | Refuse a unit in which OpenMP may call another function than a call names: a `declare variant`, a region of them, by a directive, `_Pragma` or an attribute, wherever Clang has OpenMP on (`declared_variant`). The bridge shows a call of a variant as the call that is written. Refuse it too where the compile job has Clang put calls of a hook into its functions, by `-finstrument-functions`, `-pg`, `-fxray-instrument` or a kind of `-fsanitize-coverage=` that calls (`inserted_calls`). | `compiler/driver/src/call_variants.cpp`, `compiler/driver/src/target.cpp` |
| frontend | Read a digraph as the bracket or brace it stands for, at the place where it is written (`primary_spelling`). | `compiler/frontend/src/lexer.cpp` |
| taken symbols | One table of the symbols the native compiler takes for the C library's, the C++ runtime's or its own, and whose a symbol is (`symbol_owner`), without the target's prefix, or as a label writes it. Find each function and variable that the unit defines under one, wherever it stands, by its mangling, its labels and pragmas, its aliases, the plain name that `used` gives a static function of a language linkage block, and the identifier Clang knows a function of C linkage by (`taken_definitions`); refuse it, and each verified declaration under one (`symbol_refusals`); list it in the strict profile's scan of a unit without C++L; refuse an entry of an interface that records one. A library's model asks that the function is a system header's (`system_declaration`) (DECLCOVER-031). | `clang/src/library_symbols.cpp`, `clang/src/symbol_refusals.cpp`, `clang/src/runtime_domain.cpp`, `clang/src/library_functions.cpp`, `clang/src/numeric_functions.cpp`, `compiler/driver/src/interface_io.cpp` (`read_imports`) |
| obligations | A record bound to another symbol than the one a call here links to refused at import (BIND-003), and a record its library does not export refused for a call (BIND-002). | `compiler/obligations/src/contracts.cpp` (`import_contract`) |
| native files | What kind of native file an input is, from its first bytes; what it defines and how, read by the recorded llvm-nm (`CPPL_DEFAULT_LLVM_NM`) twice, the second time with `--no-weak`, and parsed strictly; an archive's members read, digested and copied out by the implementation itself (`read_archive`), GNU, BSD and COFF, with each index only ahead of the members. | `compiler/driver/src/native_files.cpp`, `compiler/driver/src/archive.cpp`, `compiler/driver/include/cppl/driver/archive.hpp` |
| driver | The object a compile writes (`object_written`); the records a unit's claims rest on (`relied_records`); binding the interface to the object after it is written (`bind_to_object`), without the records of functions of vague linkage (`pipeline.cpp`); validating a link before it runs (`validate_link`), an archive member by member (`read_members`, `member_problem`), and its report; the library a link builds (`library_written`), its units checked before it is linked (`library_units`), bound after (`bind_library`) and removed when it cannot be, and its report (`run_bound_link`); the conditional reliance of a compile, in text and JSON. | `compiler/driver/src/link_binding.cpp`, `compiler/driver/src/library_binding.cpp`, `compiler/driver/src/pipeline.cpp`, `compiler/driver/src/driver.cpp`, `compiler/driver/src/trust_report.cpp` |

### Required behavior

```text
an interface               names the object its compile wrote, by digest;
                           written only by a compile writing an object
a record                   names that object and its native symbol; written
                           only for a function the object defines as code
a unit's interface         names the records its claims rest on
a compile                  reports what it relies on as conditional
a link importing           is refused unless each interface is bound to an
interfaces                 input it names, each record is defined by that
                           input and no other, and every record relied on is
                           held; nothing is linked when refused
a link building a library   from the units whose interfaces it imports, one
with --cppl-emit-interface  configuration and one content of each source;
                            names the library and each input by digest, binds
                            each record to the archive member or the shared
                            library defining it, marks a shared library's
                            unexported records, and relies on what no unit of
                            it records; nothing is left behind when refused
a link of a library         as of an object, by the library's digest; an
                            archive member by member, each one the interface
                            names, each record's member the only one defining
                            its symbol; an unexported record only of a shared
                            library, and never for a call
what the link does not     an assumption stated in its report
read, the library loaded
at run time
```

### Existing surface

```text
tests/fixtures/link_binding/              three units, an impostor, an interposer, template instances, a weak definition
tests/support/native_symbols.sh           the host's object format and each function's symbol in it
tests/e2e/link_binding.sh                 binding, reliance, conditional reports, validated links
tests/negative/link_binding.sh            every refusal, with the intact link accepted
tests/negative/link_binding_formats.sh    ELF, Mach-O and COFF objects bound and validated on any host
tests/e2e/library_binding.sh              ELF archives and shared libraries built, bound and linked
tests/negative/library_binding.sh         every library refusal, with the intact build and link accepted
tests/e2e/one_step_link.sh               validate compiled objects and named inputs together
tests/negative/one_step_link.sh          stale, ambiguous and unbound inputs refused
tests/negative/verified_functions.sh      asserting attributes refused (fixtures/negative/asserting_attributes.cpp)
tests/negative/assumed_storage.sh         restrict and assumed alignment refused, in declarations and bodies
tests/negative/packed_members.sh          references, pointers and member calls refused where storage lies misaligned
tests/negative/openmp_variants.sh         calls OpenMP may replace refused, and accepted where it is off
tests/negative/inserted_calls.sh          options by which Clang calls a hook where no call stands, however handed on
tests/negative/taken_symbols.sh           definitions, contracts and imports under a symbol the compiler takes
tests/negative/own_specializations.sh     what the program specializes, defines or adds in namespace std
tests/e2e/own_symbols.sh                  the same names under symbols of the program's own, run
tests/unit/library_symbols_test.cpp       the table of taken symbols against those of the installed LLVM
tests/negative/interface_fields.sh        the binding fields edited and resealed
tests/unit/interface_test.cpp             the binding lines read strictly
tests/unit/archive_test.cpp               GNU, BSD and COFF archives read, and malformed ones refused
```

For a compile and link in one command, `compiler/driver/src/one_step_link.cpp`
preserves the input order and passes the resulting objects through link validation.
Frameworks, XCFrameworks, DLL import libraries and library bindings outside
ELF remain unsupported.

## verified-methods

Manifest: `features/verified-methods.yaml`

Normative sources: `CLASS-008`–`CLASS-015`, `CLASS-022`–`CLASS-042` (SPEC Annex F.5.1, F.10),
`CONTRACT-005`, `CONTRACT-008`–`CONTRACT-010`, `CONTRACT-014` (SPEC §11.9,
§11.11), `REFINE-060`–`REFINE-062`, `VERIFIED-038`, `CLASS-003` and `WORD-015`
for the member forms; `ARCHITECTURE.md` §43 (`ARCH-OBJ-002`); `TRUST.md` §21,
§21.1 (TCB-OBJ-006–TCB-OBJ-009, TCB-OBJ-014, TCB-VIRTUAL-004); RFC 0018.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| recognizer | Read `verified` on a member function declared in a class at namespace scope or nested in one, and `pure` on a static one, a virtual one and its pure-specifier included; associate a member template with its instantiated probes and reject classes local to a body. | `compiler/frontend/src/recognizer_functions.cpp` (`try_verified`, `refused_member`), `compiler/frontend/include/cppl/frontend/syntax.hpp` |
| declarators | Read the return type, the name and the parameters of a verified function, a member or not, past what brackets hold: template arguments, `decltype` and `explicit` operands, attributes, and the parentheses around a declarator's name. The class or namespace a brace opens is read past them too. No name or word inside them is the declaration's, a keyword is no name, and `::` after one begins a qualified name. | `compiler/frontend/src/recognizer_declarators.cpp` (`find_declarator_name`, `enclosed_name`, `past_attributes`, `past_word`, `qualified_name_start`), `compiler/frontend/src/recognizer_statements.cpp` (`head_part_start`), `compiler/frontend/src/template_headers.cpp` (`list_end`, `list_start`) |
| projection | Emit a member function's clause probes as `const` members of its class, so `this` and member names resolve in a clause as in the body. | `compiler/frontend/src/projector.hpp` (`implicit_object`, `probe_qualifier`) |
| bridge | Lower the receiver to its scalar places and their binding from constness (`receiver_of`); resolve `this->x`, `(*this).x` and `x` to one place rooted in the class (`resolve_access`), and refuse a member with no place where it is named (`unmodeled_member`); track the places as external storage from entry; pass the places of the object a call names -- storage, an xvalue of it (`designated_object`), or what a pointer parameter designates, formed under its capability (`form_pointee_receiver`) -- and give a post-call version to each place the callee may write or that may be one it writes (`call_object`, `receiver_argument`, `evaluate`); keep refinement validity by version and charge a return only for an uncharged one (`valid_versions`, `completed`); refuse volatile functions, virtual functions that may write their object, class-template members, unions and classes with a virtual base or a base with data members (`member_standing`, `base_storage`). | `clang/src/signature.cpp` (`receiver_of`, `unmodeled_member`, `member_standing`), `clang/src/access.cpp` (`resolve_access`), `clang/src/call_objects.cpp` (`designated_object`, `call_object`, `receiver_argument`), `clang/src/lowering.cpp` (`completed`), `clang/src/formed_places.cpp` (`form_pointee_receiver`), `clang/src/calls.cpp` (`evaluate`), `clang/src/bridge.cpp`, `clang/include/cppl/clang/ast.hpp` |
| member forms | Record the ordinary decl-specifiers written after `verified` apart from the return type, and refuse `pure` or `unsafe` after one; record a trailing return type, after the qualifiers too, as the type of `result`; record an explicit object parameter's `this` and check a deduced one at instantiation. Give `result` the type without the specifiers, and emit an explicit object member's probes as static members taking the parameters without `this`. Give an explicit object member no receiver, so a call hands its object to the first parameter; read a static operator written on an object with its arguments after the object; drop the object of a static member's call only where evaluating it does nothing, and refuse any other. | `compiler/frontend/src/recognizer_functions.cpp` (`declaration_specifiers_among`, `deduced_explicit_object`, `trailing_return_type`), `compiler/frontend/src/recognizer_state.hpp` (`try_verified`), `compiler/frontend/src/projection_declarations.cpp` (`result_type`, `project_contracts`), `clang/src/signature.cpp` (`explicit_object_member`, `has_implicit_object`, `member_standing`), `clang/src/call_objects.cpp` (`static_operator_form`, `inert_object`, `static_call_refusal`, `call_argument`), `clang/src/unsafe.cpp` (`may_rebind`) |
| elaboration | Report a refused member function by name where it is declared. | `compiler/elaboration/src/elaborate.cpp` |
| obligations | A return owes the stated postcondition; callers suppose it with the validity of every refined place received by reference (`owed_at_return`). | `compiler/obligations/src/contracts_build.cpp` |
| kernel, erasure | Unchanged: the implicit object's places are reference parameters. | — |

### Required behavior

```text
the implicit object         is a receiver place; its scalar places are reference
                            parameters before the written ones, numbered as a
                            member access in the body numbers them
a const member function     reads its object and may write only a mutable member
a ref-qualifier             decides which receivers a call may be made on
a member write              versions that place, is charged its refinement, and
                            invalidates what may alias it; a sibling scalar
                            member keeps its facts
a reference argument,       may reach any place of the object, and a write to
a pointer, a call,          the object may reach what they designate, as the
an unsafe block             common alias model says
a member call               passes the places of the object it names; each
                            place the callee may write, or that may be one it
                            writes, takes a post-call version known only through
                            the callee's ensures; the rest keep theirs
a refined place             is charged where each value enters it, and at a
                            return only for a version no route charged
a virtual function or call  is the virtual-functions feature
a constructor               is the constructors feature
a static member called      is the call its class names; the object is dropped
through an object           only where evaluating it does nothing, else refused
a static operator (C++23)   on such an object is that call, its arguments after
                            the object
an explicit object member   is a function whose first parameter is its object;
(C++23)                     a deduced one is refused
specifiers after verified   stay on the declaration and out of result's type
a trailing return type      is the type of result, after qualifiers too
the class                   erases member for member, layout and symbols unchanged
```

### Existing surface

```text
tests/fixtures/verified_methods.cpp           every accepted form, one half of each matched pair
tests/e2e/verified_methods.sh                 verification counts, runtime output, erasure
tests/negative/verified_methods.sh            every rejection, written out in tests/fixtures/negative/methods_*.cpp
tests/fixtures/equivalence/methods.cpp        erasure and layout against a hand-erased twin
tests/fixtures/methods_cross_tu/              a class defined in one unit, called from another through its interface
tests/fixtures/methods_scalar_disjoint.cpp    scalar members apart beside `[[no_unique_address]]` and a bit-field
tests/fixtures/member_specifiers.cpp          specifiers after verified, static members through objects
tests/fixtures/member_forms_cxx23.cpp         static operators and explicit object members (C++23)
tests/e2e/member_forms.sh                     both, proven, run and erased
tests/negative/member_forms.sh                each false claim and unmodeled member form, refused by name
```

The projection and bridge match template members to their instantiated
definitions and probes (`projection_parameters.cpp`, `instantiations.cpp`).
The elaborator checks the result type of a deduced definition in
`elaborate_contracts.cpp`. A pure method in a clause must have a supported
receiver. Unsupported forms include unions, volatile member functions,
calls with unmodeled receiver effects and explicit object arguments
given as temporaries or casts.

---

## virtual-functions

Manifest: `features/virtual-functions.yaml`

Normative sources: `CLASS-006`, `CLASS-016`–`CLASS-018`, `CLASS-021` (SPEC Annex F.10),
`CONTRACT-014`, `CONTRACT-015` (SPEC §11.11), `TUBOUND-001` (Annex L.1),
`TERMINATION-007`; `TRUST.md` §21.1 (TCB-VIRTUAL-004, TCB-DISPATCH-001–
TCB-DISPATCH-004); RFC 0025.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| recognizer | Read `verified` after `virtual` and before a pure-specifier, like any member function's. | `compiler/frontend/src/recognizer_functions.cpp` (`try_verified`, `refused_member`) |
| bridge | Index every virtual member function of the unit with what it overrides (`DispatchIndex`); record each function's dispatch, abstract or not (`Function::dispatch`), and the unit's overrides (`TranslationUnit::overrides`); take a call of a virtual function as dynamic unless a member access names the class (`dispatched_dynamically`, which the runtime scan asks too); admit a dynamic call only in a closed world and name its targets (`dispatch_of`, `open_dispatch`, `templated_override`), passing over no class template and no destructor but the implementation's own (`implementation_entity`, which the structured bindings, the library's destructions, the effects of a nested call and the instantiation walk ask too). | `clang/src/dispatch.cpp`, `clang/src/implementation_entities.cpp`, `clang/src/bridge.cpp`, `clang/src/signature.cpp`, `clang/src/expressions.cpp`, `clang/src/call_objects.cpp` |
| elaboration | Carry dispatch into VIR; refuse an unverified override where declared, `pure` and capabilities on a virtual function, and a body calling an unverified target. | `compiler/elaboration/src/elaborate.cpp`, `compiler/elaboration/src/elaborate_contracts.cpp` |
| obligations | Build the two substitution obligations of each override (`check_overrides`), refuse one that may write a place the overridden function may not, compare their measures, an abstract function's contract (`build_abstract`); rely on every dispatch target (`contracts_evaluation.cpp`); put every override a dispatched call may reach in its recursion group. | `compiler/obligations/src/contracts_overrides.cpp`, `compiler/obligations/src/contracts.cpp`, `compiler/obligations/src/contracts_evaluation.cpp` |
| automation | Establish an abstract function with no conditions; explain a failed substitution. | `compiler/automation/src/composition.cpp`, `compiler/automation/src/evidence.cpp` |
| kernel, erasure | Unchanged. | — |

### Required behavior

```text
an override                 owes P_base ==> P_over and, under P_base,
                            Q_over ==> Q_base, whatever it says it is
an unverified override      of a verified function is refused where declared
a pure virtual function     with no definition states a contract, no claim
a dispatched call           owes P_static, supposes Q_static, relies on every
                            override's contract; `b(x)` and `b[i]` on a virtual
                            operator are such calls
an open class               (external linkage, not final) refuses the call, but on
                            an object whose dynamic type the call shows: a
                            variable, a parameter, a member, or the object a
                            constructor or a destructor runs on
a virtual destructor        runs where an object of its class ends; each is
                            checked against those it overrides
a class template            that may override refuses the call
a qualified call            runs the function it names
writes                      an override writes only what the base may, place
                            by place
measures                    an override states one of the base's length, at
                            most the base's; recursion closed by dispatch
                            descends against the function named
capabilities                on a virtual function are refused
the program                 erases with virtual tables and symbols unchanged
```

### Existing surface

```text
tests/fixtures/virtual_functions.cpp               every accepted form
tests/fixtures/virtual_operators.cpp               the same by a call written as an operator
tests/fixtures/polymorphic_bases.cpp               bases with members, constructors, destructors
tests/e2e/virtual_functions.sh                     counts, output, erasure in c++17/20/23/26
tests/negative/virtual_functions.sh                every refusal, tests/fixtures/negative/virtual_*.cpp
tests/fixtures/equivalence/virtual_functions.cpp   assembly and symbols against a hand-erased twin
tests/fixtures/subset/x059, x146, x147             Annex X rows with their refused twins
```

Not built: memory capabilities and `pure` on virtual functions, `delete`, open
hierarchies across units, and polymorphic classes with a virtual base.

---

## constructors

Manifest: `features/constructors.yaml`

Normative sources: `CONTRACT-011` (SPEC §11.10), `CLASS-004` (Annex F.6),
`CLASS-015`, `CLASS-019`, `REFINEOBL-007` (Annex I.9), `DEFINEDBEHAVIOR-010`,
`STORAGE-004`, `COVERAGE-006`, `COVERAGE-055`, `EXCEPT-001`; `TRUST.md` §21
(TCB-OBJ-001–TCB-OBJ-003, TCB-OBJ-011); RFC 0027.

The construction plan includes implicit calls and effects in a
mem-initializer. `unconstructed_members.cpp` checks which not-yet-built
subobjects an initializer might reach. `construction_steps.cpp` and the
handler lowering distinguish completed subobjects, partial construction,
cleanup and rethrow in a function-try-block.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| recognizer | Read `verified` before a constructor of the class it stands in, after any specifiers, with its clauses before the mem-initializers; refuse a function-try-block where written. | `compiler/frontend/src/recognizer_state.hpp` (`try_verified`), `compiler/frontend/src/recognizer_scan.cpp`, `compiler/frontend/src/recognizer_functions.cpp` (`mem_initializers_end`) |
| bridge | Refuse what construction does that is not modeled (`constructor_refusal`); plan the initialization in C++ order, mem-initializers by declaration order, a braced list of a class or array member leaf by leaf (`collect_leaves`), constant default member initializers, the body's writes, and the summary of what it initializes (`plan_construction`); lower it with each member's flag false at entry (`lower_construction`, `extract_body`); owe each member of the summary assigned at every return (`completed`); lower `T t(a);`, `T t{a};`, `T t = T(a);` and `T t;` as a call on `t`'s places whose members outside the summary keep a flag false (`provided_construction`, `lower_constructed`), and a temporary the same constructor makes as an object standing in its expression (`lower_temporary`). | `clang/src/constructors.cpp`, `clang/src/constructions.cpp`, `clang/src/constructed_objects.cpp`, `clang/src/lowering.cpp`, `clang/src/declarations.cpp`, `clang/src/signature.cpp`, `clang/src/access.cpp`, `clang/src/bridge.cpp` |
| elaboration | Refuse a precondition, entry observation or measure component that reads a member before initialization. Refuse a postcondition that reads an indeterminate member. Check exceptional exits (`may_throw`, `first_throwing_call`). | `compiler/elaboration/src/elaborate_contracts.cpp`, `compiler/elaboration/src/elaborate.cpp`, `compiler/elaboration/src/throwing.cpp` |
| obligations | Suppose no refinement of the object's places at entry; state an uninitialized read by where it stands. | `compiler/obligations/src/contracts_build.cpp`, `compiler/obligations/src/definedness.cpp` |
| kernel, erasure | Unchanged: a constructor erases to itself, mem-initializers included. | — |

### Required behavior

```text
members                     start indeterminate; mem-initializers run in
                            declaration order, then constant default member
                            initializers, then the body
a refined member            owes its predicate where it is initialized
the summary                 members a mem-initializer or default member
                            initializer gives a value, and those the body may
                            write; each is owed assigned at every return
the precondition            reads only parameters
the postcondition           reads only members of the summary
a construction              owes the precondition, supposes the postcondition,
                            and leaves members outside the summary indeterminate
a delegation, a base's      is a call on the matching places: owes the
constructor                 precondition, supposes the postcondition
inherited constructors,     constructing members, copies and moves,
exceptions, virtual calls   on the object under construction are refused
```

### Existing surface

```text
tests/fixtures/constructors.cpp               every accepted form
tests/fixtures/constructor_exceptions.cpp     exceptions leaving or caught in a constructor
tests/fixtures/constructed_temporaries.cpp    temporaries a verified constructor makes, with a refused twin
tests/e2e/constructors.sh                     counts, output, erasure in c++17/20/23/26
tests/negative/constructors.sh                every refusal, tests/fixtures/negative/constructor_*.cpp
tests/fixtures/equivalence/constructors.cpp   assembly and symbols against a hand-erased twin
tests/fixtures/subset/x062, x140              Annex X rows with their refused twins
```

Not built: inherited constructors, virtual bases,
members whose class constructs, copy and move
constructors, a constructor's function-try-block, construction of an array element
or a member in place, and the summary of a constructor
defined in another unit.

---

## destructors

Manifest: `features/destructors.yaml`

Normative sources: `CONTRACT-012` (SPEC §11.10), `CLASS-005` (Annex F.7),
`CLASS-015`, `CLASS-016`, `CLASS-020`, `STMT-008` (Annex C.10), `DEFINEDBEHAVIOR-010`,
`DEFINEDBEHAVIOR-026` (Annex T.26), `COVERAGE-056` (Annex N.56), `EXCEPT-001`,
`CLASS-044`; `TRUST.md` §21 (TCB-OBJ-004, TCB-OBJ-012), §23 (TCB-EXCEPT-003);
RFC 0028, RFC 0076.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| recognizer | Read `verified` before a destructor of the class it stands in, after any specifiers, with its clauses after the parameter list; refuse it on a qualified out-of-line definition. | `compiler/frontend/src/recognizer_state.hpp` (`try_verified`), `compiler/frontend/src/recognizer_scan.cpp`, `compiler/frontend/src/projection_declarations.cpp` |
| bridge | Plan the destruction of members, array elements and bases after the object's own, in C++ order, and refuse the object whole where a step is not modeled; schedule a local of a class whose destructor is verified in a block or an `if` or `for` initializer (`scheduled_destructor`, `schedule_destruction`); schedule a parameter passed by value whose destruction runs a destructor the program provides from entry to the function's last exit, and refuse one no plan covers (`destroys_program_object`, `schedule_parameter`, `library_destruction`); initialize such a parameter at a call of a verified function and record every other argument that may end by an exception (`passed_object`, `argument_sites`); at each block end, `return`, `break`, `continue` and forward `goto`, run the destructor of every local the transition leaves, latest declared first, after a returned value is bound (`open_scopes`, `leave_scopes`, `destroy_each`, `returning`); give a statement that may end by an exception while one is alive, or inside a `try` block, an exceptional continuation that runs the destructors the exception leaves and enters a handler or leaves the function, a `throw` likewise (`lower_excepting` in `clang/src/unwinding.cpp`, `unwind` in `clang/src/handlers.cpp`), and record each site no such continuation covers (`expose_calls`, `uncovered`). | `clang/src/destructions.cpp`, `clang/src/passed_objects.cpp`, `clang/src/library_destruction.cpp`, `clang/src/unwinding.cpp`, `clang/src/handlers.cpp`, `clang/src/declarations.cpp`, `clang/src/control.cpp`, `clang/src/loops.cpp`, `clang/src/jumps.cpp`, `clang/src/selections.cpp`, `clang/src/signature.cpp`, `clang/src/types.cpp` (`DestructorModel`), `clang/src/lowering.cpp`, `clang/src/bridge.cpp` |
| bridge, reference members | Tell a class holding nothing but references to unrefined integers and `bool` (`bound_members`); admit a constructor of it only where each member's initializer is one by-reference parameter named nowhere else (`bound_parameters`), and refuse a copy, a move and a delegation; read a member in a clause of the destructor as a value taken after the places of its object and give the destructor and its probes those values, passed by reference (`BoundMembers::read`, `restate`, `stated_bound_member`); hold each as a place of the destructor's body and hand back what it holds (`enter_bound`, `bound_place`, `return_bound`); record at a local's declaration the place each member is bound to and refuse every other argument and every declaration in a loop's body, a lambda or a body running unsafe code (`lower_constructed`); at each run of the destructor read the bound places, give each the value the postcondition describes and leave what may alias them unknown (`run_destruction_step`, `bound_referent`). | `clang/src/bound_members.hpp`, `clang/src/bound_members.cpp`, `clang/src/constructors.cpp`, `clang/src/constructions.cpp`, `clang/src/constructed_objects.cpp`, `clang/src/destructions.cpp`, `clang/src/passed_objects.cpp`, `clang/src/signature.cpp`, `clang/src/writes.cpp`, `clang/src/body_entry.cpp`, `clang/src/lowering.cpp`, `clang/src/bridge.cpp` |
| elaboration | Refuse a postcondition reading a member outside `old(...)`, a destructor that may throw, and a recorded call not shown not to end by an exception (`first_unshown_exposed`). | `compiler/elaboration/src/elaborate_contracts.cpp`, `compiler/elaboration/src/elaborate.cpp`, `compiler/elaboration/src/throwing.cpp` |
| obligations | State a member a destruction reads without a value by where the object's lifetime ends (`Site::Destroyed`). | `compiler/obligations/src/definedness.cpp` |
| kernel, erasure | Unchanged: a destructor erases to itself. | — |

### Required behavior

```text
the precondition            reads the object, alive on entry
the postcondition           reads a member only as old(...)
a local's destruction       at its block's end and every jump leaving it,
                            latest declared first, after a returned value;
                            owes the precondition, reads each member
unwinding                   each local the exception leaves, latest declared
                            first, at what the throwing statement may have
                            written; then a handler or the function's exit
members, elements, bases    destroyed after the body, in C++ order, each a
                            call that owes its precondition
a by-value parameter        destroyed at the function's last exit
a virtual destructor        runs as any other; checked against the one it
                            overrides
a guard                     a class of reference members only: the constructor
                            binds each to a variable, the destructor's contract
                            speaks of it, each destruction hands it and takes
                            back what the postcondition describes
static locals, temporaries  and explicit destructor calls are refused
```

### Existing surface

```text
tests/fixtures/destructors.cpp          every accepted exit
tests/e2e/destructors.sh                counts, output, erasure in c++17/20/23/26
tests/negative/destructors.sh           every refusal, tests/fixtures/negative/destructor_*.cpp
tests/e2e/bound_members.sh              reference members a destructor writes through (RFC 0076):
                                        tests/fixtures/bound_members.cpp, counts and output
tests/negative/bound_members.sh         every claim and form refused,
                                        tests/fixtures/negative/bound_members.cpp
tests/negative/struct_values.sh          by-value parameters whose destruction is not modeled, with accepted twins
tests/fixtures/subset/x141              Annex X row with its refused twin
tests/e2e/exceptional_flow.sh           unwinding, tests/fixtures/exceptional_unwinding.cpp
tests/fixtures/exception_conditions.cpp exceptions of conditions and unsafe blocks, checked by
                                        tests/negative/refused_twins.sh beside its twin
tests/e2e/exception_handlers.sh         handlers, tests/fixtures/exception_handlers.cpp
tests/e2e/caught_objects.sh             the exception object a handler takes by reference (RFC 0075):
                                        `lower_throw` in clang/src/exceptions.cpp throws a braced list,
                                        `matches`, `caught_object`, `enter_handler`, `rethrown` and
                                        `thrown_again` in clang/src/handlers.cpp follow it;
                                        tests/fixtures/caught_objects.cpp, refused twin driven by
                                        tests/negative/caught_objects.sh
tests/negative/noexcept_bodies.sh       functions declared not to throw: `noexcept_escape` in
                                        clang/src/noexcept_bodies.cpp, `terminating_sites` in
                                        clang/src/throwing_sites.cpp
tests/e2e/passed_objects.sh             objects passed by value, tests/fixtures/passed_objects.cpp
```

Not built: destruction of temporaries and static locals, and by `delete`.

---

## base-conversion

Manifest: `features/base-conversion.yaml`

Normative sources: `CLASS-015` (Annex F.5.1), `CONSTRUCT-148`–`CONSTRUCT-151`
(Annex X.148–X.151), `CONSTRUCT-065`, `CONSTRUCT-074` (Annex X.65, X.74),
`DEFINEDBEHAVIOR-017` (Annex T), `EXPR-025`, `EXPR-031`, `COVERAGE-053` (Annex N.53);
`TRUST.md` §21 (TCB-OBJ-010, TCB-OBJ-013, TCB-AGGREGATE-001); RFC 0029, RFC 0022.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| bridge | Decide whether a class decomposes, or why it does not (`base_decomposition`, `decomposed_bases`): every base holds only data, a polymorphic class has no virtual base, no base is a subobject twice, and no two members, its bases' included, share a name; list its members as one list, each virtual base's first in initialization order, then each other base's in the order Clang lays them out, then its own, checked against the offsets Clang reports (`decomposed_fields`, `record_fields`); refuse a class that does not decompose where it is converted (`convert_type`); find a base member's position in a derived class's list by its declaration (`base_positions`) and renumber an access through it (`field_index_of`, `enclosing_object_class`, `finish_receiver`); assemble the base's value from a derived object's components at those positions at a conversion to a reference to the base, implicit, written or a `dynamic_cast` (`base_upcast`, `upcast_value`, `class_cast_value`, `implicit_upcast_value`); model a downcast only where the object beneath its upcasts is of the class cast to or derives from it, and refuse every other downcast, dynamic_cast and typeid by name (`downcast_origin`, `most_derived_object`, `unknown_dynamic_type`, `dynamic_cast_refusal`); initialize a derived aggregate's bases from their own braced elements, value-initializing a base left out, and value-initialize a class `T{}` or `T()` initializes without a constructor (`collect_leaves`, `implicitly_value_initializes`, `value_initialized`); take a derived class's members as its receiver's places (`base_storage`); hand a base to a call by reference as the places of its members, and copy it out of a derived object as their value (`handed_object`, `argument_group`, `copied_operand`, `lower_whole_assignment`); hand a base of an object followed whole only where the call may write none of it (`handed_upcast`, `evaluate`). | `clang/src/base_subobjects.cpp`, `clang/src/places.hpp`, `clang/src/types.cpp`, `clang/src/access.cpp`, `clang/src/signature.cpp`, `clang/src/expressions.cpp`, `clang/src/base_upcasts.cpp`, `clang/src/refused_casts.cpp`, `clang/src/calls.cpp`, `clang/src/declarations.cpp`, `clang/src/value_initialization.cpp`, `clang/src/aggregate_values.cpp`, `clang/src/aggregate_effects.cpp`, `clang/src/write_scan.cpp` |
| kernel, erasure | Unchanged. | — |

### Required behavior

```text
bases holding only data      their members and the class's own are one list:
                             virtual bases first, once, then the other bases
                             in layout order, then the class's own
a base member                read and written through a derived object, its
                             receiver's included, at its position in the list
a conversion to const B&     the base's value assembled from the components
                             where its members stand; a dynamic_cast to a
                             reference to a base is the same conversion
a downcast to D&             modeled where the object beneath its upcasts is
                             of D or derives from it; refused by name where
                             its dynamic type is not known, is not D (its
                             behavior undefined), or the cast may throw
typeid equality              single class names, by-value parameters and
                             their direct polymorphic base views
dynamic_cast null test       typed null or the address of a complete parameter
                             through unique public bases, including cross-casts
an aggregate initializer     gives each base its own braced element, and
                             value-initializes a base it leaves out
T{} and T()                  value-initialize a class without a constructor
a base handed by reference   the places of its members, which the call may
                             write and no others; refused to unsafe code and,
                             of an object followed whole, to a call that may
                             write it
a copy of a base             its members' values, never the object's first
                             ones
a base member call           runs on the places of the base subobject
other uses                   unknown dynamic classes, repeated subobjects
                             and escaping cast results are refused
```

### Existing surface

```text
tests/fixtures/base_conversion.cpp      one base: every accepted form
tests/fixtures/multiple_inheritance.cpp several bases, virtual bases, a diamond,
                                        constructors and value-initialization
tests/fixtures/downcasts.cpp            downcasts and the dynamic_cast upcast
tests/fixtures/base_objects.cpp         bases written by calls, assigned and copied;
                                        tests/e2e/base_objects.sh, tests/negative/base_objects.sh
tests/fixtures/object_references.cpp    reference locals to objects, resolved by
                                        `bound_object` in clang/src/access.cpp;
                                        tests/{e2e,negative}/object_references.sh
tests/e2e/base_conversion.sh            counts, output, erasure in c++17/20/23/26
tests/e2e/multiple_inheritance.sh       counts, output, erasure in c++17/20/23/26
tests/e2e/downcasts.sh                  counts, output, erasure in c++17/20/23/26
tests/e2e/rtti.sh                       typeid, pointer cast results, native caller and refusals
tests/negative/objective_cpp_interfaces.sh   incompatible RTTI modes in C++ and Objective-C++
tests/negative/base_conversion.sh       every refusal, tests/fixtures/negative/base_conversion_*.cpp
tests/negative/multiple_inheritance.sh  wrong claims and refusals, multiple_inheritance_*.cpp
tests/negative/downcasts.sh             wrong claims and refusals, downcasts_*.cpp
tests/fixtures/written_types.cpp        casts, typeid and qualified members whose types hold
                                        expressions; tests/{e2e,negative}/written_types.sh
tests/fixtures/subset/x148..x151        Annex X rows with their refused twins
```

The checked RTTI subset excludes general `std::type_info` values,
arbitrary pointer origins and throwing reference downcasts.

---

## machine-arithmetic

Manifest: `features/machine-arithmetic.yaml`

For SPECEXPR-007, SPECEXPR-008 and ARITH-010, the proposition builder
(`compiler/obligations/src/generate_propositions.cpp`) combines truth and
definedness through `definedness.cpp`. Retain the first operand's requirements
even when the second would decide the result.

`compiler/automation/src/bitvectors.cpp` identifies finite word inputs
and unsigned slices. `operand_cases.cpp` constructs the proof shared by
interval and bitvector search. `evidence.cpp` checks every candidate
against the original goal, including cache hits (EQ-009, EQ-010).

`compiler/automation/src/smt.cpp` splits guarded integer constraints,
propagates consequences with evidence and reconstructs arithmetic
conflicts using `Refuter::step` (EQ-009, EQ-010, EQ-011).

`stdlib/include/cppl/saturating.hpp` selects the lower or upper limit
using the sign of the exact result on an overflow path (ARITH-015).

`stdlib/include/cppl/algebra.hpp` defines algebraic properties, structures
(monoid through Boolean algebra) and orders as `@def` propositions over
explicit operations and proves each structure Law once, by written bodies
where the automation needs steps (SCHEMA-006, SCHEMA-067, SCHEMA-070). A Law
owes only the structure parts it uses, so that its premises stay
dischargeable at concrete carriers. Its instance Laws at `@Z` and `@N` are
proven like any other Law; `e2e_math_algebra` applies the abstract Laws there.
The same header derives the lattice of an order: `join_of` and `meet_of`
state least upper and greatest lower bounds, a meet is a join of the converse
order (`order_dual`), and `order_lattice`, `order_join_monoid` and
`order_bounded_lattice` prove the lattice, monoid and bounded lattice of any
partial order with those bounds once.
Fields (`field`, `nonzero_inverse`) and ordered rings (`ordered_ring`,
`monotone_addition`, `nonnegative_product`) follow the same pattern: the
field and ordered ring Laws owe only the parts they use, and
`integer_ordered_ring` is assembled from the integer instance Laws.

`stdlib/include/cppl/collection_algebra.hpp` states collection Laws over the
observations `size`, `at` and `contains` (CXXTYPE-006, CXXTYPE-016). Set
union, intersection and difference are `@def` specifications by membership,
so a Law covers every operation that meets them. Equality comes from the
extensional reader rule through `set_extensional` and `seq_extensional`,
invoked at terms. `seq_equal_by_reads` compares reads below both lengths
without a default element and `seq_empty_unique` uses two zero lengths.
The subset order is a partial order whose join and meet
are union and intersection. The set lattice, union monoid and subset
characterizations are the abstract order Laws invoked at that order, and
distributivity and difference Laws are proven pointwise.

`stdlib/include/cppl/vector_algebra.hpp` proves that sized vectors inherit the
structures of `algebra.hpp` from their elements (SCHEMA-031, SCHEMA-070,
CXXTYPE-016). Vector operations are `@def` specifications by reads
(`pointwise`, `pointwise_unary`, `constant_vector`). Each property is shown at
one index (`_at`), then for both cases of the bound (`_index`, a `cases`
split), then as an equality through `vector_extensional`. `pointwise_ring`
and `pointwise_distributive_lattice` assemble the structures.
`vector_equal_by_reads` compares guarded reads at a common dimension.
`vector_empty_unique` gives equality at dimension zero for any element type.

`stdlib/include/cppl/multiset_algebra.hpp` states multisets as `@Map<@Z,@N>`
with `count` reading zero at an absent key (SCHEMA-028, SCHEMA-070).
`submultiset_preorder` and `same_counts_equivalence` instantiate the abstract
order and equivalence of `algebra.hpp`. The `multiset_sum_*` Laws hold of any
operation specified by `multiset_sum` and reduce to small `count_*` Laws over
naturals at one element.

`stdlib/include/cppl/sequence_algebra.hpp` states Laws of the SCHEMA-085
sequence constructions over a rigid element type. The encoder expands
each construction into its observations. Concatenation is associative
with the empty sequence as identity. Reversal exchanges the operands.
Slice reads carry the bounds of both indices. Composition of transforms
uses a pointwise equation. `reverse_involutive` supplies its natural
index arithmetic as a written `let` fact.

`stdlib/include/cppl/matrix_algebra.hpp` reads a matrix as a sized vector of
sized rows (SCHEMA-031) and proves each matrix structure by two invocations of
the `pointwise_*` Laws of `vector_algebra.hpp`, at the elements and at the rows.

`stdlib/include/cppl/set_algebra.hpp` and `stdlib/include/cppl/map_algebra.hpp`
state Laws of the SCHEMA-085 set and map constructions over a rigid element or
key type; a map Law takes the SCHEMA-028 equality decision of its key type as
the premise `equality_decision(K, d)`. The encoder expands each construction
into its observations, so the Laws need no reader rule of their own.

`stdlib/include/cppl/rational.hpp` defines the rational numbers as the
SCHEMA-086 quotient `Rational` over pairs of a numerator and a denominator less
one, with sum, product, negation and strict order as SCHEMA-087 lifts. The
`ratio_*` Laws are over integers and pairs: they prove the claims the automation
cannot (SCHEMA-096) and the bodies of the `rational_*` Laws, which cite them at
quotient values. No reader, trust entry or domain is added; `@Q` stays refused
(CXXTYPE-005).

`stdlib/include/cppl/checked.hpp` states the flag and residue using the
pure overloads in `integer_operations.hpp` (ARITH-015, ERASE-019).
`arithmetic_premises.cpp` uses `convert_equality` to transport the
postcondition to a representability test that case analysis can use.

`stdlib/include/cppl/wrapping.hpp` uses the ordinary checked builtins at
the chosen width. The frontend records class template membership on pure
markers. Elaboration admits definitions only for resolved specializations,
so unused static members contribute no facts (TEMPLATE-001, PURE-005).

`bit_bounds.cpp` and `bit_lemmas.cpp` build evidence for nested operands
and common bounds. The Clang bridge checks constant evaluation and
identifies numeric library calls. `numeric_library.cpp` states the
orderedness and representability obligations for the selected overload.

Normative sources: `ARITH-001`–`ARITH-019` (SPEC §29), `EQ-002`, `EQ-009`
(SPEC §7.1.1, §7.5), `UB-001`, `UB-002` (SPEC §31), `DEFINEDBEHAVIOR-001`–
`DEFINEDBEHAVIOR-005` (Annex T), `ADMISSIBLE-005` (Annex U.5), `EXPR-031`
(Annex B.20), `CONSTRUCT-021`, `CONSTRUCT-033`–`CONSTRUCT-037` (RFC 0022);
FOUNDATIONS §33, §35–§37;
`TRUST.md` §5.2, §17; RFC 0006, RFC 0019.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| kernel | The total primitives `add_fits`, `sub_fits`, `mul_fits`, `quot`, `rem` and `convert`: typing, folding on literals, and the linear constraints each is stated by. A conversion's operand type is read from the binders the check stands under. | `kernel/src/term.cpp`, `kernel/src/context.cpp` (`type_of_impl`), `kernel/src/arithmetic.cpp` (`normalize_primitive`), `kernel/src/linear.cpp` (`Builder::truth`, `define_conversion`, `define_division`, `product_always_fits`) |
| refutation | Examine a wide multiple of `2^width`, and a quotient by a constant, value by value over the integers the constraints leave it. Untrusted. | `compiler/refutation/src/refute.cpp` (`project`, `window_of`) |
| bridge | Read each implicit conversion between modeled integer types and each explicit integral cast as a `Conversion`, `/` and `%` as operators, unary `-` as `Minus`, a negated literal and a character literal as literals, `<<`, `>>`, `&`, `|`, `^` as operators, `~x` as `x ^ ~0` at the promoted type, and `/=`, `%=`, `<<=`, `>>=`, `&=`, `|=`, `^=` as updates, a shift's count keeping its own promoted type. A conversion between an integer type and `bool` is `x != 0` one way and the conversion of 0 or 1 the other (`boolean_conversion`); an enumeration is the integer type of its values, the narrowest holding its enumerators where the underlying type is not fixed, and an integer cast to such an enumeration is a `Conversion` marked `enumerated`, owing its values (`enumeration_cast`, `enumeration_promotion`). Every operation keeps the common type Clang gave it; an update is computed in the type C++ computes it in and converted back (`scalar_conversion`). Every other conversion stays refused, and so does every read of a volatile object: where a conversion shows it (`same_read_type`), where no node does, as in braces, and in an update (`volatile_read_refusal`, asked of the access, since the members of a volatile object are volatile and their declarations do not show it). | `clang/src/expressions.cpp` (`build_expression`), `clang/src/conversions.cpp` (`integral_conversion`, `boolean_conversion`), `clang/src/enumerations.cpp`, `clang/src/writes.cpp` (`lower_update`) |
| elaboration, VIR | Carry `Minus`, `Conversion` with its `written`, `stored` and `enumerated` marks, `Div` and `Rem`. | `compiler/elaboration/src/elaborate_expressions.cpp`, `vir/include/cppl/vir/expr.hpp`, `vir/src/vir.cpp` |
| obligations | State each operation with its total primitive; find the operations an expression evaluates and the `?:` outcomes guarding each (`&&` and `||` are routes or connectives, never values there); owe each condition on the path, supposing only the postconditions of calls sequenced before it; owe, at a cast marked `enumerated`, that the value is one of the enumeration's (`Definedness::Enumeration`); conjoin a specification's conditions into what it states; refuse such operations in a pure definition and in a claimed law's arguments. | `compiler/obligations/src/definedness.cpp`, `compiler/obligations/src/generate_terms.cpp` (`TermLowering`), `compiler/obligations/src/generate_propositions.cpp` (`lower_proposition`), `compiler/obligations/src/contracts_evaluation.cpp` (`Conditions::evaluate`, `owe_definedness`) |
| Operands | Give a construct the operands C++ evaluates and nothing its type, its qualifier or its template arguments hold; see through a node Clang adds only where it spans exactly its operand; read `T()` of a scalar type as its zero; refuse by name each other construct libclang exposes no kind of (EXPR-031). A reader of a written type, and a scan of the names a text mentions, asks for every child instead. | `clang/src/cursors.cpp` (`children_of`, `written_children_of`, `implicit_operand`, `cast_operand`, `value_initialization`), `clang/src/literals.cpp` (`unexposed_value`), `clang/src/refused_constructs.cpp` (`unexposed_construct`) |
| Specification expressions | Visit both operands of a binding in an evaluated value, including a discarded comma operand (EXPR-020, ARITH-010). | `clang/src/effect_steps.cpp`, `compiler/obligations/src/definedness.cpp` |
| Comma propositions | Refuse a proposition that is a comma expression, at the comma (SPECEXPR-009). Read what each function the projector wrote returns, of a Law, a clause, a refinement, `assume` or `let`, and what a loop's invariant local holds, through the shape of its formal syntax; skip parentheses and each conversion that spans exactly its operand; see through the `!` the projector wrote around the body of a negated quantifier (`ProjectionShape::negated`). A Law keeps its own name and is known by its place (`Selection::law_offsets`). | `clang/src/stated_commas.cpp`, `clang/include/cppl/clang/bridge.hpp`, `compiler/source/include/cppl/source/projection.hpp`, `compiler/frontend/src/formal_projection.cpp`, `compiler/analysis/src/analyze.cpp` |
| Checked arithmetic | Check the builtin declaration, operand ranges and destination. Model the write and the flag together on each evaluating path. Prove a known flag by linear arithmetic, product bounds or a quotient guard before substituting it as a value. | `clang/src/overflow_builtins.cpp`, `clang/src/write_scan.cpp`, `compiler/automation/src/arithmetic.cpp` |
| Expectations | Read a call of the builtin `__builtin_expect(e, c)`, known by its declaration and not by its name, as `e`. Take a literal `c` at once; follow any other through a closed list of constructs into the functions it calls, and refuse it by the first one that may do something else in the call than in a constant expression; note where the unit's text writes it, and ask Clang in a second parse, which keeps every line and column, whether it is a constant expression there. Refuse the unit at each `c` that is none (ARITH-019). | `clang/src/expectations.cpp` (`expected_value`, `evaluated_apart`, `called_definition`, `ask`, `parse`) |
| obligations: shifts and bitwise operators | State `a << k` as `mul_wrap(a, 2^k)` and `a >> k` as `quot(a, 2^k)`, the power a literal for a constant count and otherwise selected by the count's value over every count below the width its type reaches; state `&`, `|` and `^` over the unsigned reading of the operands, a constant mask as remainder runs and two unknowns bit by bit, read back through `convert` at a signed type. No kernel primitive is added. Owe a count in range at its own type in every C++ mode, and before C++20, for a signed shift, a nonnegative operand and, shifting left, `a <= max >> k`. Refuse, before building it, a term whose shift and bitwise operations would state more than `kMaxBitTermNodes` nodes, charged per value across its operations and checked again for a signed left shift's condition. | `compiler/obligations/src/bits.cpp` (`shifted`, `bitwise`, `by_count`, `greatest_shifted`, `bitwise_nodes`, `shift_nodes`, `oversized_bit_term`), `compiler/obligations/src/generate_terms.cpp` (`bit_nodes_`), `compiler/obligations/src/definedness.cpp` (`own_sites`, `definedness_condition`) |
| automation, driver | Pass binder types to the constraint builder; name the operation, the condition and the types in a failed obligation; count defined operations. | `compiler/automation/src/arithmetic.cpp`, `compiler/automation/src/evidence.cpp`, `compiler/driver/src/pipeline.cpp`, `compiler/driver/src/driver.cpp` |
| Unsigned equality and order | Scale both sides by the inverse of the odd part of a coefficient in the promoted ring. Preserve the power of two in the equation. Supply equality elimination to the kernel and check order consequences with arithmetic certificates at the types Clang resolved (ARITH-003, EQ-002, EQ-009, EXPR-012, EXPR-013). | `clang/src/expressions.cpp`, `compiler/automation/src/arithmetic_rewriting.cpp` |
| automation: paths no value takes | Carry each premise to the values the other premises give its variables (`v == 64`), by equality elimination, and refute one whose sides come to different literals there: the condition of a branch never taken, such as `v % v != 0`. The path then proves any claim (VERIFIED-014). | `compiler/automation/src/refuted_premises.cpp` (`by_valued_premises`) |
| bridge: computed indices | State what an element holds after a write at a computed index, and what a read there gives, by restating the index at each position: unsigned sums, differences, products, bitwise operators and conversions, and a quotient, a remainder or a shift whose right operand is a literal that leaves it defined for every value (ARITH-006, ARITH-008). Any other index leaves the elements unknown. | `clang/src/storage_reads.cpp` (`restated_freely`, `stored_value`) |
| automation: products | Relate each product of unknowns a goal or fact mentions to its factors, once per goal outside the rewriting pass: guess each factor's range by bound propagation and keep each end a linear step proves; build monotonicity of a product over a bounded range by unsigned induction, and from it the bounds and McCormick inequalities of a product of two ranges, the bounds of a square by its sign, and the order of two products with a common nonnegative factor; check each lemma with the kernel, use it by quantifier and implication elimination with linear premises, and keep only the facts a step's certificate draws on. Prove a signed product's `mul_fits` by rewriting each operand to its conversion through the narrowest type holding its range. Untrusted; no kernel change. | `compiler/automation/src/nonlinear.cpp` (`nonlinear_evidence`, `Leaf`), `compiler/automation/src/nonlinear_lemmas.cpp` (`Lemmas`, `linear`, `apply`), `compiler/automation/src/arithmetic.cpp` (`Prover::prove`, the hook) |
| automation for division | Instantiate checked product and quotient bounds. Split on a quotient used as a divisor. Where it equals zero, substitute that value in its product and use the reconstruction identity. For a value divided by itself, state the remainder 0 and, where the value is not zero, the quotient 1. Keep the nonzero and overflow obligations on source operations. | `compiler/automation/src/operand_cases.cpp`, `compiler/automation/src/quotients.cpp`, `kernel/src/int_facts.cpp`, `formal/rocq/IntFacts.v` |
| Signed product under a quotient guard | Prove its sign by cases on the positive divisor, sharing a checked monotonicity lemma between the direct bound and the bound through the remainder. Require the factor strictly away from zero for a strict sign. | `compiler/automation/src/quotients.cpp` (`GuardedProduct`), `compiler/automation/src/nonlinear_lemmas.cpp` |
| Conversion of an unsigned product | Establish a bound through the quotient of the signed maximum by one factor. Prove the comparison in each divisor interval, then check the original conversion obligation (ARITH-008). | `compiler/automation/src/quotients.cpp`, `compiler/obligations/src/definedness.cpp` |
| Updates across verified calls | Compare constant dividends over a common positive divisor. Bound a product in a proven postcondition at the version it describes, then check the next promoted operation and the conversion back to storage (ARITH-008, ARITH-013). | `compiler/automation/src/quotients.cpp` |
| automation: bitwise bounds and counts | Where a goal's normal form multiplies the bits of two small operands at every position, instantiate one lemma for their unsigned type stating `a & b <= a`, `a & b <= b`, `a <= a | b`, `b <= a | b`, `a ^ b <= a | b` and, where `a <= max - b`, `a | b <= a + b`; build it once for each type and thread from a leaf lemma (McCormick inequalities of two bits), a halving lemma and a merge lemma for each pair of block lengths, blocks of positions summed by quotients of the operands, each supposed once by a cut, and have the kernel check each lemma and the whole. Take cases on a shift's count from the root of its selection, under `kMaxCountSplits`, closing a case the premises exclude by their refutation. At a leaf, `operand_cases.cpp` proves a second count equal to a literal before substituting in the goal or in a premise. The kernel checks the resulting proof. | `compiler/automation/src/bit_bounds.cpp` (`bitwise_evidence`, `Bounds`, `Scope`), `compiler/automation/src/selections.cpp` (`selection_in`), `compiler/automation/src/arithmetic.cpp` (`by_conditional`), `compiler/automation/src/nonlinear.cpp` (the hook) |
| refutation: equalities | Substitute each equality a system states, as the two rows `e <= 0` and `-e <= 0`, for the unknown of it the fewest rows mention, before combining every pair of rows that bound an unknown from above and below: the same projection, which leaves no more rows than it was given. Where a substitution would leave the core's integers or the rows outgrow `kMaxRows`, eliminate again by every pair. Untrusted; the kernel checks each certificate; no kernel change. | `compiler/refutation/src/refute.cpp` (`substitution`, `combined`, `eliminate`, `Search::solve`) |
| automation: comparisons as values | Where nothing else closes a goal, take cases on a comparison a premise states as a value -- `int(r) == int(x > 0)`, the promoted equality of a `bool` postcondition, or an implication premised on its truth -- or a goal computes as a value, as `b + 7u` converts a `bool` -- by conditional elimination, and restate a premise or the goal whose comparison a premise in scope decides with that value in its place, by equality elimination; bounded by `BooleanBudget`, and a failed attempt gives back the search budgets it spent. | `compiler/automation/src/boolean_cases.cpp` (`boolean_case_split`), `compiler/automation/src/arithmetic.cpp` (`by_implied_or_selection`) |
| automation: equal converted Booleans | A fact `T(a) == T(b)`, or `T(a) != T(b)`, of two Booleans converted to one integer type, with a fact in scope stating the value of one of them, gives the other's value as a further fact for arithmetic: a converted Boolean is 0 or 1 and the two differ at every width. Its evidence is the implication `T(a) == T(b) -> a == v -> b == v`, proven under its own hypotheses by conditional elimination on `b`, both values substituted by equality elimination and the impossible case refuted by linear arithmetic, then applied to the facts; at most `kMaxConvertedBooleanFacts` per scope. A negation or an integer equality test as a side is left out. | `compiler/automation/src/converted_booleans.cpp` (`converted_boolean_facts`), `compiler/automation/src/arithmetic_premises.cpp` (`Prover::scope`) |
| automation: converted negations | A fact that compares a conversion of `!b` with a constant, `T(!b) != 0` or such a comparison stated true or false, gives the value of `b`: arithmetic reads `T(b)` as the value of `b`, and `!b` as a Boolean of its own. Its evidence is by cases on `b`, the other value substituted into the fact and refuted by linear arithmetic, closed and applied as above and counted in the same bound. Where the other value is stated already, the pair refutes the scope. | `compiler/automation/src/converted_booleans.cpp` (`negation_compared`, `decided`) |
| automation: failed witness searches | When no candidate proves an existential, the refusal notes the binder type, the closed values and the number of goal and premise terms tried, and the search bounds; for a type with no closed term in the kernel calculus and none in scope it says nothing could be tried. The outermost failed search of the attempt is kept. | `compiler/automation/src/arithmetic_premises.cpp` (`Prover::by_witness`), `compiler/automation/src/refuter.hpp` (`Refuter::witnesses_tried`), `compiler/automation/src/evidence.cpp` (`witness_note`) |
| driver, bridge | Check the reported Clang release against the loaded libclang before verification. Ask the Clang driver which target triple it selects, which its compile job runs with and which configuration files it reads; give libclang that target and exactly those files; refuse the unit unless libclang reports having resolved it for the driver's effective triple, and where one of its compile jobs reads a response file (`asked_jobs`). Read an Apple deployment target and the semantics of Objective-C++ from every job of the one compile that `-save-temps` or `-fembed-bitcode` splits up, and refuse a program compiled more than once (`one_compile`). | `compiler/driver/src/target.cpp` (`compile_target`, `apple_deployment`, `objective_c_semantics`, `analysis_arguments`), `compiler/driver/src/pipeline.cpp` (`run_pipeline`), `clang/src/bridge.cpp` (`parse`) |
| driver | Read which arguments are an option's values from Clang 22's option table, and every argument after `--` as an input (`./-E` for one named `-E`); read each other spelling of `-MD`, `-MMD` and `-MF` as those (`dependency_options`), so one list of names serves every command and question; hand a command to Clang unread only for an option with which Clang compiles and links nothing (`kPassthroughOptions`), which `-v` is not; print with `-v` the commands that make the program, not those that only ask Clang (`verbose` in `arguments.cpp`); hand on the preprocessing, analysis and runtime compile commands cut only between one option with all its values and the next; leave out of the compile of a runtime program the options only preprocessing reads (`preprocessing_only`), `-isysroot` not among them for the systems whose driver reads the deployment target and the SDK version there (`reads_sdk`), and give the analysis what that leaves (`runtime_arguments`, COMPAT-ARGS-001); tell apart what `-Wp,` and `-Xpreprocessor` hand on (`handed_options`), refuse a unit compiled from its preprocessed text for an option which that compile would lose (`lost_option`), and leave out of what CPPL reads the options that only say how a text or a dependency rule is printed (`without_printing`, `without_handed_rule`); give the analysis each configuration file where the driver found it, never the name again; refuse a unit with C++L whose command line names a response file, or while `CCC_OVERRIDE_OPTIONS` is set. | `compiler/driver/src/options.cpp` (`separate_values`, `parse`), `compiler/driver/src/arguments.cpp` (`base_arguments`, `runtime_arguments`, `compile_arguments`, `response_file`), `compiler/driver/src/driver.cpp` (`compile_unit`), `compiler/driver/src/target.cpp` (`analysis_arguments`, `argument_editing_environment`), `compiler/driver/src/pipeline.cpp` (`run_pipeline`) |

### Required behavior

```text
signed + - * and unary -     owe add_fits / sub_fits / mul_fits of their operands
/ and %                      owe a nonzero divisor; signed, not MIN over -1
a << k and a >> k            owe 0 <= k for a signed count and k < width,
                             in every C++ mode; before C++20, signed, a
                             nonnegative operand and, shifting left,
                             a <= max >> k
& | ^ ~                      owe nothing: each is exact over the bits
a conversion to signed T     owes that the value fits T, in every C++ mode
unsigned + - * and -, and a  owe nothing: C++ defines them modulo 2^width
  conversion to unsigned
an obligation                is owed on the path that evaluates the operation,
                             under its guards and the calls sequenced before it,
                             and holds on the rest of the path
a specification's condition  states its operations' definedness as well
a pure definition            evaluates no such operation
a law instance's argument    evaluates no such operation
the runtime program          is unchanged: no check is added
a comparison as a value      cases on it, each premise restated with its value
                             (a `bool` call's `result == (x > 0)` as a branch
                             or loop condition)
```

### Existing surface

```text
tests/kernel/definedness_test.cpp          folding against a host evaluator, every 8-bit pair, typing, certificates
tests/unit/definedness_arithmetic_test.cpp constraints: every pinned 4-bit value proven, no false one
tests/fixtures/signed_arithmetic.cpp       every accepted twin, run and checked
tests/e2e/signed_arithmetic.sh             counts, runtime values, erasure in three standards
tests/negative/signed_arithmetic.sh        every rejection, written out in tests/fixtures/negative/arith_*.cpp
tests/e2e/arithmetic_properties.sh         the verifier's decision and value against the host, from a seed, C++17 and C++20
tests/unit/bit_operations_test.cpp         shift and bitwise terms against the host at widths 1..64, both signednesses
tests/fixtures/bit_operations.cpp          shifts and bitwise operators, accepted twins, run and checked
tests/fixtures/bit_operations_adversarial.cpp  64-bit, narrow-count, guarded, clause, invariant, promotion and mask edges
tests/e2e/bit_operations*.sh               counts, runtime values, erasure in three standards
tests/negative/bit_operations*.sh          every rejection, in tests/fixtures/negative/bits_*.cpp, by language mode
tests/negative/bit_term_bound.sh           terms past kMaxBitTermNodes refused under a memory and CPU cap, never a crash
tests/fixtures/specification_chains.cpp    chains of `||`, `&&`, the two alternating and `?:` owing definedness, run and checked
tests/e2e/specification_chains.sh          proven under a memory and CPU cap, run and erased, in three standards
tests/negative/specification_chains.sh     late operands undefined where reached refused; past kMaxSpecificationNodes refused by name
tests/fixtures/term_short_circuits.cpp     a term's `&&` and `||` beneath `!` and compared with results, their second operand guarded; checked subtraction
tests/e2e/term_short_circuits.sh           proven, run and erased in three standards
tests/negative/term_short_circuits.sh      second operands undefined where the first selects them refused in three standards
tests/negative/comma_propositions.sh       propositions that are comma expressions refused at the comma; separators accepted, rechecked and run
tests/fixtures/nonlinear_arithmetic.cpp    products, squares, orderings and divisions bounded by constants, run and checked
tests/e2e/nonlinear_arithmetic.sh          counts, runtime values, erasure in three standards
tests/negative/nonlinear_arithmetic.sh     a bound one past, an overflowing product, false claims of each shape
tests/unit/nonlinear_arithmetic_test.cpp   lemmas put to the kernel, refused where a product could wrap or a proof is swapped
tests/fixtures/unsigned_quotients.cpp      checked products, divisor order, quotient and remainder identities
tests/fixtures/feature_interactions.cpp    shifts and an enumeration cast beside existentials, throw and proof let
tests/e2e/feature_interactions.sh          proven, run and erased in three standards
tests/negative/feature_interactions.sh     one change each refused by mode; witness definedness; a C++20-only witness
tests/unit/arithmetic_test_booleans.cpp    a comparison stated as a value, taken cases on and restated, and no more
tests/fixtures/bool_call_conditions.cpp    a bool call as if, else-if, !, &&, ||, ?:, condition variable, local, loop condition
tests/e2e/bool_call_conditions.sh          counts, runtime output and erasure in three standards
tests/negative/bool_call_conditions.sh     claims the callee's postcondition does not give, by position
tests/fixtures/bool_integers.cpp           a bool as an integer: in place, local, negated, branch-set, parameter, call, loop
tests/e2e/bool_integers.sh                 counts, runtime output and erasure in three standards
tests/negative/bool_integers.sh            swapped, constant and missed values refused by position
tests/fixtures/unscoped_enumerations.cpp   enumeration values: unfixed narrowest types, casts both ways, bit-fields
tests/e2e/unscoped_enumerations.sh         counts, runtime output and erasure in three standards
tests/negative/unscoped_enumerations.sh    casts past the values, named-only and fixed-type claims, unread types
tests/unit/bit_bounds_test.cpp             bitwise bounds put to the kernel at 8, 32 and 64 bits, signed, and one past refused
tests/fixtures/bit_bounds.cpp              bounds of &, |, ^ of two unknowns and shifts by an unknown count, run and checked
tests/e2e/bit_bounds.sh                    counts, runtime output and erasure in three standards
tests/negative/bit_bounds.sh               one step past each bound refused with its counterexample, by position
```

Not built: a shift or any other operation in a pure definition, even one
defined unconditionally; a claim about shifts by two different unknown counts,
whose splits multiply past `kMaxCountSplits`; a fact about the bits of a
bounded operand, such as `(x | y) <= 255` of two `unsigned char` values, and a
bound of `&`, `|` or `^` whose operand is itself one of them, left unproven;
a cast to an enumeration whose fixed type is not
read from its printed declaration, or whose enumerators are all 0, refused by
name. Left unproven: a quotient by an unknown
divisor other than the dividend itself; a product whose factors the path does not bound by constants, of more
than four factors, of `@Z` values, or past six products in one goal; and a
signed product whose factors' ranges, rounded out to powers of two, admit a
product the type cannot hold.

---

## Library values in records

STDMODEL-001, STDMODEL-003 to STDMODEL-005, CONSTRUCT-112, STDOBL-022
and STDOBL-023 apply. The Clang bridge resolves products in
`product_types.cpp` and `product_comparison.cpp`, and initializes sum
members in `sum_members.cpp`. Structured bindings use the usual access
resolver. A sum member remains one versioned place. Whole-record binding
in `compiler/obligations/src/aggregates.cpp` requires the state and every
payload projection. The library model follows the claim through calls.

## standard-library

Manifest: `features/standard-library.yaml`

For incoming scalar owners, `body_entry.cpp` checks the entry grant and
`smart_pointers.cpp` lowers each read with an engagement obligation
(STDOBL-024, VERIFIED-048).

| Component | Responsibility | Paths |
| --- | --- | --- |
| Identity of the library | Tell what the library gives from what the program or a third party's header defines, specializes or adds in namespace `std` (`library_entity`, `library_kind`, `is_standard_template`; STDMODEL-001). | `clang/src/implementation_entities.cpp`, `clang/src/types.cpp` |
| Scalar and array calls | Resolve the public declaration, complete ranges and native operand types. Use one term for clauses and summaries (STDMODEL-001, STDOBL-043). | `clang/src/library_predicates.cpp`, `compiler/obligations/src/computed_library.cpp` |
| Sum comparisons | Compare active states and held payloads. Keep floating comparisons distinct from datum equality. Check fallback arguments on both paths (STDMODEL-003 through STDMODEL-005, FLOAT-003). | `clang/src/sum_types.cpp`, `compiler/obligations/src/library.cpp`, `compiler/obligations/src/float_terms.cpp` |
| Local smart pointers | Track the allocation held by each local handle, enforce live ownership and route pointee access through shared storage (STDOBL-024 through STDOBL-026). | `clang/src/smart_pointers.cpp`, `clang/src/writes.cpp` |
| Model dependencies | Carry nested dependencies and the header-selected libc++ release through contracts, reports and interfaces (STDMODEL-018, TUBOUND-014). | `compiler/elaboration/src/body_walks.cpp`, `compiler/driver/src/library_specification.cpp`, `resource/models/src/configuration.cpp` |

## verified-sequences

Manifest: `features/verified-sequences.yaml`

For STDMODEL-028 and STDOBL-018, `clang/src/formal.cpp` checks the character view's read
permission and `clang/src/formed_places.cpp` requires it on each access.
`compiler/obligations/src/contracts_evaluation.cpp` checks the forwarded
parameter identity. The interface and VIR archive retain the StringView model.

For VERIFIED-049 and STDMODEL-029, `clang/src/sequences.cpp` and
`clang/src/sequence_statements.cpp` check range formation and retain
the view generation. `compiler/obligations/src/library.cpp` states the
length bounds and the prefix and suffix summaries.

Normative sources: `STDMODEL-010`–`STDMODEL-029` (SPEC Annex J.17),
`STDMODEL-002`, `STDMODEL-006`, `STDMODEL-007` (Annex J.2, J.7, J.8),
`STORAGE-008`; `TRUST.md` §28.1; `ARCHITECTURE.md` §66.1; `COMPATIBILITY.md`
§50.1; RFC 0020.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| representation | Name the models (`Vector`, `String`, `Span` beside `StdArray`), the library operations, and a call's library mark. | `compiler/source/include/cppl/source/representation.hpp` |
| formal projection | Read a capability conjoined with ordinary predicates as a conjunction of shapes. Rewrite `!` before a formal proposition over its parts (`negation`), refusing one that states a capability (`states_resource`). | `compiler/frontend/src/formal_projection.cpp` |
| Fixed arrays | Bind a local of extent zero as an empty product, preserving evaluation and model dependencies. Compare only settled values and reject every subscript. | `clang/src/declarations.cpp`, `clang/src/aggregate_values.cpp`, `clang/src/product_comparison.cpp`, `clang/src/sequences.cpp` |
| Array clauses | Resolve member positions to receiver parameters. Visit the index and extent in the selected state, prove the bound under the evaluation guards and audit coverage. | `clang/src/sequences.cpp`, `compiler/elaboration/src/elaborate_elements.cpp`, `compiler/obligations/src/{definedness.cpp,entry_values.cpp,coverage_values.hpp}` |
| Sequence calls | Bind a returned owner after evaluating the call and its effects. Require distinct assignment operands. Preserve the source of a converted span when checking and auditing the capability. | `clang/src/{sequence_statements,sequences,expressions}.cpp`, `compiler/obligations/src/{contracts_evaluation.cpp,coverage_partial.hpp}` |
| Sequence interfaces | Bind a library storage constructor's dependent exception specification to its declaration across units (TUBOUND-004). | `clang/src/abi_snapshot.hpp` |
| bridge | Recognize a specialization by its declaration in `std`; read its element type as the declaration writes it, through aliases, alias templates, `decltype` and `auto`, since the arguments of an alias template are its own, and refuse a spelling that is not followed where a refinement type is declared; refuse an unmodeled element type, allocator, extent or member by name; give a sequence local a storage generation; form element places at it and owe their bound; lower construction and mutators as library calls with the container's post-state in effect position 0; owe a refinement of a whole local by its construction and by each later version of its root; end views and element references at a new generation and refuse a use after, naming the operation; refuse a span that could outlive its container; read an element selection or a size observation on a span local formed from a whole `std::array` as that operation of the array, so every analysis follows the array's places, name the array wherever an unsafe block names the span, and refuse every other use of such a span (STDMODEL-031); check a call's views against the containers it may reallocate; accept a span parameter only with its capability. | `clang/src/types.cpp` (`convert_type`, `sequence_refusal`), `clang/src/sequences.cpp` (`viewed_array`, `unmodeled_array_view_use`), `clang/src/unsafe.cpp` (`collect_named`), `clang/src/written_types.cpp` (`written_element_type`), `clang/src/refinements.cpp` (`sequence_element`, `array_element_refinements`, `object_refinements`), `clang/src/library_arguments.cpp` (`refined_library_argument`), `clang/src/access.cpp` (`stale_borrow`), `clang/src/sequences.cpp` (`sequence_call`, `library_call`), `clang/src/formed_places.cpp` (`resolve_sequence_element`), `clang/src/calls.cpp` (`handed_storage`, `view_arguments`), `clang/src/sequence_statements.cpp` (`lower_sequence_statement`, `lower_sequence_declaration`), `clang/src/lowering.cpp` (`extract_body`), `clang/include/cppl/clang/ast.hpp` |
| elaboration | Carry each call's library mark; record the models a function's signature, contract and body use; split a mixed `expects` into its capability and predicate channels. | `compiler/elaboration/src/elaborate_contracts.cpp`, `vir/include/cppl/vir/expr.hpp`, `vir/include/cppl/vir/module.hpp` |
| obligations | State every library operation's summary once; owe its precondition and suppose its postcondition at the call as a verified callee's; owe a span argument's and a `data()` argument's capability and extent. | `compiler/obligations/src/library.cpp`, `compiler/obligations/src/contracts_evaluation.cpp` (`evaluate`, `suppose_call`, `owe_capabilities`), `compiler/obligations/src/generate.cpp` |
| trust closure, driver | Close each claim over the models its function and its verified callees use; list those claims; never count one assumption-free. | `compiler/obligations/src/trust.cpp`, `compiler/driver/src/driver.cpp` |

### Required behavior

```text
a subscript                 owes its index below the length current where the
                            element place is formed
front() and back()          use the same element places and require nonemptiness
an owning string end mark   reads as zero at the same root's current length
a modeled operation         is its trusted summary: precondition owed,
                            postcondition over the length supposed
an operation that may       gives the storage a new generation; an element
reallocate, shrink,         place formed before is not matched again, and a
replace or move it          view or element reference used after is refused
a span                      is formed only over a container that outlives it,
                            is never returned, assigned or passed by reference
a span parameter            holds nothing by existing; its capability is
                            stated and owed at every call
a call                      is never handed a view of a container it may
                            reallocate
a refined element type      is owed at every entry, and supplied at a read
                            only while every write was modeled
a moved-from container      has no facts
a claim resting on a model  is listed with it, never assumption-free
the subset                  erases to the program's own code
```

### Interactions

```text
sequences x refinement types           STDMODEL-020, REFINE-010
sequences x memory capabilities        STDMODEL-016, STDMODEL-017, ARCH-CAP-001
sequences x aliasing                   STDMODEL-015, ARCH-REGION-001
sequences x loops                      STDMODEL-015
sequences x unsafe                     STDMODEL-015, TCB-UNSAFE-003
sequences x verified-call composition  STDMODEL-016, STDMODEL-018
sequences x trust propagation          STDMODEL-018, TCB-LIB-006
sequences x erasure                    STDMODEL-022, ERASE-002
```

### Existing surface

```text
tests/fixtures/containers.cpp                  every accepted use, each the twin of a refusal
tests/e2e/containers.sh                        the report, runtime values, erasure at -O0/-O2 in C++20, C++23 and C++26
tests/negative/containers.sh                   every rejection, written out in tests/fixtures/negative/container_*.cpp
tests/fixtures/equivalence/containers.cpp      erasure against a hand-erased twin
tests/fixtures/sequence_attacks.cpp            the accepted twin of every storage, bounds and aliasing attack
tests/e2e/sequence_attacks.sh                  those twins proven and run, alone and across translation units
tests/negative/sequence_attacks.sh             the attacks, in tests/fixtures/negative/sequence_attack_*.cpp
tests/negative/sequence_generations.sh         every storage event against every view kind, and where the event stands
tests/e2e/sequence_generations.sh              every view kept by what leaves its storage, each computing its value
tests/negative/sequence_boundaries.sh          every bound, alias, call, unmodeled member and content-invariant edge
tests/e2e/sequence_boundaries.sh               the accepted twin of each edge, proven and run
```

Not built: iterators, range-based `for`, `at`, `front`, `back`, `insert`,
`erase`, `resize`, `emplace_back`, `subspan`, static-extent spans,
`std::string_view`, element types other than integers and `bool`, refined
element types on parameters, and a `std::array` a reference designates; each
is refused.

---

## runtime-validation

Manifest: `features/runtime-validation.yaml`

Normative sources: `RUNTIMECHECK-001`–`RUNTIMECHECK-021` (SPEC §28, §28.1,
§28.5), `WORD-013`, `ERASE-012`, `ORTHOCHECK-*`, `INTERACT-022`, `INTERACT-023`,
`EDGECASE-079`, `REFINE-017`, `REFINE-018`; `GRAMMAR.md` 16.1; `TRUST.md` §26.3,
§31.1, §36; RFC 0021.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| recognizer | Find every `validate<R>(e)` over the unit; refuse one outside a verified body, in a loop clause or unsafe block, or naming anything but one refinement without indices; leave every one ordinary C++ where the unit uses `validate` otherwise. | `compiler/frontend/src/recognizer_settle.cpp`, `compiler/frontend/include/cppl/frontend/syntax.hpp` |
| projection | Give the analysis text the refinement's probe in the validation's place, and the runtime text a call of the validator the declaration lowers to beside its alias; refuse a validator for a formal predicate. | `compiler/frontend/src/projection_refinements.cpp`, `compiler/frontend/include/cppl/frontend/projection.hpp` |
| bridge, elaboration | Mark a call of a probe as a validation of that refinement; never a callee of the program. | `clang/src/expressions.cpp`, `compiler/elaboration/src/elaborate_statements.cpp` |
| obligations | Suppose `result ==> P(value)` of a validation's fresh result where the path makes it, and record the site; refuse a partially defined predicate; route a body with a validation, or a verified call in a condition, to the conditions walk. Every crossing owes its predicate under its whole path. | `compiler/obligations/src/contracts_conditions.cpp`, `compiler/obligations/src/contracts_evaluation.cpp`, `compiler/obligations/src/generate.cpp`, `compiler/obligations/include/cppl/obligations/contracts.hpp` |
| automation | Chain an available implication whose premise is available, so a validation's or a helper's fact reaches the crossing. | `compiler/obligations/src/status.cpp`, `compiler/automation/src/arithmetic.cpp` |
| erasure | Recompute the alias, the validator and each validation's lowering, and compare them with the text compiled. | `compiler/erasure/src/erase.cpp` |
| trust closure | Attribute sites to their contract, to every caller to a fixed point, and to path and case claims of those bodies. | `compiler/obligations/src/trust.cpp`, `compiler/obligations/include/cppl/obligations/trust.hpp` |
| interface | Record sites as their own category, in the result identity; carry imported sites on. | `compiler/artifact/src/interface.cpp`, `compiler/obligations/src/interface.cpp` |
| driver | List every site `RUNTIME-CHECKED` and every claim resting on one; never count a site as an assumption. | `compiler/driver/src/driver.cpp`, `compiler/driver/src/pipeline.cpp` |

### Required behavior

```text
a crossing a condition selects   owes its predicate under the whole path;
                                 kernel-accepted -> PROVEN, no site
a crossing not accepted          refused, never a site
validate<R>(e)                   the validator's call, kept by erasure; true
                                 supposes e's value satisfies R there
a site                           RUNTIME-CHECKED, never PROVEN, never an assumption
a claim resting on a site        PROVEN, and names every site it rests on,
                                 through calls and units
the check                        ordinary runtime code erasure keeps
```

### Interactions

```text
runtime validation x refinement types     INTERACT-022, REFINE-005
runtime validation x trusted              INTERACT-023
runtime validation x storage versions     RUNTIMECHECK-004, REFINE-010
runtime validation x unsafe               UNSAFE-003, RUNTIMECHECK-004
runtime validation x sequences            STDMODEL-020
runtime validation x cross-unit           TUBOUND-006, TUBOUND-009, RUNTIMECHECK-015
runtime validation x erasure              ERASE-012, RUNTIMECHECK-009
```

### Existing surface

```text
tests/fixtures/runtime_validation.cpp        every accepted crossing form
tests/e2e/runtime_validation.sh              sites, claims, runtime behavior, erasure, three units
tests/negative/runtime_validation.sh         every refused twin, in tests/fixtures/negative/runtime_check_*.cpp
                                             and tests/fixtures/negative/validation_*.cpp
```

Not built: a checked helper returning `bool` (RUNTIMECHECK-006) is refused,
because no strategy proves its contract; naming which condition a site rested
on; a machine-readable report.

---

## distinct-references

Manifest: `features/distinct-references.yaml`

Normative sources: `STORAGE-012`, `STORAGE-002`, `CONSTRUCT-022`,
`TUBOUND-004` (SPEC §12.10, Annex E.1, X.22); RFC 0073; `TRUST.md` §14.1.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| analysis | Tell the bridge which probes state a precondition and which restate only a prefix of the parameters. | `compiler/analysis/src/analyze.cpp`, `clang/include/cppl/clang/bridge.hpp` (`Selection::precondition_probes`, `prefix_probes`) |
| bridge | Read each conjunct `&a != &b` of a plain precondition of a function that is no member and no template (`DistinctObjects`); lower it as a truth value standing after the parameters (`stated`, `address_observation`); give the function and every probe restating its parameters those truth values, before whatever the probe names beyond them, and return them unchanged (`restate`); build each call with `true` for two arguments naming two different locals and `false` otherwise (`complete_arguments`), and hand `true` where the calling body's alias model keeps the two places apart (`BodyLowering::call_effects`); keep the two parameters apart in the body of the declaration that states them (`DistinctContract::apart` in `BodyLowering::may_alias`). | `clang/src/distinct_objects.cpp`, `clang/src/distinct_objects.hpp`, `clang/src/expressions.cpp`, `clang/src/calls.cpp`, `clang/src/aliasing.cpp`, `clang/src/signature.cpp`, `clang/src/bridge.cpp` |
| elaboration, obligations, kernel, erasure | Unchanged: the truth value is one more parameter of the contract, a call owes the precondition at the argument handed for it, and the clause is erased like any other. | — |

### Required behavior

```text
&a != &b, a conjunct of a   two lvalue reference parameters to one scalar
plain precondition          type are different objects
the body                    a write through one leaves the other as it was;
                            a pair not stated stays unknown
a call                      owes it: true for two different named locals, and
                            where the callee may write and the calling body
                            keeps the two places apart; false everywhere else
one object twice, a local   refused at the call
and its reference, two
unstated references
a temporary, a default      nothing is shown, so refused
argument, members handed
to a callee that writes
nothing
any other form or place     the address-of stays refused (CONSTRUCT-022)
redeclaration, other unit   the same pairs, or another contract
the program run             unchanged
```

## pointee-values

Manifest: `features/pointee-values.yaml`

Normative sources: `STORAGE-013`, `CONTRACT-024`, `VERIFIED-037`,
`VERIFIED-039`, `TUBOUND-004` (SPEC §11.4, §12.10, Annex E.1, F.4); RFC 0074;
`TRUST.md` §14.1.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| analysis | Tell the bridge which probes state a postcondition. | `compiler/analysis/src/analyze.cpp`, `clang/include/cppl/clang/bridge.hpp` (`Selection::postcondition_probes`) |
| bridge | Collect the capabilities each precondition clause states of one object without a condition (`PointeeValues::Grant`, `bridge.cpp`); read each `*p` of a clause of a function that is no member and no template under them (`PointeeValues::scan`); lower it as a value standing after the parameters and the truth values the contract states (`stated`, `address_observation`, `reads_pointee_value`), in `old(...)` too (`entry_values.cpp`); give the function and every probe restating its parameters those values, passed by reference (`restate`, `take_after`); hold each object as a place of the body from entry, bound to the value (`enter_pointees`, `entered_pointee`), and hand back what it holds at each return (`return_pointees`, `BodyLowering::completed`); form the calling body's place of each object a call hands (`hand_pointees`), hand its value (`pointee_arguments`) and give it the callee's post-state (`handed_pointees`, `BodyLowering::call_effects`). | `clang/src/pointee_values.{hpp,cpp}`, `clang/src/distinct_objects.{hpp,cpp}`, `clang/src/{bridge,body_entry,lowering,formed_places,entry_values,calls,signature}.cpp`, `clang/src/{signature,index_definitions}.hpp` |
| elaboration, obligations, kernel, erasure | Unchanged: the value is one more parameter passed by reference, with an entry value and a post-state, and the clause is erased like any other. | — |

### Required behavior

```text
*p in a clause              the value of the one integer or bool object pointer
                            parameter p designates, where an earlier
                            precondition clause states readable(p)
a precondition              the value the call finds
a postcondition             the value the function leaves, under writable(p)
                            too; old(*p) the value the call found
the body                    the object is a place from entry; a write through
                            another pointer, a call or an unsafe block that
                            may reach it leaves it unknown
a call                      hands the value its own place holds and takes the
                            callee's post-state; only a pointer parameter of
                            the calling function is handed
no capability, a nullable   the dereference stays refused
or sized one, the stating
clause itself, a member,
an element, a member
function, a template
redeclaration, other unit   the same objects, or another contract
the program run             unchanged
```

## entry-values

Manifest: `features/entry-values.yaml`

Normative sources: `CONTRACT-009`, `VERIFIED-031`, `JUDGMENT-006`, `WORD-001`,
`WORD-007` (SPEC §11.4, §12.9, Annex A.3, F.4), `CONTRACT-011`,
`CONTRACT-012` (SPEC §11.10); GRAMMAR §13; `TRUST.md` §13 ("Entry values, as
implemented"), §36.3.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| projection | Write each form a postcondition writes, `old` before `(` and not after `::` or `.`, as `$ol`, as many bytes; refuse a probe writing a different number of forms; declare `$ol` before the first token; refuse a program's `$ol`. | `compiler/frontend/src/entry_values.cpp`, `compiler/frontend/src/projection_declarations.cpp`, `compiler/frontend/src/projection.cpp`, `compiler/frontend/src/domains.cpp` |
| driver | Spell `$ol` as `old` in Clang's messages. | `compiler/driver/src/pipeline.cpp` |
| bridge | Read a call of the translation unit's `$ol` in a clause as `EntryValue`; refuse a nested one, a variable of static storage and a read through a pointer in its operand; admit `$ol`'s specializations in the instantiation walk, since it has no definition. | `clang/src/entry_values.cpp`, `clang/src/expressions.cpp`, `clang/src/proof_instantiation.cpp` |
| elaboration | Carry `EntryValue` into VIR; place a void postcondition's binders past `result`. | `compiler/elaboration/src/elaborate_expressions.cpp`, `compiler/elaboration/src/elaborate_contracts.cpp` |
| obligations | State a postcondition reading entry values over them, outermost, where the function may write a parameter, and as `e` where it may write none; refuse `result` and nested `old` inside the form; instantiate at the entered values on a return path, at the arguments before the call at a call, at both functions' entry values for an override; refuse the build route and the return without a post-state. | `compiler/obligations/src/entry_values.cpp`, `compiler/obligations/src/contracts_build.cpp` (`at_state`, `postcondition_at`, `owed_at_return`), `compiler/obligations/src/contracts_conditions.cpp`, `compiler/obligations/src/contracts_evaluation.cpp` (`suppose_call`), `compiler/obligations/src/contracts_overrides.cpp`, `compiler/obligations/src/interface.cpp` |
| automation | Refuse a contract stating entry values in composition, which states none. | `compiler/automation/src/composition.cpp` |
| kernel, erasure | Unchanged: an entry value is one more copy of the parameters, and the form is erased with its clause. | — |

### Required behavior

```text
old(e) in a postcondition   e in the entry state; its operations owe
                            definedness there
a reference parameter       its value, and its object's members, as the call
                            found them
the implicit object         its members as the call found them
a by-value parameter        the value passed, whatever the body does to it
a return path               the entry values are the values entered with
a call                      the entry values are the arguments before it
an override                 owes the base's postcondition at the same ones
result, nested old          refused inside the form
static storage, a pointee   refused
constructor, destructor     not verified functions
old elsewhere               an ordinary C++ name; ::old and x.old always are
```

### Existing surface

```text
tests/fixtures/entry_values.cpp              every modeled state, a quantifier, @Z, recursion, a loop, an override
tests/e2e/entry_values.sh                    counts, runtime output, erasure, a caller in another unit
tests/negative/entry_values.sh               every refusal, written out in tests/fixtures/negative/entry_*.cpp
tests/fixtures/negative/twins/entry_values.cpp  the refused twin
tests/fixtures/contextual_old.cpp            `old` as an ordinary name
```

Not built: entry values of storage a pointer designates, of a variable of
static storage, and in a constructor or destructor; each is refused.

---

## bit-fields

Manifest: `features/bit-fields.yaml`

Normative sources: `DECLCOVER-011` (SPEC Annex S.10), `CONSTRUCT-122` (Annex
X), `MEM-007` (§32), `ARITH-008`, `ARITH-013` (§29); `TRUST.md` TCB-AGGREGATE-005,
TCB-OBJ-006, TCB-OBJ-007, TCB-OBJ-010.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| bridge | Type a narrow bit-field's storage as its declared type with its width recorded (`Type::bit_width`) wherever the member is typed; keep the declared type for padding and retain refinements, refuse a field of a union and one of another type; widen a read to the declared type; convert every store into the storage at the one write; bind a `const` reference to a temporary; leave unnamed bit-fields out of the members; isolate a literal default from the width via Clang's initializer printing policy and check the stored range. A name a structured binding binds to a bit-field is an access of it (`accessed_bit_field`, `bound_member`), read, stored and referenced as the member is, and refused by the bit-field's reason where the model does not cover it. | `clang/src/bit_fields.cpp`, `clang/src/decompositions.cpp`, `clang/src/types.cpp`, `clang/src/signature.cpp`, `clang/src/formed_places.cpp`, `clang/src/expressions.cpp`, `clang/src/lowering.cpp` (`bind`), `clang/src/call_objects.cpp` (`is_prvalue`), `clang/src/cursors.cpp` (`record_fields`), `clang/src/access.cpp`, `clang/src/value_initialization.cpp` |
| elaboration | State marked storage as the integer of its width with its refinements. Refuse a binary operation stated at a bit-field's storage, which is an update in the promoted type. | `compiler/elaboration/src/elaborate_expressions.cpp` |
| VIR | Mark a conversion that stores into a bit-field. | `vir/include/cppl/vir/expr.hpp` (`Conversion::stored`) |
| obligations | Check both representability and membership, widening the value for the declared predicate. | `compiler/obligations/src/contracts_membership.cpp`,  `compiler/obligations/src/definedness.cpp` (`Definedness::BitField`, `store_needs_room`) |
| kernel, erasure | Unchanged: the integer types of each width carry the range, and the declarations erase as written. | — |

### Required behavior

```text
a read                      the storage widened to the declared type, then
                            promoted by the width as Clang records
a store                     owes that the bit-field holds the value, signed or
                            unsigned (implementation-defined otherwise)
a neighbour                 a place of its own, unchanged by the store
full width, bool : 1        the declared type
unnamed                     not a member; passed over
const reference             a temporary holding the value
structured binding's name   the bit-field itself, of the object or the copy:
                            read, stored and referenced as the member is
wider                       padding carries no values
refined                     check the predicate on the widened stored value
union, volatile             refused by name
default member initializer  exact literal within the storage range
++, --, op=                 promoted arithmetic and checked store (ARITH-013)
address-of, T& binding      ill-formed; Clang refuses
```

### Existing surface

```text
tests/fixtures/bit_fields.cpp                every modeled route, printed beside ordinary wraparound
tests/e2e/bit_fields.sh                      counts, runtime output and erasure in three modes
tests/negative/bit_fields.sh                 every refusal, written out in tests/fixtures/negative/bit_field_*.cpp
tests/fixtures/negative/twins/bit_fields.cpp the refused twin
tests/fixtures/subset/x122_bit_field_declaration.cpp  the subset row and its twin
tests/fixtures/bit_field_bindings.cpp        names a structured binding binds to bit-fields
tests/e2e/bit_field_bindings.sh              counts, runtime output and erasure in three modes
tests/negative/bit_field_bindings.sh         stores past the width, wrong claims, refusals by name
```

Updates use the promoted type and check the stored result. Volatile fields,
union fields and nonliteral default member initializers of bit-fields are refused.

---

## verified-pure

Manifest: `features/verified-pure.yaml`

For standalone pure helpers, `local_definition` in
`compiler/elaboration/src/body_walks.cpp` checks scalar local versions,
branches and calls. Definition admission checks all operations, including
unused initializers. `compiler/automation/src/arithmetic_premises.cpp` can
split the normalized selection and `convert_equality` in
`compiler/obligations/src/generate_evidence.cpp` supplies evidence at the
original endpoints (PURE-005, PURE-007, ARITH-011, EQ-005, EQ-007).

Normative sources: `PURE-005`, `PURE-007`, `PURE-008` (SPEC §13),
`SPECEXPR-003` (§14.3), `ARITH-010`, `ARITH-011` (§29.6), `TERMINATION-002`,
`TERMINATION-005` (§22), `RUNTIMECHECK-020` (§28), `TUBOUND-004`; `TRUST.md` §13
(TCB-CALL-008, "Guarded definitions, as implemented").

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| bridge | In a clause, hand a member call made on a parameter passed by value that parameter's value projected along each leaf's path; refuse one on any other object but the implicit one by name. | `clang/src/call_objects.cpp` (`receiver_argument`) |
| elaboration | Mark a pure member that hands every leaf of its implicit object back at its entry version pure, recording its value over the leaf parameters as its definition. | `compiler/elaboration/src/elaborate.cpp`, `compiler/elaboration/src/body_walks.cpp` (`unchanged_object_value`) |
| VIR | Carry that definition apart from the returned state. | `vir/include/cppl/vir/module.hpp` (`Function::definition`) |
| obligations | Admit definitions in dependency order; keep one whose contract states preconditions out of the total map, recorded with them (`Program::guarded`); defer a pure function that is not verified applying one; apply one only in a lowering that owes its preconditions, and owe them at each application under the `?:` outcomes that select it; refuse validating a refinement whose predicate applies one; identify a contract by each guard it reaches. | `compiler/obligations/src/generate.cpp`, `compiler/obligations/src/generate_terms.cpp` (`TermLowering::applying`), `compiler/obligations/src/generate_propositions.cpp` (`specification_terms`), `compiler/obligations/src/definedness.cpp` (`Definedness::Precondition`, `applied`), `compiler/obligations/src/contracts.cpp`, `compiler/obligations/src/contracts_conditions.cpp` (`specification_term`), `compiler/obligations/src/interface.cpp` (`CanonicalEncoder::definitions`) |
| kernel, erasure | Unchanged: a guarded definition is an ordinary definition, and the declarations erase as written. | — |

### Required behavior

```text
a guarded definition        unfolded only where its preconditions are owed
an application in a         owes the preconditions at its arguments, under
specification               the outcomes that select it; nothing supposes them
a verified body's call      owes them as any call's precondition, a ghost's
                            initializer included
a pure function that is     applying one: refused by name
not verified
a measure, a proof's        applying one: refused by name
argument
a validation                of a refinement whose predicate applies one:
                            refused by name
a recursive C++ function    never admitted as an unfolding definition
a member                    static, reading its implicit object, or taking an
                            explicit object: a definition alike
a clause's member call      on the implicit object or a by-value parameter;
                            on a reference parameter refused by name
an interface identity       follows each guard a contract reaches, at any depth
```

### Existing surface

```text
tests/fixtures/verified_pure_applications.cpp     every accepted place, C++17/20/23/26
tests/fixtures/verified_pure_explicit_object.cpp  explicit object members, C++23
tests/e2e/verified_pure_applications.sh           counts, runtime output and erasure
tests/negative/verified_pure_applications.sh      every refusal, pinned by diagnostic and position
tests/fixtures/negative/twins/verified_pure_*.cpp the refused twins
tests/fixtures/cross_tu/guarded*.cpp              a guarded contract across units
tests/negative/cross_tu.sh                        another guard refused, directly and at depth
```

Not built: a guarded application in a measure or a proof's argument, a pure
function that is not verified applying one, and a verified pure body that
evaluates an operation C++ defines only under a condition; each is refused.

---

## resource-calculus

Manifest: `features/resource-calculus.yaml`

Normative sources: `MEM-008`–`MEM-023` (SPEC §32.7); RFC 0031 §§4.2–4.5, 5,
MSP-035, MSP-036, MSP-048, MSP-049, MSP-056; `TRUST.md` §15.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| resource state | Regions, generations, leaf-interval places, chunks with dyadic permissions, object states and versions, release authority, provenance, extents, guarded resources; permission arithmetic that refuses what it cannot represent. | `resource/include/cppl/resource/state.hpp`, `resource/src/state.cpp` |
| modeled program | The canonical control-flow graph a certificate is checked against: one operation per node, every way control leaves a node an edge, exceptional exits included; summaries with their origin. | `resource/include/cppl/resource/program.hpp` |
| certificate | Node and edge proofs, ghost steps, discharges by context or by evidence obligation, call instantiations, the binding to versions, configuration and evidence, verdicts. | `resource/include/cppl/resource/certificate.hpp`, `resource/include/cppl/resource/version.hpp` |
| rule terms and checker interface | The `@Z` terms and owed comparisons rules build, folded the same way by producer and checker; the closure an evidence obligation must state; `check`, `derive_node`, `derive_edge` and `arrive`. | `resource/include/cppl/resource/terms.hpp`, `resource/src/terms.cpp`, `resource/include/cppl/resource/check.hpp`, `resource/src/check.cpp` |
| independent checker | Each operation's rule (owed propositions, outcome per edge), calls against summaries and the reviewed catalog, returns and unwinds against the contract, ghost steps and arrival, binding, coverage, discharges, bounds and verdicts. | `resource/src/check_rules.cpp`, `resource/src/check_call.cpp`, `resource/src/check_summary.cpp`, `resource/src/check_steps.cpp`, `resource/src/check_state.cpp`, `resource/src/check_terms.cpp`, `resource/src/check.cpp` |
| stored leaves and ownership | A pointer stored in a leaf and what the leaf owns (MEM-070, MEM-071): the rules of `store` and `read-stored`, the close, weaken and unhold steps, the one shape of ownership a closed leaf and a close are both held to, the owned authority no step drops, and stored leaves wherever a state is read: in scope, in the versions and regions it holds, in hand-over to a callee and in arrival. | `resource/src/check_stored.cpp`, `resource/src/check_steps.cpp`, `resource/src/check_state.cpp`, `resource/src/check_call.cpp`, `resource/src/check_summary.cpp`, `resource/src/check_support.hpp` |
| certificate text and recheck | The canonical text of a certificate, spelled with the evidence format's writer and reader; the evidence the checker is told of, as the kernel rechecked it; the reviewed library models of the binding's configuration; `cppl-recheck --resource`. | `compiler/artifact/include/cppl/artifact/certificate.hpp`, `compiler/artifact/src/certificate_*.cpp`, `compiler/artifact/src/certificate_*.hpp`, `tools/cppl-recheck/main.cpp` |
| formal model | The plain Coq statement of the same shapes; the rules and ghost steps, stored leaves included, with their soundness over every finite execution prefix; the transcription of the checker (`check_program`), the tests of scopes, types and freshness it asks besides what soundness needs, and the theorem that what it accepts is derived by the rules; the same conclusions from what the kernel's evidence gives, over the executions whose variables have values of their types, with the proof that a step keeps the types (`TRUST.md` TCB-RES-005, TCB-RES-010); certificates accepted and refused by computation. | `formal/rocq/Resource.v`, `formal/rocq/ResourceProgram.v`, `formal/rocq/ResourceStored.v`, `formal/rocq/ResourceStoredProgram.v`, `formal/rocq/ResourceCheck*.v`, `formal/rocq/ResourceTyped.v`, `formal/rocq/ResourceTypedProgram.v`, `formal/rocq/ResourceTypedTest.v`, `formal/rocq/ResourceTestCertificate.v` |
| reference checker | The record of each resource check that a profile compile appends where `CPPL_CAPTURE_RESOURCE` names a file; the reader of a record into the model's types; the oracle that takes a discharge by evidence only where the model's kernel procedure accepts the proof of the stated closure; the procedure that decides a record by `check_program`, extracted and given the records of the memory-safety fixtures (`TRUST.md` TCB-RES-005); what the acceptance of a record proves of the executions of the program it states. A check of each recorded certificate, run by no ordinary compile. | `compiler/driver/src/resource_capture.hpp`, `compiler/driver/src/resource_capture.cpp`, `formal/rocq/ResourceEvidenceOracle.v`, `formal/rocq/ResourceReference.v`, `formal/rocq/ResourceReferenceSound.v`, `formal/rocq/AuditResourceReference.v`, `resource/reference/ExtractResourceReference.v`, `resource/reference/reference_driver.ml`, `resource/reference/build.sh`, `resource/reference/reference.cmake`, `tests/formal/resource-reference.sh` |

### Required behavior

```text
no second storage model       regions and places are those of SPEC.md 12.10;
                              a reused address is another region
no authority by need          a rule consumes what it requires; nothing
                              requires a capability into existence
rule by operation             the checker picks each node's rule from its
                              operation, never from the certificate
whole coverage                every node and edge, exceptional ones included
kernel decides logic          a side condition is in the context or proven by
                              the kernel from evidence of the same compile
fail closed                   missing, malformed, stale, contradictory,
                              unsupported or exhausting: rejected
```

## library-models

Manifest: `features/library-models.yaml`

Normative sources: `STDOBL-044`–`STDOBL-063` (SPEC Annex Y.44), `MEM-014`, `MEM-019`;
RFC 0031 §4.6, MSP-028, MSP-053; RFC 0044 (Clang 22 C++26 configuration), `TRUST.md` §28.4.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| configuration | The standard and the standard-library release a model is bound to, read from the compile's macros; every other standard, library, release, debug mode or ABI refused by name. | `resource/models/include/cppl/resource/models/configuration.hpp`, `resource/models/src/configuration.cpp` |
| statement table | One row per modeled operation: the standards it holds in, its effect on the storage its object owns or views and on its operand's, its precondition, its exceptional outcome, the standard's wording it restates; lookup refusing every specialization outside the domain and every operation without a row. | `resource/models/include/cppl/resource/models/catalog.hpp`, `resource/models/src/catalog.cpp` |
| summaries | Each row made an asserted resource summary for one call from the producer's key: object storage, a container's elements under a pin, a unique_ptr's owned object, a span's view, an iterator's live range; exceptional exits by the declaration. | `resource/models/include/cppl/resource/models/summaries.hpp`, `resource/models/src/build.hpp`, `resource/models/src/build.cpp`, `resource/models/src/owning.cpp`, `resource/models/src/container.cpp`, `resource/models/src/view.cpp` |
| identity and catalog | The implementation identity of a summary (statement, configuration, every key field, the symbol last), its exact parse, the binding's `library-models` component, and the catalog `cppl-recheck` gives the checker, failing closed. | `resource/models/src/summaries.cpp` |
| unit configuration | Under a profile, each unit's configuration read from the unit's own `-E -dM` dump with its compile arguments, recorded in the domain and stated in the trust report with its binding component or the refusal. | `compiler/driver/src/profile_domain.cpp`, `compiler/driver/src/target.cpp`, `compiler/driver/src/trust_report.cpp`, `compiler/driver/src/memory_safety_report.cpp` |

### Required behavior

```text
read, not assumed             the configuration comes from the compile's own
                              macros; nothing is defaulted
per unit, reported            each unit's configuration is read from that unit
                              and stated in the trust report, or refused by name
asserted, never checked       every summary built from a row is an asserted
                              one, named by the verdict that rests on it
no nearest model              an operation, specialization, standard or
                              release without a row is refused by name
conservative, never laxer     a row may invalidate more than the standard
                              does, never less
exceptions by declaration     whether an operation may throw is its
                              declaration's to say; the row says what holds
replaced means unreachable    storage an operation may replace is taken whole,
                              pin included, and given back in a fresh region
iterators need a live range   every iterator operation requires its range held
                              alive as one chunk
fail closed                   an identity not exactly the catalog's, or of
                              another configuration, has no catalog entry
```

## memory-safety-profile

Manifest: `features/memory-safety-profile.yaml`

Normative sources: `MEM-034`–`MEM-046` (SPEC §32.9), `MEM-053`, `MEM-054`
(SPEC §32.11); RFC 0031 MSP-001 to MSP-005, MSP-025 to MSP-027, MSP-038 to
MSP-044, MSP-052 to MSP-054; `TRUST.md` §37.1.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| policy setting | `--cppl-profile=`, the strongest named; `source::MemoryProfile` handed to the bridge and the projection. | `compiler/driver/src/options.cpp`, `compiler/source/include/cppl/source/profile.hpp` |
| policy and claim | Outcomes, verdicts per definition and dependency, aggregation, open entry points, the baseline. | `compiler/driver/include/cppl/driver/memory_safety.hpp`, `compiler/driver/src/memory_safety.cpp` |
| runtime-domain scan | Each unit's runtime-bearing definitions, from the program Clang compiles, under the driver's target, mode and configuration. | `clang/src/runtime_domain.cpp`, `compiler/driver/src/profile_domain.cpp` |
| closure | Declared dependencies, scope, and refusal of what is linked, read or emitted outside the domain. | `compiler/driver/src/profile_domain.cpp`, `compiler/driver/src/driver.cpp` |
| report | The text section, the JSON member, the `cppl prove` status line. | `compiler/driver/src/memory_safety_report.cpp`, `compiler/driver/src/trust_report.cpp` |
| interface record | The record an emitted verification interface carries and its strict reader; each imported interface judged by the policy it records. | `compiler/artifact/src/interface_profile.cpp`, `compiler/driver/src/profile_artifacts.cpp` |

### Required behavior

```text
strongest governs             order and later options never weaken a policy
nothing outside               no profile named: output unchanged, report v1
listed, never passed over     a declaration the scan cannot classify is listed
refused by name               not modeled is not "unsafe"; no Checked without
                              a checker's acceptance
never promoted                a claim is the weakest of its parts
closed only when linked       modular and shared-library claims stay open
strict admits nothing         unchecked code, trusted laws, asserted models and
unresolved                    unbound imports are refused
fail closed                   what the closure cannot account for: Rejected
no artifact weakens           an interface written under a weaker policy is
                              refused; a record stronger than its parts is
                              neither written nor read
```

## resource-intrinsics

Manifest: `features/resource-intrinsics.yaml`

Normative sources: `MEM-024`–`MEM-033`, `MEM-019` (SPEC §32.7, §32.8); GRAMMAR
§1, §32; RFC 0031 §§4.2, 5, MSP-009, MSP-045–MSP-047, MSP-055, MSP-056.

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| recognition | In the profile and in `expects` and `ensures` only, each unqualified call of an intrinsic's name and arity projected as its probe, beside a never-called lambda through which Clang looks the name up as ordinary C++; refusal by rule of one under another connective, a quantifier, `old`, an operator, and of every guarded form but one object's capability of the tested pointer. | `compiler/frontend/src/formal_projection.cpp`, `compiler/frontend/src/projection.cpp`, `compiler/source/include/cppl/source/projection.hpp` |
| bridge refusal | Ordinary lookup of each intrinsic's name read from the probe's never-called lambda and argument-dependent lookup assumed to find any function of that name the unit declares (MEM-026); operands resolved (MEM-027); every contract stating an intrinsic refused by name, by the rule it breaks or because no certificate for it is produced and checked yet, never read as a capability or a proposition. | `clang/src/intrinsics.cpp`, `clang/src/formal.cpp` |
| contract lowering | A contract's resource clauses and observations to the summary the calculus checks calls against: provenance of each pointer named, ghost offsets and bounds, shares and wholes, release authority, live places, the regions `aliases`, `disjoint` and `borrows` share, fresh regions, versions numbered in one canonical order; refusal by name of duplicate authority and of every clause the calculus has no form for. | `compiler/obligations/include/cppl/obligations/resource_contract.hpp`, `compiler/obligations/src/resource_contract.cpp` |
| call instantiation | A call's instantiation of its callee's summary from what the caller holds: regions, generations and ghosts from the caller's provenance, versions from chunks of exactly the footprint required, a guarded requirement met by a null argument or by a capability; refusal by name where the caller does not hold what is required. | `compiler/obligations/src/resource_call.cpp` |

### Required behavior

```text
no authority by annotation    a clause states a requirement or a guarantee;
                              lowering adds no resource no clause states, and a
                              call is met only by what the caller holds
transfer is exact             stated before and not after: consumed; stated in
                              both: retained; unmentioned: the caller's frame
no minted authority           a postcondition's owns only hands back authority
                              the precondition took
one object, one whole         two clauses over one object never state more
                              than the whole of it, or authority twice
observations grant nothing    alive, aliases and disjoint transfer nothing
order is not meaning          the same clauses in another order lower to the
                              same summary
nothing outside the profile   the five names are ordinary C++ wherever no
                              profile is named, and in laws, refinements and
                              code everywhere
fail closed                   whatever the calculus has no form for is refused
                              by name, never approximated
```

---

## resource-lowering

Manifest: `features/resource-lowering.yaml`

Normative sources: `MEM-047`–`MEM-052` (SPEC §32.10), `MEM-016`–`MEM-018`
(SPEC §32.7); RFC 0031 MSP-007, MSP-011–MSP-021, MSP-052; `TRUST.md` §14
(`TCB-MEM-006`).

### Components

| Component | Responsibility | Paths |
| --- | --- | --- |
| program | The modeled program of one body, the source location of each node, the live objects at each node's entry, or the refusal that stopped the lowering. | `clang/include/cppl/clang/resource_program.hpp` |
| statements | Parameters and automatic locals acquired and begun; scopes ended and released on every exit, the last declared first; `if`, `while`, `do`, `for`, `break`, `continue`, `return`; join versions where routes meet and at loop heads; every other statement refused by kind. | `clang/src/resource_lowering.hpp`, `clang/src/resource_lowering.cpp` |
| expressions | Reads at their contents' version, one write at the top of a full-expression, values as core terms, `T()` of a scalar type as its zero, `&&`, `||` and `!` as routes; an expression a type or a template argument list holds is no operand and no initializer (EXPR-031); every other expression refused by kind, or as written where libclang exposes none. | `clang/src/resource_values.cpp` (`unexposed_value`), `clang/src/cursors.cpp` (`children_of`) |
| request | Lowered only for a definition the bridge verifies, under a memory safety profile; a member function the bridge does not verify carries a refusal. | `clang/src/bridge.cpp` |
| reserved and noreturn functions | A function reserved to the implementation by its linkage, namespace or name, and one declared `noreturn` or bearing an attribute the lowering cannot read, refused as a definition before the runtime admission refuses its attribute, and as a callee by its definition, its first declaration and the declaration the call names; member functions, constructors and destructors alike (MEM-052, MEM-058). | `clang/src/resource_reserved_names.cpp`, `clang/src/resource_admission.cpp`, `clang/src/resource_calls.cpp`, `clang/src/resource_member_functions.cpp`, `clang/src/resource_special_members.cpp` |
| stated contracts | A record for each verified declaration: the place of the definition its body is and, of a free function, its parameters, result and resource clauses. From the records of one identity, the one summary its contract states and the loops its verification proved to end, both tied to that place; declarations that disagree and two definitions of one identity establish neither (MEM-059, MEM-060, TU-003). | `clang/src/resource_statement.cpp`, `compiler/driver/src/resource_contracts.cpp`, `compiler/driver/src/termination_evidence.cpp` |
| certificate producer | Each node's input, the chunk its rule takes, its discharges and each edge's ghost steps, through the checker's own rules; where routes meet, chunks revised to the planned join versions and an initialization made on some routes only forgotten; what it cannot follow refused. Untrusted: the checker decides. | `compiler/obligations/include/cppl/obligations/resource_certificate.hpp`, `compiler/obligations/src/resource_certificate.cpp` |

### Required behavior

```text
allow-list                    a form not admitted is refused by name, never
                              stepped over (TCB-MEM-006)
scope exits                   every path leaving a scope ends and releases its
                              objects
join versions                 differing contents meet at a fresh version
routes                        an operand C++ does not evaluate is not read
one modification              a full-expression modifies one object, at its top
outside the profile           nothing is lowered
not evidence                  no verdict rests on a program until a checked
                              certificate does (MSP-055)
```

## exceptions

Manifest: `features/exceptions.yaml`

| Component | Responsibility | Paths |
| --- | --- | --- |
| Expression lowering | Select the evaluated operand, preserve sequencing and transfer to the statement's continuation (EXCEPT-001, EXCEPTCONCUR-001, CONSTRUCT-103). | `clang/src/throw_expressions.cpp`, `clang/src/exceptions.cpp` |
| Unwinding | Invalidate possible writes on a failing call, run cleanup, dispatch and rethrow (EXCEPTCONCUR-003, EXCEPTCONCUR-004, EXCEPTCONCUR-007 to EXCEPTCONCUR-009). | `clang/src/unwinding.cpp`, `clang/src/handlers.cpp` |
| Exception freedom | Check declarations, protected sites and the fixed point over verified bodies independently of postconditions (EXCEPT-002, EXCEPTCONCUR-002, EXCEPTCONCUR-005, EXCEPTCONCUR-006). | `clang/src/noexcept_bodies.cpp`, `clang/src/throwing_sites.cpp`, `compiler/elaboration/src/throwing.cpp` |

## erasure

For `ERASE-*`, `ERASEMATRIX-*` and `IRRELEVANCE-*`, use the contextual
syntax and the ordinary C++ semantics fixed by the frontend and Clang.

| Component | Responsibility |
| --- | --- |
| `compiler/frontend/src/projection.cpp` | Select proof spans and lower runtime declarations while retaining layout and directives. |
| `compiler/erasure/src/erase.cpp` | Check the selected text and the canonical replacements before emission. |
| `compiler/driver/src/erasure_source.cpp` and `erasure_record.cpp` | Record source syntax before projection and the selected runtime text after checking. |
| `formal/rocq/ErasureGrammar.v` and `CompilationErasure.v` | Read the spelling of each proposed proof span in C++ tokens and judge its boundary with the text beside it (ERASE-016, WORD-014). |
| `formal/rocq/ErasureSpellings.v` | Compute accepted and refused spellings: literals, qualified evidence and words before `::`. |
| `formal/rocq/ErasureSource.v` | Check coverage of annotations, declaration recipes and validator ownership against that syntax. |
| `formal/rocq/ErasureLayout.v` and `ErasureSemantics.v` | Prove equality of the source reading and erasure for an ordered program and connect it to accepted replay records. |
| `tools/formal/replay-build.sh` | Require both records and the exact checker result for every planned unit. |

## kernel-mechanization

The mechanized model of the kernel, its reference checker and the native
refinement checkpoint (`KERNEL.md` 17 and 17.1; `STATUS.md`, mechanized
soundness model and native kernel refinement; `TRUST.md` TCB-META-001 to
TCB-META-003, TCB-RECHECK-004 and 5.5). It adds no SPEC rule and no proof
former: the native kernel stays the proof authority of a compile.

### Components

```text
formal model            formal/rocq/                      Rocq model of the core, checker,
                                                          derived rules, floats and resources
model audit             formal/rocq/Audit.v,              every listed theorem closed under
                        tools/formal/check.sh             the global context
reference checker (M5)  formal/rocq/EvidenceReplay.v,     extracted to OCaml; never feeds the
                        ReplayExecution.v,                compiler or its proof cache
                        tools/formal/ReplayAudit.v,
                        tools/formal/replay_driver.ml
replay adapter          tools/cppl-coq-replay/            canonical evidence to the checker's
                                                          bounded constructor stream
observation             compiler/obligations/src/         direct checks and final candidate
                        replay_capture.cpp                judgments (CPPL_BUILD_COQ_REPLAY)
evidence inventory      compiler/driver/src/evidence_io.cpp,  claim inventory against the
(M6)                    compiler/artifact/include/cppl/   canonical document; manifest v5
                        artifact/replay_inventory.hpp
erasure replay (M6)     compiler/driver/src/erasure_source.cpp,  freeze contextual syntax before projection
                        compiler/driver/src/erasure_record.cpp,  read back the selected file
                        formal/rocq/ErasureSource.v,      match syntax and reconstructed replacements
                        formal/rocq/ErasureSemantics.v    prove whole-program observational equivalence
build-plan replay       tools/formal/replay-build.sh      capture and verify of a trusted plan
coverage accounting     compiler/obligations/src/         structural accounting over VIR and
                        coverage*.hpp                     the contract graph; checks no proof
native refinement (M7)  kernel/include/cppl/kernel/       Builder tables, checker frames, the
                        ordered_table.hpp,                recursive-call budget and term
                        frame_buffer.hpp,                 reconstruction the model refines
                        builder_fuel.hpp,
                        term_rebuild.hpp
source capture          tools/formal/capture_*,           pins the native sources the model
                        tools/formal/Native*Input.v.in,   is stated of
                        tools/formal/native-source.blobs
source-level host       formal/rocq/NativeUnr*.v          runs the captured text one operation
                                                          at a time and refines the model
                                                          (tools/formal/UNR.md)
Rocq build              tools/formal/rocq-*.sh, Makefile  incremental build from the
                        (`make rocq`)                     dependency graph
```

### Required behavior

```text
one authority           a replay verdict is reported beside the native one,
                        never substituted for it
disagreement fails      a native/reference difference fails the comparison;
                        it is never counted as a pass
inventory complete      a published document holds every generated claim, and
                        a missing or substituted artifact fails verification
audited closed          no model theorem rests on an axiom or admitted proof
model tracks kernel     a core change moves the model's version and former
                        counts with it (architecture_formal_model)
refinement is partial   no passing finite suite or Audit.v entry is a
                        completion certificate for M7
```

## function-invariants

CONTRACT-003, CONTRACT-005, CONTRACT-016 through CONTRACT-024,
VERIFIED-001, VERIFIED-007 through VERIFIED-010, CLASS-043 and CONTRACTCOMP-002.

### Components

The frontend orders the contextual clause and projects its predicate with
the entry parameters. Elaboration produces fresh expressions for the two
occurrences and reserves the result slot in the exit occurrence. The
obligation builder, override checks and interface encoder consume the
ordinary normalized contract. Erasure removes the clause.

### Required behavior

Append each predicate after the corresponding explicit clause, preserving
definedness and versions. Refuse missing evidence on either boundary,
unavailable members and capability grants. Match an explicit expansion
under parameter renaming and refuse a different expansion across units.

Repeated `expects` and `ensures` clauses (CONTRACT-024): the recognizer
(`out_of_sequence` in `recognizer.cpp`) admits them in the order every
`expects`, `invariant`, every `ensures`, `decreases`; the projection emits one
probe per clause (`further_postcondition_names`, `further_premise_names`);
elaboration reads and checks each at its own location and conjoins them in
source order (`elaborate_contract`, `convert_premises`); each precondition is
its own call obligation whose explanation names its clause
(`precondition_written`). A Law's clauses are one premise to a proof that uses
it: `premises_at` in `law_evidence.cpp` states each clause of the statement's
arguments again, and a refusal names those not established there, only where
together they are the premise at issue.

## Adding a feature to this map

1. Add the feature to `FEATURE_INDEX.md`.
2. Write `features/<name>.yaml` with rules, dependencies, components and tests.
3. Add a section here: components, required behavior, interactions.
4. Add the feature's required test categories to `TEST_MATRIX.md`.
5. If the feature adds C++L syntax, editors reach it only through the
   recognizer (`ARCH-LSP-006`): record its name and extent as spans in
   `Syntax`, keep `RecognitionMode::Draft` reading it while it is half
   written, and answer where it may be written from
   `compiler/frontend/src/admissible.cpp`. Report its bodies and spans from
   `compiler/frontend/src/structure.cpp` (`blocks`, `enclosing`), so that
   editors fold and select it (`tests/unit/lsp_structure_test.cpp`). Record
   each of its words as a span too, and report it from `cppl_tokens` in
   `src/lsp/src/semantic_tokens.cpp`, so editors color it where the recognizer
   read it (`tests/unit/lsp_semantic_tokens_test.cpp`). A new proof statement's word belongs
   in `describe(ProofStatementKind)` and `statement_keyword`. Completion's
   snippet for it in `src/lsp/src/completion.cpp` uses the recognizer's word,
   and `tests/unit/lsp_completion_test.cpp` checks the recognizer reads every
   snippet as what it names. A new kind of draft-only node, such as a new
   `Completeness` state or a new place `Unread` can occur, must also be
   reported by `frontend::draft_only`, so that elaboration refuses it
   (`ARCH-LSP-007`, `tests/unit/draft_authority_test.cpp`). A new place where
   C++L names a declaration is recorded by elaboration as an
   `elaboration::ResolvedName`. References find it from that record, in open
   documents and, through the workspace index, in files on disk
   (`ARCH-LSP-009`, `tests/unit/lsp_workspace_index_test.cpp`). A new thread
   of the server that compiles is an `lsp::CompileThread`
   (`src/lsp/src/compile_thread.cpp`), never a `std::thread`, so that it has
   the compiler's stack (`ARCH-LSP-011`, the same test). A new C++L
   word is added to SPEC.md and to `frontend::cppl_words`
   (`compiler/frontend/src/words.cpp`) alike, which
   `tests/unit/words_test.cpp` checks, so that a rename never writes it inside
   C++L (`ARCH-LSP-010`, `tests/unit/lsp_rename_test.cpp`). A statement that
   names or binds evidence records the span of that name, so that
   `src/lsp/src/rename_check.cpp` refuses a rename to a name the proof uses.

Keep required behavior as a statement of *what must hold*, not a description of
current code. This file maps rules to where they are realized; it does not
restate the rules, which live in `docs/SPEC.md`.
