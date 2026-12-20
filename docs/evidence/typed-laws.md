# Typed Law acceptance for 1.2.0

This register supplements [RFC 0050](../rfcs/0050-typed-law-replay.md).
Open entries describe required checks. A successful specialization does
not close a row. A dash means no independently verified result recorded.

| Requirement and SPEC | Example and baseline gap | Required path | Judgment or Rocq | Positive | Negative | Mutation | Replay | State |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A1 SCHEMA-001,066 | Nominal slots with distinct codomains | math_typed.cpp, evidence_schema.cpp | scope and signature check | other, renamed | different | typed-law-identity | more.ev | Structural fragment |
| A2 SCHEMA-003,021 | Scoped natural offset and exact successor | Encode::type, Substitution::universe, bind_sort | level_substitution, universe_successor | forward, numeral, successor | swapped base, self type, overflow | typed-law-base, typed-law-successor, typed-law-offset | levels.ev | Checked offsets 0–255 |
| A3 SCHEMA-004,066 | Opaque proposition tokens | evidence_schema.cpp | structural_substitution | prop_compose | undecided | typed-law-structural | one.ev | Structural fragment |
| A4 SCHEMA-002 | Substitution through a binder | Substitution::apply | instantiate_checked | typed_application_reconstructs_a_simultaneous_substitution_without_capture | escaped slot | typed-law-depth | one.ev | Partial |
| B1 SCHEMA-004,066 | All coordinates required | Reduction::equality | binary_congruence | binary_congruence | invalid_identity, wrong_tail | typed-law-argument | one.ev | Structural fragment |
| B2 SCHEMA-004,022 | Typed lexical lambdas, predicate and function arguments | infer, Substitution::rewrite | weaken_lookup, beta_actual, beta_captured | composed, capture, higher, curry | changed captured variable, wrong arity, eta | typed-law-beta, typed-law-capture | closures.ev | Structural fragment |
| B3 SCHEMA-004,023,024 | Explicit dictionaries and operations | Encode::bind, field_type, infer, instantiate | projection_typed, projected_congruence | forward, projected, supplied | wrong instance, wrong carrier, missing field | typed-law-dictionary, typed-law-field, typed-law-field-type | fields.ev | Structural fragment |
| B4 SCHEMA-003,009 | family, Pi and Sigma specialized | dependent telescope | instantiation | dependent pair | stale index | omit index | — | Open |
| B5 SCHEMA-010,011 | subtype and Fin guards projected | dependent domains | transport | sized cast | reverse proof | drop guard | — | Open |
| B6 FORALL-001, EXISTS-001 | Fresh leading universally bound values | reduce_schema | open_tokens | binding | hidden | typed-law-scope | more.ev | Partial |
| C1 SCHEMA-006 | helper source absent | check definition telescope | typed reduction | total helper | dead arm | erase arm | — | Open |
| C2 SCHEMA-007, INDUCT-001 | constructors projected to tags | match and induction | elimination | chain | missing base | exchange branches | — | Open |
| C3 SCHEMA-012 | quotient proofs siblings | bind auxiliary obligations | equivalence and respect | congruent lift | missing proof | cycle | — | Open |
| C4 SCHEMA-013,014, CXXTYPE-016 | projected domain witnesses | checked arithmetic and observations | definedness | present key | wrong key | drop witness | — | Open |
| D1 SCHEMA-001,067 | One earlier proof and a typed substitution | instantiate | instantiate_checked | binary_reordered | missing, swapped | typed-law-result, typed-law-guard | one.ev | Structural fragment |
| D2 SCHEMA-067, TU-004, LAW-007 | Recheck a matching record against the consumer's declaration and prefix | law_exchange.cpp, math_typed.cpp, portable.cpp | instantiate_checked | provider.cpp and consumer.cpp | resealed dependency, wrong proof, local namespace | typed-law-interface, typed-law-local, typed-law-portable | consumer.ev | Structural fragment |
| D3 SCHEMA-068,069 | Structural reduction for pure congruence | Reduction::formula | typed_replay_sound | nested | injective | typed-law-polarity | more.ev | Legacy graphs open |
| E1 SCHEMA-067 | Typed S-expression version 2 | evidence_read.cpp, evidence_write.cpp | canonical decoding | typed_replay_checks_the_telescope_and_the_actual_structural_proof | length and version | typed-law-missing | one.ev | Structural fragment |
| E2 SCHEMA-067 | Rebuild the instantiated goal | validate_reductions | typed_replay_sound | binary_reordered | removed entry | typed-law-dependency | one.ev | Structural fragment |
| E3 SCHEMA-068 | Uniform interpretation of the checked structural proof | TypedLawReplay.v, replay_driver.ml | typed_checked, typed_execution_sound | formal_coq_typed_laws | invalid hypothesis in a prerequisite | typed-law-structural, replay-typed-dependency | AuditTypedLawReplay, ReplayAudit | Structural fragment, native correspondence open |
| E4 SCHEMA-008 | Erased proof-only declarations | pipeline.cpp | native execution | claims.cpp | stale.ev after refusal | typed-law-head | one.ev | Structural fragment |
| D4 SCHEMA-067 | Reuse, including a changed dependency | tools/cppl-bench/typed-laws.sh | edge count | 1/100/1000 | stale identity | typed-law-identity | claims.ev | Measured |

## Importer obligations

SCHEMA-041–048 concern correspondence and accounting. SCHEMA-049–062
concern model obligations. SCHEMA-063–065 require proof reconstruction
and binding to the original input. The importing tools own those checks.
No kernel replay here counts an upstream declaration or modifies intake.

## Measurements

Run `bash tests/support/bounded.sh bash tools/cppl-bench/typed-laws.sh`
with absolute compiler, rechecker, scratch directory and GNU time paths.
The fixture has one unary congruence theorem and N explicit applications.
The second run reverses the equality in the helper and all conclusions,
retaining the search cache. Times include process startup. Construction
includes preprocessing and compilation with `-fsyntax-only`. These are
single runs with concurrent builds. They do not predict CI timing.

| Uses | Dependency | Build s, before / after | Replay s, before / after | Build KiB, before / after | Replay KiB, before / after | Bytes, before / after |
| ---: | --- | --- | --- | --- | --- | --- |
| 1 | Original | 0.32 / 0.26 | <0.01 / <0.01 | 90884 / 83428 | 4900 / 4656 | 26828 / 1708 |
| 1 | Reversed | 0.31 / 0.30 | <0.01 / <0.01 | 92112 / 84508 | 4940 / 4600 | 26828 / 1708 |
| 100 | Original | 1.10 / 0.42 | 0.10 / <0.01 | 154008 / 84836 | 24572 / 5996 | 1877317 / 89905 |
| 100 | Reversed | 1.20 / 0.32 | 0.10 / <0.01 | 153948 / 84752 | 24768 / 5908 | 1877317 / 89905 |
| 1000 | Original | 9.62 / 0.66 | 1.08 / 0.07 | 741156 / 115628 | 231932 / 19060 | 18702821 / 893608 |
| 1000 | Reversed | 10.95 / 0.70 | 1.26 / 0.07 | 753772 / 115988 | 231064 / 18704 | 18702821 / 893608 |

Baseline 73bca4d50 wrote N+1 self-contained proof trees. Format 2 wrote
one direct proof and N references, each with a separate discharge proof.
The benchmark does not add library Laws.
