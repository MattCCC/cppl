# Typed Law acceptance for 1.2.0

This register supplements [RFC 0050](../rfcs/0050-typed-law-replay.md).
Open entries describe required checks. A successful specialization does
not close a row. A dash means no independently verified result recorded.

### Selected instances

The producer first tries the existing proof reductions. It can then
match the expanded premises against terms in the goal, search from
both ends of an equation or join the antecedents of a quantified
implication. The reader checks the proposed substitutions and the
kernel checks the resulting obligation. Search has a shared budget of
16,384 steps, up to 64 facts for implication search and a 64 KiB budget
for encoded rewrite keys. The reader applies its own node, depth and
type checks. Exhausting either budget grants no evidence.

The algebra fixture imports eight checked Laws into a second file.
It rechecks all eleven obligations without assumptions, compares
two evidence files byte for byte and compiles the erased projection
separately. Changing a selected argument, an intermediate value or the
earlier declaration breaks replay. The formal test runs the same
examples through extracted replay with the shared native reader.
The proof of `selection_execution_sound` concerns the modeled
eliminations and equality links. Native decoding and the source mapping
are still in the [correspondence boundary](../TRUST.md#mathematical-schema-correspondence).

### Acceptance matrix

| Requirement and SPEC | Example and baseline gap | Required path | Judgment or Rocq | Positive | Negative | Mutation | Replay | State |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| B1, B4, B6, D1 SCHEMA-006,009,023,026,029,067 | Use an algebraic property without enumerating every tuple | select_instances, select_binders, SelectionReplay, checked_leaf | selected_context_sound, sufficient_goal_sound, selection_execution_sound | invert, grouped, ordering, dependent, addN, map_put_commutative | changed operator, missing condition, wrong fiber, changed link, fixed_key, same_key | typed-law-focus-* | selected.ev, properties.ev, e2e_math_map_algebra | Structural instances and scalar specialization with explicit prerequisites |
| A4, B4, D1 SCHEMA-009,021,067 | Infer through nested applications of an earlier family reference | Substitution::infer_component, apply, check_indices | component_escape, component_inference, family_composition | use, useIndex, useBoth, useMap | swapped-family.ev, other index, escaping length | typed-law-infer-family, typed-law-component-fiber | family-types.ev | Four imports and four references, including a separate premise proof. |
| A4, B4, D1 SCHEMA-009,022,031,067 | Recover a type from a sequence element or map key under a dependent binder | Substitution::infer_component, dependent, match | component_weakening, component_inference, instantiate_checked | nested, sized, visible, table, operation | different local index, inconsistent carrier, malformed sequence | typed-law-infer-sequence, typed-law-infer-length, typed-law-infer-key | elements.ev | Five imports and five checked references. Signature reconstruction is native. |
| B1, D1, E2–E3 SCHEMA-029,067 | Verify coordinate paths and a whole equation as a proposition argument | edge_collect, edge_walk, eq_check, eq_apply, eq_fact | edge_proof_sound, eq_tuple_sound, equation_execution_sound, equation_application_execution, equation_fact_execution | transitive, repeated, collapse, compound, closed | reversed path order, changed intermediate slot, omitted prerequisite, wrong proposition | replay-equations-* | paths.ev, formal_coq_wire_boundary | Flat rigid calls under zero or more variable equations |
| B1, B6, D1 SCHEMA-026,067 | Retain the successful argument tuple when several calls share a result type | Applications::argument, Instances::expand | supplied_substitution, supplied_instances | tag, second, reversed, dependent, eighth, use | missing fact, unrelated input, reused proof at a different tuple | typed-law-tuple-* | tuples.ev | Producer search only, up to eight proposals |
| B1, B4, D1 SCHEMA-009,022,026 | Pass and return operations depending on a previous index | type, open_domain, infer_component, Applications::indices | indexed_operation_substitution, indexed_return_substitution, indexed_return_execution | applyAt, guided, byArgument, byLambda, useGoal | inconsistent operation, escaping index, function comparison, wrong fiber | typed-law-indexed-op-* | indexed-op.ev | Function inputs and outputs, nested signatures, explicit reference actuals and lambdas |
| B1, B6 SCHEMA-022,026 | Build a witness by applying a returned function | Applications::apply, total_argument, open_applications, application_type | supplied_reapplication, supplied_reapplication_substitution, component_execution_sound | triple, multiple, paired, operation, reordered | missing input, changed arity, bare head, internal tag, missing property | typed-law-reapply-* | reapplied.ev | Complete applications in supplied trees |
| B1, D1, E2–E3 SCHEMA-029,067 | Recover both calls independently of the proof of the projected identity | congruence, rigid_check, rigid_apply | rigid_tuple_sound, rigid_substitution, rigid_execution_sound, rigid_application_execution | binary_congruence, binary_reordered | changed tail, changed head, wrong level, altered prerequisites or actuals | replay-rigid-* | one.ev, consumer.ev, formal_coq_wire_boundary | Flat rigid calls, one variable equality, reference actuals |
| B3, B6 SCHEMA-023,026 | Use a dictionary field as a witness or an argument | Applications::projections, total_argument, infer | supplied_field_instance, supplied_field_call, supplied_substitution | member, build, useMember | missing input, wrong carrier, changed operation | typed-law-dictionary-witness-* | dictionary-values.ev | Total values and fully applied operations |
| B1, B4–B6 SCHEMA-009,026,030 | Construct a quantifier instance from a call on a total projection | Applications::projections, total_argument, infer | supplied_pair_call, supplied_restricted, supplied_substitution | dependent, choose, viaLength, throughPair | changed receiver, nested operation, lookup without a guard | typed-law-projected-* | projected.ev | Single projection of a common slot |
| D1, E2–E3 SCHEMA-004,067 | Reconstruct propositional applications from the typed prefix | decode_entries, pure_apply | pure_subst_sound, pure_required_sound, pure_apply_sound, propositional_application_execution | reorder, nested, compound | stale dependency, self reference, omitted premise, wrong result, out-of-range unused actual | replay-logical-* | logical.ev, formal_coq_wire_boundary | Propositional substitutions including chains |
| A3, E2–E3 SCHEMA-004,067 | Independently align direct propositional declarations with the kernel goal | document_obligation, check_schema, pure_check | pure_align_sound, pure_check_sound, propositional_execution_sound | prop_compose, equivalent | aliased slots, wrong connective, missing reverse implication, changed inventory | replay-logical-* | one.ev, formal_coq_wire_boundary | Executable check after decoding, direct logical fragment |
| B4–B6 SCHEMA-009,026,067 | Compose projections and check calls in separate scopes | Composition, branches, branch_calls | combined_sound, combined_substitution, combined_execution_sound | both, two, finitePair, useBoth | wrong fiber, unused or duplicate record, wrong dependency | typed-law-combined-* | combined.ev | Eight leaves with one explicit call per leaf |
| B6 SCHEMA-026, FORALL-001, EXISTS-005 | Prove quantified subgoals in separate contexts | reconstruct, branches, checked_leaf | branch_split_sound, branch_tree_sound, branch_body_exact, branch_execution_sound | splitAll, splitSome, noSome, commute, dual, underBinder, useBoth | leak, missing, oneDirection, independent, otherCase | typed-law-separate-* | separated.ev | Up to eight independently opened leaves |
| B4 SCHEMA-009,026 | Select the index from the result or a later input | Applications::indices, match, apply | supplied_substitution, supplied_instances | target, guided, inferred, zeroFiber, diagonal, reordered | offDiagonal, other-fiber.ev | typed-law-guide-* | indexed-calls.ev | Producer search only |
| B1, B4, B6 SCHEMA-004,009,026,067 | Supply a total application absent from the source formula | witness_calls, Instances::supply, infer_type | supplied_substitution, supplied_instances, component_execution_sound | dependent, step, reverseChain, needImage | missingFiber, cycle, noInput, unmet | typed-law-supply-* | supplied.ev | Bounded producer proposals, explicit checked call |
| B6 SCHEMA-026, EXISTS-005 | Open existential premises inside conjunctions | open_conjuncts, weaken, quantify | witness_block_sound, witness_block_fresh, witness_block_execution_sound | doublePack, arrowPack, fiberPack, leftAll, viaPack | shared, escapePack, alternativePack, vacuousPack | typed-law-pack-* | packed.ev | Fresh witnesses and dependent domains |
| B4–B6 SCHEMA-009,026,067 | Instantiate a nested existential or universal at pair projections | Instances::components, infer, rebase | component_projection_pair, component_projection_sound, component_execution_sound | first, second, paired, specialize, fiber, viaPair | otherIndex, otherPair, wrongSide, noPair | typed-law-pair-* | pairs.ev | Exact projected domains |
| B5–B6 SCHEMA-010,026,067 | Recognize natural unit bounds after specialization | FiniteProjection, TypedLaws::add | FP_below_one, FP_at_least_one, finite_symbolic_sound | oneLower, oneUpper, underOne, viaOne | twoLower, twoUpper, unit-two.ev | typed-law-unit-* | unit-bound.ev | Natural comparisons with one |
| A1 SCHEMA-001,066 | Nominal slots with distinct codomains | math_typed.cpp, evidence_schema.cpp | scope and signature check | other, renamed | different | typed-law-identity | more.ev | Structural fragment |
| A2 SCHEMA-003,021 | Scoped natural offset and exact successor | Encode::type, Substitution::universe, bind_sort | level_substitution, universe_successor | forward, numeral, successor | swapped base, self type, overflow | typed-law-base, typed-law-successor, typed-law-offset | levels.ev | Checked offsets 0–255 |
| A3 SCHEMA-004,029,066 | Use a newly introduced local assumption in a repeated implication | Search::lookup, Search::use | structural_substitution | noFixedPoint, reversed, impossible, used | cycle, classical, captured.ev | typed-law-local-premise | nested-proof.ev | Constructive implication elimination |
| A3 SCHEMA-004,066 | Opaque proposition tokens | evidence_schema.cpp | structural_substitution | prop_compose | undecided | typed-law-structural | one.ev | Structural fragment |
| A3 SCHEMA-004,066 | Check both implications at a common conclusion | Search::use, structural | structural_cases, structural_substitution | flip, common, derivedSplit, applyTwice | missing branch, circular implications | typed-law-cases-evidence, typed-law-cases-left-case, typed-law-cases-right-case, typed-law-cases-split, typed-law-cases-premise | cases.ev | Structural fragment |
| A4 SCHEMA-002,009,067 | Infer a closed sort under a binder and compare the entire signature | Substitution::infer_component, apply, dependent | component_weakening, component_inference, component_escape, instantiate_checked | renamedPair, named, anonymous, captured, outer, forwarded, compound | escaped local, changed carrier, wrong universe or arity | typed-law-depth, typed-law-component-* | inferred.ev | Checked Pi and Sigma components |
| B5–B6 SCHEMA-009,010,026,031 | Preserve finite domains and check the body even at zero | ordinary, type, domain, reduce_empty, quantify | finite_empty_quantifiers, finite_replay_empty | vacant, noWitness, pairIndex, applyIndex, caller | nonempty, illTyped, stale | typed-law-finite-*, typed-law-fiber-empty-body | finite.ev | Quantifier opening, introduction and elimination |
| B5–B6 SCHEMA-010,026,031,067 | Project a symbolic empty domain after specialization | FiniteProjection, remove_unused_binder, TypedLaws::add | finite_symbolic_sound, finite_symbolic_scope, finite_symbolic_checked, finite_symbolic_execution_sound | emptyIf, shifted, indirect, useEvery | shadow, depBound, wrongBound, symbolic-use.ev | typed-law-symbolic-* | symbolic.ev | Both polarities and constant bodies |
| B5 SCHEMA-009,010,022,026,031 | Substitute the actual index in argument, result and projection types | open_domain, finite_bound, Observations::observe | finite_replay_substitution, finite_replay_pi, finite_replay_sigma | finiteCall, finitePi, finiteBeta, finitePair, finiteField, finiteInstance, finiteCompound, finiteScalar | swapped, wrongChoice, wrongResult, smaller, wrong-fiber.ev, wrong-sigma.ev | typed-law-fiber-* | fibers.ev | Ordinary positions under [RFC 0052](../rfcs/0052-finite-index-domains.md) |
| B6 SCHEMA-010,026,068, EXISTS-003,004 | Reconstruct the lower and strict upper guards under the same existential | Observations::witness_goal, avoiding_witness, kernel rule 16 | finite_index_projection, finite_replay_guard, finite_replay_prefix, finite_replay_checked, finite_execution_sound | fresh, other, finiteUnderAll, finiteLocal, reused | noRoom, negative, past, zeroIsEmpty, forged-finite.ev, changed bound with recomputed identity | typed-law-fiber-strict, -binder, -conjunction, -fresh | finite-index.ev | Bounded scalar predicates |
| B6 SCHEMA-010,026,068, EXISTS-003,004 | Reconstruct the guarded natural existential and check a concrete selector | Observations::witness_goal, avoiding_witness, kernel rule 16 | natural_witness_projection, scalar_execution_sound | freshNatural, otherNatural, insideNatural, reusedNatural | noRoomNatural, negativeNatural, pastNatural, hiddenNatural, forged-index.ev | typed-law-index-lower, -upper, -shift, -outer, -local, -property, -existential, -quantify, -candidate, -select, -source | index-use.ev | Scalar natural properties |
| B1 SCHEMA-004,066 | All coordinates required | Reduction::equality | binary_congruence | binary_congruence | invalid_identity, wrong_tail | typed-law-argument | one.ev | Structural fragment |
| B2 SCHEMA-004,022 | Typed lexical lambdas, predicate and function arguments | infer, Substitution::rewrite | weaken_lookup, beta_actual, beta_captured | composed, capture, higher, curry | changed captured variable, wrong arity, eta | typed-law-beta, typed-law-capture | closures.ev | Structural fragment |
| B3 SCHEMA-004,023,024 | Explicit dictionaries and operations | Encode::bind, field_type, infer, instantiate | projection_typed, projected_congruence | forward, projected, supplied | wrong instance, wrong carrier, missing field | typed-law-dictionary, typed-law-field, typed-law-field-type | fields.ev | Structural fragment |
| B4 SCHEMA-003,009 | Substitute prior arguments in each component and result | open_domain, infer, Substitution::family, dependent | second_sized, dependent_beta, family_composition, dependent_instantiation | fromPair, familySized, inferType, betaPi, piSpecialized | escaped slot, stale index, wrong result, wrong universe | typed-law-local-domain, typed-law-pi-call, typed-law-pi-lambda, typed-law-pi-ref, typed-law-fiber, typed-law-family-index, typed-law-family-body, typed-law-family-closure | domains.ev, dependent.ev | Structural fragment |
| B5 SCHEMA-010,011 | Retain predicates, bounds, sizes and lift levels | domain, Substitution::match, infer | domain_introduction, finite_empty, transport_checked, restricted_replay | bounded, empty, below, castLength, castUse | stale index, reverse proof, wrong lift | typed-law-index, typed-law-transport, typed-law-lift, typed-law-finite | domains.ev | Structural fragment |
| B6 FORALL-001, EXISTS-001,004,005, SCHEMA-026 | Open eigenvariables and specialize at typed actuals | evidence_quantifiers.cpp, detail::rebase | universal_instances, existential_instances, eliminate_fresh, quantify_right | witness, every, unpack, underArrow, indexedWitness | escape, independent witnesses, empty type, stale index | typed-law-witness-domain, typed-law-witness-fresh, typed-law-quantifier-side, typed-law-intro-kind, typed-law-quantifier-or | quantified.ev | Structural fragment, no arbitrary witness search |
| B6 SCHEMA-004,025,026,066 | Use a typed application in the common context, transport predicate arguments | Instances::collect, Relations::predicate | applied_universal, applied_witness, predicate_transport | predicate, project, tuple, result, step, imageUse, member | wrong slot, different field, fixed point, sampled premise | typed-law-predicate-* | predicates.ev | Typed application witnesses |
| C1 SCHEMA-006,018,022,028,032 | Check general helper types before expansion | TypedDefinitions, apply_definition | expand_definition, choose_defined, choose_substitution | nestedHelper, forwarded, underBinder | dead arm, recursive edge, invalid generic body with a valid instance | typed-law-helper-arm, typed-law-helper-result, typed-law-helper-guard, typed-law-helper-order, typed-law-helper-closure, typed-law-helper-branch | definitions.ev | Structural fragment |
| C1 SCHEMA-004,009,022 | Apply a function returned by a saturated call | Substitution::invoke, application_type | supplied_substitution, returned_application_execution | bothLists, applied, predicate | swapped binders, forged internal node, unequal heads, inverse implication | typed-law-returned-head, typed-law-returned-argument, typed-law-returned-wire, typed-law-returned-domain | returned.ev | Congruence conditional on the interpretation of both argument lists |
| C1 SCHEMA-005,010,028,030,032 | Bind path evidence to its own arm | Witnesses::resolve, choice_type, decision_type | scoped_choice_defined, scoped_choice_substitution | read, forward, nested | wrong arm, escaping witness, decision on membership | typed-law-branch-* | branches.ev | Named guarded observations |
| C2 SCHEMA-007,031,032 | Preserve nominal types, branch scopes and the self field | evidence_inductive.cpp, TypedDefinitions::eliminate | enumeration_elimination, enumeration_identity, chain_elimination, chain_substitution, chain_constructor_equality | chain, step, specialized | wrong arm, escape, unselected type mismatch | typed-law-nominal, typed-law-chain-arity, typed-law-ctor-*, typed-law-step, typed-law-arm* | inductives.ev | Constructor reduction and identity |
| C2 SCHEMA-007,031,032 | Reconstruct the entire implication for every constructor | constructor_cases, Cases::specialize | chain_cases, enumeration_cases, cases_substitution | flipTwice, pair, cycle, unroll, guarded | missing tag, missing base, wrong predecessor, expansion limit | typed-law-split-* | split.ev | Exhaustive structural cases |
| C2 INDUCT-001–005 | Existing natural and unsigned induction only | kernel/src/proof.cpp, kernel_induction_test | Checker, BoundedKernel | e2e_induction | negative_induction | existing induction suite | e2e_proof_evidence | Existing rules retained |
| C3 SCHEMA-012,036,039,040 | Ordered equivalence evidence, lift independence and uses | math_scalar.cpp, evidence_scalar.cpp | quotient_equality, quotient_lift, quotient_substitution, scalar_execution_sound | congruent, flipped, unique, boolean | swapped roles, missing proof, changed relation, cyclic lift, representative leak | typed-law-quotient-* | quotients.ev, consumer-q.ev | Concrete scalar fragment |
| C4 SCHEMA-005,014,030, CXXTYPE-016 | Preserve the earlier evidence for this observation | Witnesses::resolve, infer | sequence_witness, membership_witness | lookup, lookupUse, key | wrong key, different sequence, later premise | typed-law-witness, typed-law-sequence, typed-law-map | domains.ev | Named observations |
| C4 SCHEMA-029,030, CXXTYPE-016 | Prove equality paths and transfer individual defined observations | Relations, Reduction::equality | path_sound, membership_transfer, read_transfer, size_transfer | mapKey, mapValue, readValue, sequenceUse | unequal keys, different sets, equal lengths, matching samples, missing link | typed-law-relation-* | relations.ev | Positive congruence and transitivity |
| C4 SCHEMA-029,030,060, CXXTYPE-016 | Require both inclusions, and guarded reads on the full domain for maps and equal-length sequences | Relations::extensional | collection_set, collection_map, CollectionTerms.map_equal, collection_sequence, collection_sequence_guarded, sequence_check_sound | setEq, subsetBoth, mapEq, map_equal_by_reads, client_reordered, seqEq, sizedEq, booleanMap, setUnderBinder, setUse, mapUse, seqUse, math_sequence_equality.cpp | oneWay, reverseOnly, singleKey, keysOnly, missingKeys, wrongValue, wrongSlot, one_way, restricted, unrelated, missingLength, wrongCollection, negative/math_sequence_equality | typed-law-whole-*, replay-whole-* | whole.ev, e2e_math_map_algebra, e2e_math_sequence_equality | Explicit universals over collection parameters |
| C4 SCHEMA-029,073,074 | Require an equation that an assumption in force states as itself or by congruence | Reduction::state, Reduction::sufficient, Reduction::concluded | required_sound, stated_sequent_sound, assumption_required | math_stated_equations.cpp | negative/math_stated_equations | typed-law-stated-* | e2e_math_stated_equations, evidence_test_equations.cpp | Structural reading |
| C4 SCHEMA-013,027,028,034,037,038 | Recover total operations without changing partial C++L operations | Concrete::model, decide, value | models_at_zero, corrected_pair_exact, natural_cut, decide_holds | natCut, natZero, intZero, signs0–5, decision | wrong domain, implicit coercion, model swap, negative exact multiple | typed-law-model-* | models.ev | Scalar fragment, bounded expansion |
| C4 SCHEMA-002,028,035,036,067 | Explicit truth and decision conversions in concrete Boolean Laws | BooleanCalls, Scalar::expr, Concrete::decide | decide_holds, scalar_execution_sound | reflect, applied, recall, choice, ordinary-bool.cpp | missing premise, shadowed call, dangling Boolean reference, implication in place of equivalence | typed-law-bool-scope, typed-law-bool-exact, typed-law-bool-binder, typed-law-bool-truth, typed-law-bool-value | booleans.ev, consumer-bool.ev | Concrete Boolean fragment |
| D1 SCHEMA-001,067 | One earlier proof and a typed substitution | instantiate | instantiate_checked | binary_reordered | missing, swapped | typed-law-result, typed-law-guard | one.ev | Structural fragment |
| D2 SCHEMA-067, TU-004, LAW-007 | Recheck a matching record against the consumer's declaration and prefix | law_exchange.cpp, math_typed.cpp, portable.cpp | instantiate_checked | provider.cpp and consumer.cpp | resealed dependency, wrong proof, local namespace | typed-law-interface, typed-law-local, typed-law-portable | consumer.ev | Structural fragment |
| D3 SCHEMA-068,069 | Structural reduction for pure congruence | Reduction::formula | typed_replay_sound | nested | injective | typed-law-polarity | more.ev | Structural fragment |
| D3 SCHEMA-027,030,068 | Quantify scalar results, reconstruct congruence for each comparable tuple | Observations, observed_goal, Concrete::theorem | observation_slot, observation_tuple, observation_coverage, observation_replay | coordinates, paired, nested, bounds, seqRead, domain | wrong head, permutation, lost guard, partial subtraction, opaque proposition | typed-law-observe-* | observations.ev, caller.ev | Checked scalar observations, legacy paths outside this fragment open |
| D3 SCHEMA-027,029,038,068 | Scalar result at mixed arguments under original hypotheses | Observations::track, congruence, formula, model_domain | mixed_observation_guard, opaque_conjunct, mixed_observation_replay, observed_model | mixed, path, both, reverse, viaHelper | unproved opaque equation, missing scalar guard, opaque disjunction, model mismatch, changed ordinal | typed-law-mixed-* | mixed.ev | Checked equality paths and conjuncts, no arbitrary proposition decisions |
| E1 SCHEMA-067 | Typed S-expression version 2 | evidence_read.cpp, evidence_write.cpp | canonical decoding | typed_replay_checks_the_telescope_and_the_actual_structural_proof | length and version | typed-law-missing | one.ev | Structural fragment |
| E2 SCHEMA-067 | Rebuild the instantiated goal | validate_reductions | typed_replay_sound | binary_reordered | removed entry | typed-law-dependency | one.ev | Structural fragment |
| E3 SCHEMA-068 | Uniform interpretation of the checked structural proof | TypedLawReplay.v, replay_driver.ml | typed_checked, typed_execution_sound | formal_coq_typed_laws | invalid hypothesis in a prerequisite | typed-law-structural, replay-typed-dependency | AuditTypedLawReplay, ReplayAudit | Structural fragment, native correspondence open |
| E4 SCHEMA-008 | Erased proof-only declarations | pipeline.cpp | native execution | claims.cpp | stale.ev after refusal | typed-law-head | one.ev | Structural fragment |
| B3 SCHEMA-021,023,063 | Recover the six actual field equations | Product::check | product_checked_iteration, product_checked_balance | distribute, unique | wrong-iteration.ev, wrong-unit.ev | typed-law-product-* | product-use.ev | Explicit laws, checked permutations |
| B4 SCHEMA-020,021,023 | Specialize in the original parameter order | evidence_telescopes.cpp | ordered_weakening | explicit levels, multiple indices | changed level or dictionary | typed-law-ordered-* | scope.ev | Checked parameters |
| B6 SCHEMA-010,026,031, EXISTS-003 | Specialize a dependent witness application | Selection::specialize, Observations::index_property | witness_fiber_checked, witness_observation | fixedCall, supplied, earlier | wrongTuple, impossible, shifted-index.ev | typed-law-actual-* | actuals.ev | Positive equalities and argument candidates |
| C4 SCHEMA-028,031,066 | Interpret multiplicities and guarded reads | evidence_collections.cpp | parametric_count_decision, parametric_image_forall | getCount, image, sameResult | noDecision, filterBad, wrongImage | typed-law-count-*, typed-law-vector-* | collections.ev | Positive thresholds, rigid sequences and reflected keys |
| C4 SCHEMA-028,066,067 | Require both directions of the exact Boolean reflection | Relations::decision, Relations::reflection, Reduction::equality | parametric_decision_checked, parametric_decision_arms, parametric_decision_reflected | alternative, whenFalse, choiceIff, useYes | unrelatedDecision, wrongAlternative, partial-decision.ev, changed-decision.ev | typed-law-decision-* | decisions.ev | Checked decisions and guarded equality |
| C4 SCHEMA-037,038 | Check common remainder contexts | Concrete::residue | residue_replay_checked | period, shifted | wrongArm, noCancellation | typed-law-residue-* | residues.ev | Equal divisors including zero |
| D4 SCHEMA-067 | Reuse, including a changed dependency | tools/cppl-bench/typed-laws.sh | edge count | 1/100/1000 | stale identity | typed-law-identity | claims.ev | Measured |

## Importer obligations

SCHEMA-041–048 concern correspondence and accounting. SCHEMA-049–062
concern model obligations. SCHEMA-063–065 require proof reconstruction
and binding to the original input. The importing tools own those checks.
No kernel replay here counts an upstream declaration or modifies intake.

The first 12 unchanged `cpp-semantic` statements in the general translation
snapshot replayed with zero assumptions after Boolean elaboration. The
registered Boolean test also exercises an imported application, rejection
of a missing premise and differential replay. A prior potential C++ binding
of an unqualified intrinsic conservatively leaves ordinary calls to Clang.
An ambiguous call in an explicit mathematical application is refused.

Of the 25 unmodified target statements grouped by `Eq.mpr` in the
local casts sample, 22 replayed before RFC 0052. Rechecking the original
`Fin.forall_fin_zero` raised this to 23. The two balanced remainder
identities proved by the `residue` reduction bring this to 25.
A source proof head only selects inputs.
No Lean proof term, axiom or correspondence verdict enters the checker.

The additional 15 statements selected by source ID from `Iff.intro`,
local definitions and `of_eq_true` yielded seven independent proofs
initially. Reusing local premises proved `iff_not_self` and
`not_iff_self`, bringing the sample to nine. The bounded selector for
`Fin.exists_ne_and_ne_of_two_lt` raised it to ten under RFC 0052.
Both finite Laws were checked in their original form, separately
from the natural existential tests.
`Int.add_emod_right` brings this to eleven. The four remaining
propositional refusals require principles unavailable for arbitrary
propositions. For example `((P ==> Q) && ((!P) ==> Q)) ==> Q` for
arbitrary Q would give excluded middle at Q = P || !P.
These are local diagnostic samples. Each proof is for the unmodified
target statement.

All ten statements in the first `Eq` dependency sample were refused.
Four lacked a structure declaration, five referenced unresolved type
families and one used unsupported nested formal syntax. The sample
includes equality at proposition and function types. A proof of both
implications or agreement at every argument would not by itself
authorize either comparison under SCHEMA-029. [RFC 0054](../rfcs/0054-identity-and-logical-equivalence.md)
records the missing judgments and the four constructive counterchecks.

## Propositional correspondence

The private transport used to omit the typed declaration. It now
includes the raw schema bytes for each typed obligation. The extracted
checker validates direct formulas over proposition slots, truth, falsity,
implication, conjunction, disjunction and equivalence. The native emitter
still checks canonical bytes, identity and the full reduction.
The wire tests reuse a valid identity proof for a changed declaration
and try a duplicated forward implication as an equivalence. Both fail
without running the native emitter. All seven decoder mutations were
detected. The scoped audits cover 141 module and 109 execution statements.

The application check covers five obligations in `logical.ev` with
three explicit references. The wire tests change a premise-free
application while retaining its valid proof of truth, and omit a
required premise from a different application. Both are refused.
All twelve logical replay mutations were detected. The scoped audits
cover 145 module and 110 execution statements. Mixed and dependent
applications still use native typed reconstruction.

## Sequence equality

When both lengths are zero the read condition is vacuous. The native
reader retains the equations connecting both lengths to zero as proof
obligations. Two sequences of one sized type share their length.
The extracted `sequence_empty` follows paths through the size equations
independently, including those from sized types. In
`TypedLawReplay.sequence_empty_sound`, the facts must hold and the
decoder's number for the natural literal zero must denote zero.
Both lists are then empty for any element type. The proof requires
no element. The source and wire cases reject a missing length, two
equal positive lengths and the length of another sequence.

For SCHEMA-060, the extracted replay driver projects an equation
from `forall(@N i){ size(s) == size(t) }` when both sequences are
in the outer context. It may instantiate at zero. It applies the same
rule to equations of the sequences themselves and to chains of sizes
through outer natural parameters. The comparisons use the existing
`sequence_check` and its theorem `sequence_check_sound`. The theorem
assumes the facts decoded from the schema hold.

The private wire tests in `tests/formal/typed-replay-boundary.sh`
keep a valid structural proof while changing a sequence, omitting
the equal reads or shifting a guard out of position. The checker
refuses each change. The `replay-whole-universal` mutation removes
the independent check of these equations.

An implication can supply an equation when its antecedent is a
proposition already in force. The driver starts from the given facts,
projects conjuncts and applies implications until no new proposition
slot is known. Each addition comes from a premise, so circular
implications alone supply nothing. The original guard positions in
quantified reads are checked before this projection. Tests cover a
chain in reverse order, a cycle with no initial fact and reads that
name another sequence. This step belongs to the replay driver and
remains part of the correspondence boundary.

## Specializing sequence arguments

When comparing two concatenations, the encoder uses the collection term
builder for a single segment made by composing `update`, `reverse` and
`transform` on a parameter. Under the segment bound it substitutes the
local index into the read function (COLLTERM-005). The reader checks the
resulting statement against the specialized Law, including the guards of
both arms. A comparison requiring additional read guards keeps its case
expansion.

After checking the actual arguments, `instantiate` computes the total of
each sequence term's segment lengths once. For a direct `size` observation
it substitutes that expression under the same binders, leaving element
observations to the ordinary computation rules. This uses COLLTERM-004
without copying a segment body for every occurrence of its length.
`CollectionTerms.seq_of_length` and `read_single` establish the two
model rules. The correspondence of native substitution remains as in
`docs/TRUST.md`. The sequence algebra clients and
`construction-segment-*` mutations check index, guard, order and length.

## Checking collection constructors

The private replay driver visits constructors inside quantifiers,
segments, definitions and ordinary Law arguments. A sequence has at
most 64 segments. Each read function takes one natural index, and its
bound repeats the length under that binder. For example, when a length
itself contains a segment, the inner segment's local index moves by one
and its outer parameters stay fixed. A map's value function takes the
same key type and its guard repeats the domain predicate.

The driver can compare a length, bound, predicate or guard written
through a helper with its explicit form (SCHEMA-018). It substitutes
value arguments simultaneously, in declaration order. Calls in a
helper body must refer to earlier entries. This comparison covers
binder-free terms over scalars, sets and sequences of scalars with
membership, size, equality, order, conjunction, disjunction, addition
and multiplication. It visits at most 4096 nodes to depth 32 per
comparison operand. The native reader checks other expansions, including
those that exceed this independent comparison budget.

For a set predicate or map domain in this fragment, the driver identifies
membership in a fixed collection and equality with a fixed key in
either order. The extracted `domain_check` requires one bounded conjunct
or both disjuncts. `domain_check_sound` derives finite coverage from
`domain_denotes` using `bounded_covered`. This reasoning assumes the
decoded membership refers to a finite collection. For a read backed by
a lexical guard, the driver checks its witness in the original scope
with `gcheck`, including in definition bodies and universal arguments.
It then compares the collection and index in a repeated segment length
or map domain. Two proofs of one bound may occupy different positions.
The `replay-guard-*` mutations check both the positions and the identity
of the operands. The driver also projects a named premise or a case
condition at the position of a read to a condition for `gcheck`
(SCHEMA-010, SCHEMA-076). It checks premises before entering their
names. An unnamed premise occupies its original position without supplying
a witness. A case contributes one position for the entire condition,
including a conjunction. Its other arm proves an implication to bottom,
which cannot be a membership or a strict bound. A `choice` contributes
no case position. The `replay-named-*`, `replay-branch-*` and
`replay-read-*` mutations test scope and operand identity independently.
For SCHEMA-011, `transport_index` takes the length from the original
`sized` parameter or the destination of the preceding transport.
For natural literals, variables, sums, products and sizes of sequence
parameters the driver checks that the witness supplies exactly the
ordered equality from this index to the requested one. It looks up each
declared operand in the original context. Addition and multiplication
preserve operand order. A sequence size requires a sequence argument.
An ordinary sequence parameter supplies no exact index for transport. Equality
guards occupy a distinct class of conditions for `gcheck`. The
`replay-transport-*` mutations test order, nesting, scope and proof
positions. Local binder types, decidability, other transports and comparisons
requiring unexpanded applications remain with the native reader. The
`replay-construction-*` and `replay-helper-*` mutations test these
structural checks on the private wire with the reduced proof held fixed.

The scalar reconstruction of `size(transport(s, j, h))` uses the
checked destination `j` in the same scope, including under an existential
natural or finite index. It checks the transport with `infer_type` before
projecting that subterm. This uses the length conclusion of
`TypedLawReplay.transport_checked`. The source and equality witness stay
in the certificate. The `transport-scalar-*` and `transport-witness-*`
mutations cover the native projection.

## Finite domains and map equality

For CXXTYPE-015, `CollectionTerms.covered_reads` expresses coverage by
a list as the existence of an in-range index for every present key.
`tests/e2e/finite_support.sh` exercises both ordinary existential
elimination and the direct typed rule. The latter uses
`CollectionTerms.listing_check` in extracted replay. For premises built
from proposition slots and truth with conjunction, disjunction,
implication and equivalence, `pure_check` also compares their projection
into the reduced goal. The wire tests vary the subject of membership,
the sequence, the index, the result and the identity and scope of
proposition slots while preserving the proof of the reduced goal.
For a listing of the keys of `@Map<T,@N>` with a single equality
decision premise, the driver checks the two quantifiers, the order of
the keys on both sides of the equivalence required by SCHEMA-028 and
the decision's signature. The
premise can be inline or an application of a single definition. The
driver checks the definition in its own scope and binds its two
arguments in the Law's scope. It then uses `pure_check` for the
projected premise and `listing_check` for the sequence and its reads.
The driver still decodes these premises outside the extracted model.
The formal tests for finite support and sequence and map algebra compare
the native and extracted verdicts on compiler output.

For direct comparisons of set and map parameters, `whole_domains`
decodes universal inclusions, either separately or from a single
equivalence. `CollectionTerms.set_check_sound` proves that the two
inclusions give the same membership at every key. The result also
applies to map domains. `CollectionTerms.map_check_sound` uses it
with guarded read equations and `map_equal` to derive pointwise equality.
The reads must compare the same pair at the quantified key.
`tests/formal/typed-replay-boundary.sh` checks both orientations and
rejects a missing inclusion, another map or a fixed key. In
`setUnderBinder`, the implication introduces the membership comparison
inside a universal. Each premise keeps its own context, so a later
parameter cannot become an earlier collection or change the slot of
the earlier quantified key. The `replay-domain-*`, `replay-set-*` and
`replay-map-*` mutations exercise scope, decoding and the final checks.
For `mapEq` and `booleanMap` the two reads occur in the true arms of
total branches. The driver matches each membership guard, key, map
and witness. `TypedLawReplay.collection_map` permits distinct fallback
values. The wire tests change the tested map, the key and the witness.
These results depend on the decoded facts. Specialized Laws can still
require the native reader.

## Quantified subgoals

The six combinations in `combined.cpp` used to fail even though their
individual steps were available. Native and extracted replay check
seven imports and two applications. The two calls in `two` reference
slot 4 at different types. Swapping the functions or repeating a leaf
ordinal fails. All eleven composition mutations were detected. The
scoped module and execution audits cover 139 and 108 statements.
The Rocq derivation requires a component projection at each leaf for
its token interpretation. It does not certify the C++ decoder.

The five probes for `splitAll`, `splitSome`, `noSome`, `commute`
and `dual` previously stopped at opaque quantifiers. The nine proofs
in `separated.ev` include seven imports and two references. One
application reopens two universal prerequisites separately. Each
leaf uses the common token prefix under its own interpretation.
Tests check the exact eighth and ninth leaf boundary and reject a
reused proof after changing the other goal to false. All eight
mutations were detected. The scoped audits cover 137 module and
106 execution statements. Leaf recovery still requires correspondence
between a typed source sequent and its structural reduction.

## Supplied applications

A final bounded pass can use both fields of a dependent pair, a
restricted value or a sequence length. All six original projection
probes had unresolved existential goals. The ten proofs in `projected.ev`
include eight imports, a choice between two pairs of the same type
and an earlier prerequisite discharged by a projected argument.
All nine mutations were detected. The scoped audits cover 147 module
and 110 execution statements.

The six original probes for `inhabit`, `dependent`, `binary`, `step`,
`image` and `compose` failed with an unresolved quantified goal.
`supplied.ev` contains nine imports and two uses. A repeated check
of `needImage` needs the earlier proof, the supplied call and its
specialized predicate. The producer tries at most eight calls. If the
first pass proposes none, a second pass for dependent functions can
match the required result and later input domains. Each pass has 4096
units of work for matching and constructing signatures and terms.
It chooses one tuple per function and can miss a different tuple of
the same types. Replay makes no such choice. The six assumption-free
proofs in `indexed-calls.ev` include a reordered use and a repeated
index after a failed partial match. All four search mutations were
detected.
The eleven mutations cover the application, result, scope, candidate
limit and wrapper. All were detected. The module audit covers 134
statements and the execution audit covers 105. The model describes
typed applications under substitution. It does not derive typing
from the native byte decoder.

## Conjunctive premises

The eight proofs in `packed.ev` include two applications of the same
earlier declaration. One uses the original existential unchanged.
The other opens a witness and specializes a universal at that witness.
All eight mutations were detected. The scoped audits cover 132 module
and 105 execution statements. The execution theorem requires a valid
interpretation for every witness block and keeps the requested
conclusion outside that block.

## Pair projections

The pair fixture imports eight proofs and discharges one local application.
Five direct targets previously failed proof search. The finite target
previously used a scalar certificate. All six now have structural proofs
using components. Replay checks the specialized premise in `viaPair`
and the dependency in `pairedUse`. The unit suite includes 64 and 65
candidates, with a closed call contributing the odd candidate. All six
pair mutations were detected. The scoped audits cover 130 statements
and 104 execution statements. The execution theorem assumes the
projection relation between the source interpretation and the checked
sequent. Native reconstruction correspondence remains open.

## Finite index replay

The scoped `AuditTypedLawReplay` build checked 83 closed statements.
The extracted checker audit checked 102, including `finite_execution_sound`.
This theorem uses the actual accepted sequent, opens only the supplied
universal arguments and proven premises, and recovers a witness below
the evaluated bound. It does not certify the C++ parser or the upstream
translation. The native reader and the extracted execution path still
require exact goal reconstruction at the typed certificate boundary.

The selector tests use three, four and five arbitrary excluded values.
`finite_selector` proves availability for an arbitrary finite list.
`finite_selector_universal` and `selector_conjunct` justify supplying
a predicate at the very same witness from a universal premise. Each
branch still contains ordinary existential introduction evidence.
`selected.ev` checks import, native and extracted replay, and the
changed witness in `forged-selector.ev` must fail. `insufficient` and
`noElement` check failure for inadequate or possibly empty domains.
The nine `typed-law-selector-*` mutations cover domain and predicate
identity, hypothesis scope, slot shifts, partition and leaf choices.
The interval search has a shared operand branch budget. No fixed number
of excluded indices guarantees proof construction within that budget.

## Symbolic finite domains

The `finite_unit` extension preserves the old `finite` projection.
Before this extension `oneLower` failed at the scalar observation
fallback. The new fixture checks five assumption-free obligations,
including an explicit use of `needsAll` with its specialized premise.
The unit test rebuilds a proof with the original telescope and checks
that the same evidence fails with the old projection. All five unit
bound mutations were detected. The scoped audits cover 128 module
statements and 103 execution statements.

The original declaration
`law emptyIf(@N n,@Fn<@Fin<n>,@Prop> p) expects(n==@N(0)) proves(forall(@Fin<n> i){p(i)});`
failed to prove. The `finite` projection supplies the alternative
`n==@N(0)` at a universal. At an existential it requires nonemptiness
alongside the property. Only a constant body can lose its binder.
The proof of `finite_symbolic_constant` constructs index zero with a
strict bound in the nonempty case. The four new module theorems bring
the scoped audit to 128 closed statements. The execution audit checks
103 statements including `finite_symbolic_execution_sound`. This
requires the projection relation at the checked sequent. Native
correspondence remains a separate obligation.

`symbolic.ev` checks 19 imported proofs and four applications with no
trusted premises. In `indirect` the only finite binder occurs in an
earlier premise. In `useEvery` an ordinary type parameter becomes
finite at the application. Replay rejects the wrong dependency, the
wrong bound and an inhabited type without the required universal.
The source suite checks erasure and distinguishes unproved properties
from malformed binders. The unit suite changes the bound under a
recomputed identity, checks the exact projected sequents and exercises
the depth limit. All 18 `typed-law-symbolic-*` mutations were detected.

## Parametric sequences and multiplicities

[RFC 0053](../rfcs/0053-parametric-collections.md) uses the original
typed declaration to reconstruct each guard. The `kernelJ` diagnostic
sample had nine Multiset and eight Vector refusals, counting
`Vector.cast.congr_simp` among the latter. The 17 unchanged Law texts
passed separately with one assumption-free obligation each in native
and extracted replay. This checks the target declarations. A claim
about an upstream theorem still needs its own correspondence proof.

`collections.ev` exercises 15 imported Laws and two applications. One
uses a type after a length. The other specializes the map lookup at a
renamed carrier, key and decision. It covers reflected decisions, map membership,
positive thresholds, a mapped read, a transported comparison and
empty sequences. `filterBad`, `wrongCount`, `switched`, `noDecision`,
`staleKey`, `wrongImage`, `bad-sort.ev` and `bad-reflection.ev`
exercise distinct refusals. The 15 `typed-law-count-*` and
`typed-law-vector-*` mutations include the level, direction of order,
index, tested pair and branch. The scoped Rocq audit now checks 95
closed statements including 12 `parametric_*` lemmas. In particular
`parametric_count_decision` relates thresholds to a supplied decision,
and `parametric_image_forall` requires the very same map and sequence.

At an application, check substituted premises in order before using
their decisions in subsequent premises or the conclusion. Keep all of
them as obligations. `useCount` fails if the caller switches to another
decision without supplying its reflection, or omits the lookup equation.
`wrong-reflection.ev` changes the dependency. The two
`typed-law-reflection-*` mutations and `typed-law-guard` check this path.
The scoped audit includes `parametric_reflection_replay` for the
original proof and the caller's separate discharge (121 statements).

## Reflected decisions

`decisions.ev` checks eight imports and one explicit application.
Seven declarations use `law 1` for choices and decisions. The eighth
retains `law 0` for an equivalence with the same equation on both sides.
The application rechecks the supplied premises and references the
first proof. Its projection also uses `law 1`. Both variants require
uniform structural evidence. Replacing the variant, dropping a direction
of an equivalence or using the decision at another argument fails.
The unit test reconstructs the projected implication without a frontend
and checks the original and unknown ordinals separately.

The `parametric_decision_*` proofs use the actual checked sequent via
`typed_replay_sound`. For a conditional, each arm must establish the
equation under its own guard. For a reflected guard the proof must
also establish the equivalence. The native reader still has to match
the checked formula to the original declaration.

For `P || (!P && Q)` and its reverse, `Relations::decision` requires
the exact Boolean reflection for P and the implication `!P ==> Q`.
`parametric_decision_guarded` derives both orders from the checked
sequent. In `map_put_erase`, P compares the queried key with the
updated key and Q is membership in the original map. The tests in
`e2e_math_map_algebra` also exercise an abstract predicate and reject
a missing consequence, the opposite guard and one-way reflection.

One test of the `typed-law-decision-*` mutations gives
a full reflection at y and only one implication at x. This exercises
the second projection without letting the check for available
decisions mask a missing direction at the requested argument.

## Ordered parameters

[RFC 0051](../rfcs/0051-family-and-structure-telescopes.md) uses
`telescope`, `actuals` and `parameters` nodes in the typed tree.
The declaration and its arguments have distinct scopes. The reader
checks each earlier binder before specializing the next. A structure
name carries its field templates and complete parameter signature.
The unary level-zero form keeps its original encoding.

`scope.ev` checks nine imports and a local use. It covers the two
RFC examples, an explicit dictionary, a family literal over a level,
a carrier and a size, a dependent finite index, and a dictionary
index. The test rejects swapped dictionaries, levels, arities and a
wrong result universe. Nine `typed-law-ordered-*` mutations include
unused arguments and a forward level reference. Seven `ordered_*`
lemmas bring the scoped audit to 102 statements. They cover arbitrary
ordered environments, substitution, weakening, level and projections.
Replay of the resulting kernel terms is separate from checking the
native correspondence of the typed trees.

## Product and iteration replay

The four remaining `kernelJ` inputs used level-zero structure declarations
with a symbolic level at the use. All four originals still fail that
check. Copies changing only the carrier declaration and its level
argument pass native and extracted replay with one assumption-free
obligation each. These cover `inv_unique`, `neg_unique`, `mul_pow` and
`nsmul_add`.

The `factors` edge in [RFC 0051](../rfcs/0051-family-and-structure-telescopes.md)
records field and premise positions. Replay checks the actual equations
and a permutation with multiplicity. For iteration it requires the zero
and successor equations in addition to the four monoid laws. The scoped
audit checks 112 statements including ten `product_*` lemmas. The
induction in `product_iteration` uses its hypothesis only at successor.
`product_checked_iteration` and `product_checked_balance` specify the
equations and permutation that the native projection must recover.

`product-use.ev` exercises two imported proofs, a dependent use and
erasure. The tests reject missing or changed equations, a different
occurrence count, a changed iteration field and a wrong insertion.
Ten `typed-law-product-*` mutations cover the equation checks, field
positions, independence of the index and permutation comparison.

## Euclidean remainder

The `residue` projection checks a common context and one ordered pair
of holes, each with the same divisor. The original typed theorem
retains all operands, choices and premises. `residues.ev` checks five
imported proofs and one specialization. Tests reject a changed branch,
truncation, cancellation and a different divisor. Ten
`typed-law-residue-*` mutations include changing just one repeated
occurrence. The scoped Rocq audit now checks 116 statements including
`residue_replay_checked`. It connects a checked scalar equality in the
original telescope to the relation `residue_steps`. This relation uses
the exact corrected remainder, including the zero-divisor case.

## Applications in existential properties

`actuals.ev` contains seven imported proofs with existential introduction
and a checked application. An independent call can be observed before
introducing the index. A dependent call requires either a universal
premise at the same domain or an actual at which the whole property
can be proved. The latter projection explicitly includes equality of
the selected index and the actual. A mismatched tuple cannot justify
a predicate. All seven `typed-law-actual-*` mutations are detected.
The scoped audit at this step checked 120 statements including the injectivity of
the finite projection at a fixed bound, substitution and replay of the
guarded existential. Proof search remains bounded.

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

A repeat after the reflection fix in d4a5f43e wrote the same 893,608
bytes at 1000 uses. Construction took 0.31 s and replay took 0.01 s
with peak RSS of 114,280 and 19,108 KiB respectively. The reversed
dependency took 0.19 s and 0.01 s. The timings vary with system load.

After adding `law 1`, the 1000-use case retained one direct proof,
1000 references and 893,608 bytes. The two dependency orders took
0.15 s and 0.14 s to construct and 0.01 s each to replay. This
benchmark exercises the unchanged congruence path.

## Scoped verification

The d4a5f43e series passed 19 selected native, integration and
architecture tests, including the independent evidence suite.
The typed Law suite also passed differential replay with the extracted
checker. The 17 unchanged collection targets and four explicit-level
dictionary targets each passed separately. The module audit checked
121 closed statements and the extracted execution audit checked 102.
The isolated ASan and UBSan build of `unit_evidence_test` passed.
These checks do not constitute a full repository audit or prove native
decoder correspondence.

After adding reflected decisions, 18 selected CTest cases and
`ci_mutation_anchors` passed. The typed Law suite passed native and
extracted replay, including the original projection in `choiceIff`.
All 17 unchanged targets and the four explicit-level targets passed
again. The four original dictionary declarations still fail their
level check.
