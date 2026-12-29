#!/usr/bin/env bash
# Disables one soundness check at a time in a disposable source copy, and
# reports whether the suite noticed.
#
# A test suite that passes says nothing on its own: it may be checking that the
# kernel accepts what it should, while never checking that it rejects what it
# must. Breaking a check on purpose is how that is measured. If a mutation
# survives, some rule of the proof system is going untested (AGENTS.md 24).
#
# No mutation touches the checkout. Each one is applied to a copy, built, tested
# and thrown away. Build failures and timeouts are errors, not kills: only a
# genuine test failure counts as catching a mutation.
#
# Usage: scripts/test-mutations.sh [--only <name>]... [--jobs <n>] [--list]
#                                   [--reuse <run directory>] [--check-anchors] [--coq-replay | --proof-system]
# --proof-system selects all native kernel mutations (including multiline
# replacements) and requires each one to be caught, without exemptions.
#
# --only selects entries; the control run before them then runs only the tests
# they name, rather than the whole suite.
# --coq-replay selects the optional extracted checker instead of the native
# compiler. The ordinary anchor check covers both without requiring Coq.
#
# --check-anchors only checks that every selected entry has its five fields and
# that its anchor occurs exactly once in its file, and builds nothing. CTest runs
# it (ci_mutation_anchors), so an anchor that stops matching fails the ordinary
# suite, not only the next mutation run.
#
# --reuse builds in the copy an earlier run left, brought up to date with the
# checkout, rather than in a new one: the build is incremental, and no second
# copy is written. A file the copy holds that the checkout no longer does is
# refused, since the copy would then not be the checkout.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
root=$(pwd)

# Each mutation is: name | file | before | after | ctest regex
#
# 'before' is an exact source string, matched once. Anything a mutation cannot
# find is reported before any building starts, because an anchor that no longer
# matches means that check is silently untested.
#
# A tab separates the fields, so the source strings may contain anything else.
mutations=$(cat <<'MUTATIONS'
reflexivity-equality	kernel/src/check.cpp	!(*lhs == *rhs)	false && (!(*lhs == *rhs))	^kernel_
family-open-retain	kernel/derived/family.cpp	scope == Scope::OpenMember && deferred.any()	scope == Scope::OpenMember && deferred.none()	^kernel_definitions_test$
family-open-convert	kernel/derived/family.cpp	node.op == PrimOp::Convert	node.op == PrimOp::Not	^kernel_definitions_test$
family-checked-scope	kernel/derived/family.cpp	scope != Scope::Checked && actual.error()	scope != Scope::OpenDomain && actual.error()	^kernel_definitions_test$
family-open-domain	kernel/derived/family.cpp	result.domain = std::move(*condition);	result.domain = Proposition::falsity();	^kernel_definitions_test$
family-cumulative-work	kernel/derived/family.cpp	auto work = std::size_t{1} << 23;	auto work = std::size_t{1} << 26;	^kernel_definitions_test$
family-type-payload	kernel/derived/structure.hpp	debit(value->identity.size(), remaining)	debit(0, remaining)	^kernel_definitions_test$
recursion-row-budget	kernel/derived/recursion.cpp	remaining / (count + 2)	remaining / 2	^kernel_definitions_test$
family-index-arity	kernel/derived/family.cpp	indices.size() != parameters.size() - 1	false	^kernel_definitions_test$
family-arity-limit	kernel/derived/family.cpp	constexpr std::size_t kMaxParameters = 33;	constexpr std::size_t kMaxParameters = 34;	^kernel_definitions_test$
family-member-arity	kernel/derived/family.cpp	arguments.size() != parameters.size()	false	^kernel_definitions_test$
family-index-type	kernel/derived/family.cpp	if (*actual != parameters[i])	if (false && *actual != parameters[i])	^kernel_definitions_test$
family-declaration-scope	kernel/derived/family.cpp	identity, {}); !formed)	identity, {}); false && !formed)	^kernel_definitions_test$
family-binder-depth	kernel/derived/family.cpp	instance = instantiate(instance, argument, depth);	instance = instantiate(instance, argument, depth == 0 ? 0 : depth - 1);	^kernel_definitions_test$
family-output-budget	kernel/derived/family.cpp	remaining = kMaxNodes / nodes;	remaining = kMaxNodes / (nodes > 0 ? 1U : 2U);	^kernel_definitions_test$
family-depth	kernel/derived/family.cpp	constexpr unsigned kMaxDepth = 256;	constexpr unsigned kMaxDepth = 512;	^kernel_definitions_test$
recursion-rank-limit	kernel/derived/recursion.cpp	rank > kMaxExpandedRank	rank > kMaxExpandedRank + 1	^kernel_definitions_test$
recursion-id-space	kernel/derived/recursion.cpp	first.value > std::numeric_limits<std::uint32_t>::max() - count - 1	first.value > std::numeric_limits<std::uint32_t>::max() - count	^kernel_definitions_test$
recursion-arity	kernel/derived/recursion.cpp	definition.parameters.size() > 32	definition.parameters.size() > 33	^kernel_definitions_test$
recursion-step-rank	kernel/derived/recursion.cpp	Term::literal(kMathInteger, k)	Term::literal(kMathInteger, count)	^kernel_definitions_test$
recursion-predecessor	kernel/derived/recursion.cpp	Term::call(previous, inputs)	Term::call(DefId{first.value + 1}, inputs)	^kernel_definitions_test$
recursion-commit	kernel/derived/recursion.cpp	context = std::move(next);	(void)next;	^kernel_definitions_test$
recursion-natural	kernel/derived/recursion.cpp	if (rank < 0 || rank > kMaxExpandedRank)	if (rank < 0) { rank = 0; } if (rank > kMaxExpandedRank)	^kernel_definitions_test$
forall-binder-match	kernel/src/check.cpp	!(introduction->binder == quantified->binder)	false && (!(introduction->binder == quantified->binder))	^kernel_
implication-premise-match	kernel/src/check.cpp	!(*introduction->premise == *implication->premise)	false && (!(*introduction->premise == *implication->premise))	^kernel_
hypothesis-proposition	kernel/src/check.cpp	!(available == proposition)	false && (!(available == proposition))	^kernel_
forall-result	kernel/src/check.cpp	!(instantiated == proposition)	false && (!(instantiated == proposition))	^kernel_
implication-result	kernel/src/check.cpp	!(*implication->conclusion == proposition)	false && (!(*implication->conclusion == proposition))	^kernel_
transport-result	kernel/src/check.cpp	!(result == proposition)	false && (!(result == proposition))	^kernel_
conditional-motive	kernel/src/check.cpp	!(instantiate(*branch->motive, selected) == proposition)	false && (!(instantiate(*branch->motive, selected) == proposition))	^kernel_
arithmetic-certificate	kernel/src/check.cpp	!refuted	false && (!refuted)	^kernel_arithmetic_test$
certificate-coefficient-add	kernel/src/certificate.cpp	if (!add(value, scaled)) {	if (!add(value, scaled) && false) {	^kernel_arithmetic_test$
hypothesis-scope	kernel/src/check.cpp	if (assumed->index.value >= assumptions.size()) {	if (assumed->index.value >= assumptions.size()) { return {};	^kernel_
substitution-capture	kernel/src/substitution.cpp	return shift(argument, depth, 0);	return argument;	^kernel_
hypothesis-binder-shift	kernel/src/check.cpp	static_cast<std::uint32_t>(locals.size() - assumption.binders)	0u	^kernel_
verdict-goal-identity	compiler/obligations/src/status.cpp	!(acceptance.proposition() == relative_to(premises, obligation.goal))	false && (!(acceptance.proposition() == relative_to(premises, obligation.goal)))	^unit_verdict_test$
verdict-authority-trusted-as-proven	compiler/obligations/src/status.cpp	if (obligation.trusted)	if (false)	^unit_verdict_test$
verdict-authority-refusal-as-proven	compiler/obligations/src/status.cpp	if (obligation.refusal)	if (false)	^unit_verdict_test$
verdict-authority-explicit	compiler/obligations/src/status.cpp	!declaration.trusted ||	false ||	^unit_verdict_test$
verdict-authority-origin	compiler/obligations/src/status.cpp	declaration.origin != Origin::LawProposition ||	false ||	^unit_verdict_test$
verdict-authority-named	compiler/obligations/src/status.cpp	declaration.subject.empty() ||	false ||	^unit_verdict_test$
verdict-authority-identified	compiler/obligations/src/status.cpp	return declaration.law;	return declaration.law.value_or(vir::LawId{0});	^unit_verdict_test$
verdict-authority-proof	compiler/obligations/src/status.cpp	declaration.proof ||	false ||	^unit_verdict_test$
verdict-authority-owner	compiler/obligations/src/status.cpp	declaration.written_in ||	false ||	^unit_verdict_test$
verdict-authority-evidence	compiler/obligations/src/status.cpp	declaration.evidence ||	false ||	^unit_verdict_test$
verdict-authority-refusal	compiler/obligations/src/status.cpp	declaration.refusal ||	false ||	^unit_verdict_test$
verdict-authority-premises	compiler/obligations/src/status.cpp	!declaration.assumptions.empty() ||	false ||	^unit_verdict_test$
verdict-authority-uses	compiler/obligations/src/status.cpp	!declaration.uses.empty())	false)	^unit_verdict_test$
verdict-authority-validated	compiler/obligations/src/status.cpp	if (!explicit_assumption(declaration))	if (false)	^unit_verdict_test$
verdict-authority-automation	compiler/automation/src/evidence.cpp	if (!verdict.is_trusted()) {	if (false) {	^unit_evidence_authority_test$
verdict-authority-closure	compiler/obligations/src/trust.cpp	const auto law = explicit_assumption(obligation);	const auto law = obligation.law;	^unit_trust_closure_test$
verdict-authority-inventory	compiler/driver/src/evidence_io.cpp	const auto law = obligations::explicit_assumption(obligation);	const auto law = obligation.law;	^unit_evidence_authority_test$
conjunction-side-identity	kernel/src/check.cpp	!(side == proposition)	false && (!(side == proposition))	^kernel_
conjunction-shape	kernel/src/check.cpp	const auto* conjunction = std::get_if<And>(&taken->conjunction->node);	const auto* conjunction = std::get_if<And>(&taken->conjunction->node); if (conjunction == nullptr) { return {}; }	^kernel_
disjunction-shape	kernel/src/check.cpp	const auto* disjunction = std::get_if<Or>(&cases->disjunction->node);	const auto* disjunction = std::get_if<Or>(&cases->disjunction->node); if (disjunction == nullptr) { return {}; }	^kernel_
existential-introduction-goal	kernel/src/check.cpp	!(existential == proposition)	false && (!(existential == proposition))	^kernel_
existential-witness-type	kernel/src/check.cpp	!(*witness == introduction->binder)	false && (!(*witness == introduction->binder))	^kernel_
existential-witness-instance	kernel/src/check.cpp	instantiate(*introduction->body, introduction->witness)	*introduction->body	^kernel_
existential-elimination-shape	kernel/src/check.cpp	const auto* existential = std::get_if<Exists>(&opening->existential->node);	const auto* existential = std::get_if<Exists>(&opening->existential->node); if (existential == nullptr) { return {}; }	^kernel_
existential-elimination-evidence	kernel/src/check.cpp	*opening->existential, *opening->evidence, limits, depth + 1);	*opening->existential, *opening->evidence, limits, depth + 1); false &&	^kernel_
existential-premise-lift	kernel/src/proof.cpp	shift(goal, 1, 0)	goal	^kernel_
existential-goal-refused	kernel/src/check.cpp	if (std::holds_alternative<Exists>(proposition.node)) {	if (std::holds_alternative<Exists>(proposition.node)) { return {};	^kernel_
existential-binder-supported	kernel/src/check.cpp	if (!is_supported(existential->binder)) {	if (false && !is_supported(existential->binder)) {	^kernel_
integers-signed-only	kernel/src/types.cpp	return type == kMathInteger;	return type.width == 0;	^(kernel_|unit_evidence_test$)
integers-literal-magnitude	kernel/src/types.cpp	return value >= -kUnboundedMagnitude && value <= kUnboundedMagnitude;	return true;	^kernel_
integers-representability-ill-typed	kernel/src/context.cpp	if (is_representability(node.op) && is_unbounded(node.type)) {	if (false && is_representability(node.op) && is_unbounded(node.type)) {	^kernel_
integers-sum-magnitude	kernel/src/arithmetic.cpp	if (__builtin_add_overflow(lhs, rhs, &sum) || !is_representable(type, sum)) {	if (false) {	^kernel_
integers-product-magnitude	kernel/src/arithmetic.cpp	if (__builtin_mul_overflow(lhs, rhs, &product) || !is_representable(type, product)) {	if (false) {	^kernel_
integers-no-least-value	kernel/src/arithmetic.cpp	if (is_machine(type) && right != nullptr && value(*right) == lowest(type)) {	if (right != nullptr && value(*right) == lowest(type)) {	^kernel_
integers-no-greatest-value	kernel/src/arithmetic.cpp	if (is_machine(type) && left != nullptr && value(*left) == highest(type)) {	if (left != nullptr && value(*left) == highest(type)) {	^kernel_
integers-sum-exact	kernel/src/linear.cpp	} else if (is_unbounded(type)) {	} else if (false && is_unbounded(type)) {	^kernel_
integers-unbounded	kernel/src/linear.cpp	if (!is_machine(type)) {	if (false) {	^kernel_
integers-conversion-out-wraps	kernel/src/linear.cpp	if (is_unbounded(from)) {	if (false && is_unbounded(from)) {	^kernel_
domains-runtime-refused	compiler/frontend/src/domains.cpp	if (proof_only != projection.proof_only.begin() && std::prev(proof_only)->end() > offset) {	if (proof_only != projection.proof_only.begin() && std::prev(proof_only)->end() > 0) {	^(e2e|negative)_integer_domains$
natural-induction-binder	kernel/src/proof.cpp	strip_natural_guard(*all->body, index + 1)	strip_natural_guard(*all->body, index)	^kernel_induction_test$
natural-induction-guard	kernel/src/proof.cpp	return strip_natural_guard(body, 0);	return strip_natural_guard(body, 0).value_or(body);	^kernel_induction_test$
lookup-exact-key	kernel/src/context.cpp	if (*index != lookup->projections[0])	if (false && *index != lookup->projections[0])	^kernel_value_model_test$
collection-support-owed	compiler/obligations/src/contracts_membership.cpp	if (sequence || !math_collections::finite_key_domain((*signature)[0])) {	if (false) {	^unit_collection_membership_test$
collection-support-present	compiler/obligations/src/math_collections.hpp	k::Proposition::conjunction(std::move(covers), std::move(exact))	k::Proposition::conjunction(covers, covers)	^unit_collection_membership_test$
collection-support-covers	compiler/obligations/src/math_collections.hpp	k::Proposition::conjunction(std::move(covers), std::move(exact))	k::Proposition::conjunction(exact, exact)	^unit_collection_membership_test$
collection-key-agreement	compiler/obligations/src/math_collections.hpp	!same_verification_type((*mask)[0], (*selected)[0])	false	^unit_collection_membership_test$
collection-sequence-key	compiler/obligations/src/math_collections.hpp	!natural(channels[0]) || !natural((*selected)[0]) ||	!natural(channels[0]) ||	^unit_collection_membership_test$
collection-member-validity	compiler/obligations/src/contracts_membership.cpp	members = conjoined(std::move(members), std::move(*value_member));	members = std::move(*value_member);	^unit_collection_membership_test$
domains-natural-membership	compiler/obligations/src/contracts_membership.cpp	if (type.is_domain() && !type.integer_type().is_signed) {	if (false) {	^(e2e|negative)_integer_domains$
domains-natural-subtraction	compiler/obligations/src/definedness.cpp	if (binary->op == vir::BinaryOp::Sub && is_natural(expression.type)) {	if (false) {	^(e2e|negative)_integer_domains$
domains-natural-conversion	compiler/obligations/src/definedness.cpp	if (conversion->operands.size() == 1 && is_natural(expression.type) &&	if (false &&	^(e2e|negative)_integer_domains$
domains-natural-literal	clang/src/domains.cpp	if (natural && negative && literal->value != 0)	if (false)	^(e2e|negative)_integer_domains$
domains-exact-arithmetic	compiler/obligations/src/definedness.cpp	return type.is_integer() && type.integer_type().is_signed && !type.is_domain();	return type.is_integer() && type.integer_type().is_signed;	^(e2e|negative)_integer_domains$
domains-no-implicit-conversion	clang/src/domains.cpp	} else if (auto literal = domain_literal(argument, *natural)) {	} else if (!domain_literal(argument, *natural)) { operands.push_back(build_expression(argument, signature, locals, depth + 1)); } else if (auto literal = domain_literal(argument, *natural)) {	^(e2e|negative)_integer_domains$
domains-explicit-unsigned-sign	clang/src/domains.cpp	const Type source = convert_type(clang_getCursorType(operand));	if (auto literal = domain_literal(operand, natural)) return std::move(*literal); const Type source = convert_type(clang_getCursorType(operand));	^negative_integer_domains_adversarial$
domains-wide-sign	clang/src/domains.cpp	negative = !negative;	negative = false;	^negative_integer_domains_adversarial$
domains-wide-magnitude	clang/src/domains.cpp	if (literal->value >= 0) {	if (literal->value >= 0 || !negative) {	^negative_integer_domains_adversarial$
domains-literal-key	clang/src/domains.cpp	domain_literal(argument, !key_type.is_signed)	domain_literal(argument, false)	^negative_integer_domains_adversarial$
domains-literal-minus	clang/src/domains.cpp	negated.node = Minus{{std::move(result)}};	negated.node = std::move(result.node);	^e2e_integer_domains$
spend-dependency-proven	compiler/automation/src/composition.cpp	dependency.has_value() && !proven_.contains(*dependency)	false && (dependency.has_value() && !proven_.contains(*dependency))	^unit_contracts_test$
erasure-span-blank	compiler/erasure/src/erase.cpp	spans_erased = false; // proof-only text left in the program	(void)spans_erased;	^unit_projection_test$
erasure-modifier-span	compiler/erasure/src/erase.cpp	remaining_.front().span != span ||	(static_cast<void>(span), false) ||	^unit_projection_test$
erasure-word-spelling	compiler/erasure/src/erase.cpp	!remaining_.front().is_identifier(spelling)	(false && !remaining_.front().is_identifier(spelling))	^unit_projection_test$
erasure-balanced-expression	compiler/erasure/src/erase.cpp	return token.span.offset - contents.offset == contents.length;	return true;	^unit_projection_test$
erasure-pure-word	compiler/erasure/src/erase.cpp	!modifier(marker.keyword, "pure")	(false && !modifier(marker.keyword, "pure"))	^unit_projection_test$
erasure-unsafe-function-word	compiler/erasure/src/erase.cpp	!modifier(function.keyword, "unsafe")	(false && !modifier(function.keyword, "unsafe"))	^unit_projection_test$
erasure-unsafe-block-word	compiler/erasure/src/erase.cpp	!modifier(block.keyword, "unsafe")	(false && !modifier(block.keyword, "unsafe"))	^unit_projection_test$
erasure-verified-word	compiler/erasure/src/erase.cpp	!modifier(function.keyword, "verified")	(false && !modifier(function.keyword, "verified"))	^unit_projection_test$
erasure-parameter-span	compiler/erasure/src/erase.cpp	!within(function.parameters, stream.text().size())	(false && !within(function.parameters, stream.text().size()))	^unit_projection_test$
erasure-result-span	compiler/erasure/src/erase.cpp	!within(function.trailing_return, stream.text().size())	(false && !within(function.trailing_return, stream.text().size()))	^unit_projection_test$
erasure-contract-end	compiler/erasure/src/erase.cpp	!cursor.at(function.clause_region.end())	(false && !cursor.at(function.clause_region.end()))	^unit_projection_test$
erasure-invariant-expression	compiler/erasure/src/erase.cpp	!cursor.clause(invariant)	(static_cast<void>(cursor.clause(invariant)), false)	^unit_projection_test$
erasure-loop-end	compiler/erasure/src/erase.cpp	!cursor.at(loop.clause_region.end())	(false && !cursor.at(loop.clause_region.end()))	^unit_projection_test$
erasure-ghost-end	compiler/erasure/src/erase.cpp	!cursor.ends_statement(ghost.erased.end(), false)	(false && !cursor.ends_statement(ghost.erased.end(), false))	^unit_projection_test$
erasure-claim-end	compiler/erasure/src/erase.cpp	!cursor.ends_statement(claim.erased.end(), true)	(false && !cursor.ends_statement(claim.erased.end(), true))	^unit_projection_test$
erasure-law-end	compiler/erasure/src/erase.cpp	!cursor.ends_law(law.range.span.end())	(false && !cursor.ends_law(law.range.span.end()))	^unit_projection_test$
erasure-proof-body	compiler/erasure/src/erase.cpp	!cursor.body(proof.body)	(false && !cursor.body(proof.body))	^unit_projection_test$
erasure-proof-end	compiler/erasure/src/erase.cpp	proof.body.end() != proof.range.span.end()	(false && proof.body.end() != proof.range.span.end())	^unit_projection_test$
erasure-lowering-canonical	compiler/erasure/src/erase.cpp	runtime.substr(runtime_offset, lowering.expected.size()) != lowering.expected	(false && (runtime.substr(runtime_offset, lowering.expected.size()) != lowering.expected))	^unit_projection_test$
law-formal-namespace-hidden	compiler/frontend/src/projection_scopes.cpp	std::string text = "\nnamespace " + name_of(path) + " {";	std::string text = "\ninline namespace " + name_of(path) + " {";	^negative_erasure$
proof-instantiation-refused	clang/src/bridge.cpp	if (!result.has_errors) {	if (false && !result.has_errors) {	^negative_proof_instantiation$
proof-instantiation-ghost	compiler/frontend/src/projection.cpp	if (begin < end) {	if (false && begin < end) {	^(unit_projection_test|negative_proof_instantiation)$
proof-instantiation-later-definition	clang/src/proof_instantiation.cpp	if (at && use < *at)	if (false && at && use < *at)	^negative_proof_instantiation$
proof-instantiation-concept-lookup	clang/src/proof_instantiation.cpp	if (in_concept)	if (false && in_concept)	^negative_proof_instantiation$
proof-instantiation-library-later	clang/src/proof_instantiation.cpp	if (found.position > use) {	if (false && found.position > use) {	^negative_proof_instantiation$
proof-instantiation-library-earlier	clang/src/proof_instantiation.cpp	if (found.position > use) {	if (true || found.position > use) {	^negative_proof_instantiation$
proof-instantiation-library-named	clang/src/proof_instantiation.cpp	if (kind == CXCursor_TemplateRef && looks_up(clang_getCursorReferenced(cursor), 0))	if (false && kind == CXCursor_TemplateRef && looks_up(clang_getCursorReferenced(cursor), 0))	^negative_proof_instantiation$
proof-instantiation-library-alias	clang/src/proof_instantiation.cpp	handed_to_library(clang_getCursorType(clang_getCursorReferenced(cursor)), 0, seen), *at));	std::optional<CXCursor>{}, *at));	^negative_proof_instantiation$
proof-instantiation-library-call	clang/src/proof_instantiation.cpp	check_library_reference(cursor, named, *at);	static_cast<void>(named);	^negative_proof_instantiation$
proof-instantiation-library-using	clang/src/proof_instantiation.cpp	if (const std::string name = spelling(cursor); library_lookup_name(name))	if (const std::string name = spelling(cursor); false && library_lookup_name(name))	^negative_proof_instantiation$
proof-instantiation-library-first-declaration	clang/src/proof_instantiation.cpp	found_.try_emplace(key, Found{at.value_or(std::string::npos), function});	found_.insert_or_assign(key, Found{at.value_or(std::string::npos), function});	^negative_proof_instantiation$
proof-instantiation-library-modeled	clang/src/proof_instantiation.cpp	return !modeled_template(declaration);	return !modeled_template(declaration) || true;	^negative_proof_instantiation$
proof-instantiation-library-member	clang/src/proof_instantiation.cpp	if (is_record(kind_of(scope)) && declared_with_class(referenced) &&	if (false && is_record(kind_of(scope)) && declared_with_class(referenced) &&	^negative_proof_instantiation$
proof-instantiation-library-computed	clang/src/proof_instantiation.cpp	if (kind == CXCursor_FieldDecl)	if (kind == CXCursor_FieldDecl || kind == CXCursor_CXXMethod)	^negative_proof_instantiation$
proof-instantiation-library-held	clang/src/proof_instantiation.cpp	return looks_up_[key] = search.found;	return looks_up_[key] = false;	^negative_proof_instantiation$
proof-instantiation-library-operators	clang/src/proof_instantiation_cursors.cpp	return is_operator_name(name) || name.starts_with('_') || name.contains("__") || std::ranges::contains(named, name);	return name.starts_with('_') || name.contains("__") || std::ranges::contains(named, name);	^negative_proof_instantiation$
proof-instantiation-library-names	clang/src/proof_instantiation_cursors.cpp	return is_operator_name(name) || name.starts_with('_') || name.contains("__") || std::ranges::contains(named, name);	return is_operator_name(name) || name.starts_with('_') || name.contains("__") || (std::ranges::contains(named, name) && false);	^negative_proof_instantiation$
erasure-generated-context	compiler/frontend/src/projection.cpp	check_projected_context(stream, edit.span, projector.projection);	(void)edit;	^e2e_erasure_positions$
erasure-rewritten-signature	compiler/frontend/src/projection.cpp	if (changed != projector.projection.runtime_lowerings.end() && changed->span.offset < function.body_open)	if (false && changed != projector.projection.runtime_lowerings.end() && changed->span.offset < function.body_open)	^e2e_erasure_positions$
proof-instantiation-defined-probes	compiler/analysis/src/analyze.cpp	syntax.verified_functions[contract.function_index].body_open == 0)	false)	^negative_proof_instantiation$
proof-instantiation-inert	clang/src/proof_instantiation_hazards.cpp	result = !states_constraint(definition) && std::ranges::all_of(children_of(definition), inert_member);	result = !states_constraint(definition) && (std::ranges::all_of(children_of(definition), inert_member) || true);	^negative_proof_instantiation$
proof-instantiation-deduction-guide	clang/src/proof_instantiation_hazards.cpp	return functions_.contains("<deduction guide for " + spelling(declaration) + ">");	return false && functions_.contains("<deduction guide for " + spelling(declaration) + ">");	^negative_proof_instantiation$
proof-instantiation-alias	clang/src/proof_instantiation_cursors.cpp	return !states_constraint(declaration) && std::ranges::all_of(children_of(declaration), inert_alias_member);	return !states_constraint(declaration) && (std::ranges::all_of(children_of(declaration), inert_alias_member) || true);	^negative_proof_instantiation$
proof-instantiation-candidates	clang/src/proof_instantiation.cpp	if (kind_of(function) == CXCursor_FunctionTemplate) {	if (false && kind_of(function) == CXCursor_FunctionTemplate) {	^negative_proof_instantiation$
proof-instantiation-operators	clang/src/proof_instantiation.cpp	report(expression, namespace_candidates(is_operator_name));	(void)expression;	^negative_proof_instantiation$
proof-instantiation-standard-arguments	clang/src/proof_instantiation_hazards.cpp	if (argument.kind != CXType_Invalid) {	if (false && argument.kind != CXType_Invalid) {	^negative_proof_instantiation$
proof-instantiation-specializations	clang/src/proof_instantiation.cpp	checker.walk_specialization(specialization);	(void)specialization;	^negative_proof_instantiation$
proof-instantiation-restated-parameters	clang/src/proof_instantiation.cpp	if (defined || passing == CXType_LValueReference || passing == CXType_RValueReference) {	if (true || defined || passing == CXType_LValueReference || passing == CXType_RValueReference) {	^negative_proof_instantiation$
proof-instantiation-variable-template	clang/src/proof_instantiation_hazards.cpp	if (templated) {	if (false && templated) {	^negative_proof_instantiation$
proof-instantiation-completed-taken	clang/src/proof_instantiation_hazards.cpp	if (const std::optional<CXType> completed = completed_specialization(member)) {	if (const std::optional<CXType> completed = std::optional<CXType>{}) {	^negative_proof_instantiation$
proof-instantiation-completed-arguments	clang/src/proof_instantiation_hazards.cpp	std::optional<Hazard> hazard = through(arguments_hazard(*completed, depth + 1), held);	std::optional<Hazard> hazard;	^negative_proof_instantiation$
proof-instantiation-completed-fields	clang/src/proof_instantiation_hazards.cpp	hazard = fields_hazard(*completed, held, depth + 1);	hazard = std::nullopt;	^negative_proof_instantiation$
proof-instantiation-completed-specialized	clang/src/proof_instantiation_hazards.cpp	if (is_null(pattern)) {	if (false && is_null(pattern)) {	^negative_proof_instantiation$
proof-instantiation-completed-written	clang/src/proof_instantiation_hazards.cpp	if (clang_equalLocations(clang_getCursorLocation(declaration), clang_getCursorLocation(pattern)) == 0) {	if (false) {	^negative_proof_instantiation$
proof-instantiation-completed-literal	clang/src/proof_instantiation_cursors.cpp	literal(child, 0);	true;	^negative_proof_instantiation$
proof-instantiation-completed-virtual	clang/src/proof_instantiation_cursors.cpp	return clang_CXXMethod_isVirtual(member) == 0 && spelling(member) != "operator=";	return spelling(member) != "operator=";	^negative_proof_instantiation$
proof-instantiation-completed-assignment	clang/src/proof_instantiation_cursors.cpp	return clang_CXXMethod_isVirtual(member) == 0 && spelling(member) != "operator=";	return clang_CXXMethod_isVirtual(member) == 0;	^negative_proof_instantiation$
proof-instantiation-completed-friend	clang/src/proof_instantiation_cursors.cpp	return kind_of(declaration) == CXCursor_FunctionDecl;	return !is_null(declaration);	^negative_proof_instantiation$
proof-instantiation-completed-otherwise-inert	clang/src/proof_instantiation_cursors.cpp	return inert_member(member);	return true;	^negative_proof_instantiation$
let-evidence-cannot-name-itself	compiler/elaboration/src/elaborate_statements.cpp	cited_evidence = resolve(cited);	{ assumed.push_back(statement.reference); assumed_statements.emplace_back(); assumed_at.push_back(statement.reference_location); cited_evidence = resolve(cited); assumed.pop_back(); assumed_statements.pop_back(); assumed_at.pop_back(); }	^negative_proof_let$
let-evidence-states-the-fact	compiler/obligations/src/generate_proofs.cpp	if (instantiated->proposition == *written) {	if (true) {	^negative_proof_let$
let-body-ends-with-the-fact	compiler/obligations/src/generate_proofs.cpp	if (nested.cursor != let.body.size()) {	if (false) {	^negative_proof_let$
let-names-the-fact	compiler/obligations/src/generate_proofs.cpp	body.assumptions.emplace_back(position, *written);	(void)position;	^(e2e|negative)_proof_let$
let-restates-the-goal	compiler/obligations/src/generate_proofs.cpp	kernel::Proposition used = kernel::Proposition::implication(*written, *inner);	kernel::Proposition used = kernel::Proposition::implication(*written, *written);	^e2e_proof_let$
exact-establishes-each-premise	compiler/obligations/src/generate_exact.cpp	if (!states(instantiated->proposition) &&	if (false &&	^negative_exact_premises$
exact-premises-from-scope	compiler/obligations/src/generate_exact.cpp	standing_assumptions(body), body.automation, inner, &unproven)	std::vector<Standing>{}, body.automation, inner, &unproven)	^e2e_exact_premises$
cases-case-premise-stands	compiler/obligations/src/generate_cases.cpp	holds.assumptions.emplace_back(kUnnamed, positive);	(void)positive;	^(e2e_enum_cases|e2e_structural_cases|e2e_omitted_case)$
cases-goal-shifted-past-the-hole	compiler/obligations/src/generate_cases.cpp	kernel::Term::literal(kernel::kBoolean, 1), kernel::shift(*inner, 1),	kernel::Term::literal(kernel::kBoolean, 1), *inner,	^(e2e_enum_cases|e2e_structural_cases|e2e_omitted_case)$
contradiction-names-its-evidence	compiler/obligations/src/contradiction.cpp	facts.push_back(std::move(named));	(void)named;	^(e2e_contradiction|e2e_omitted_case|unit_contradiction_test)$
contradiction-scope	compiler/obligations/src/contradiction.cpp	if (!facts.empty() && automation && *automation) {	if (false && !facts.empty() && automation && *automation) {	^e2e_contradiction$
contradiction-runtime-scope	compiler/obligations/src/generate_cases.cpp	local_types, &automation);	local_types, nullptr);	^e2e_contradiction$
contradiction-proof-scope	compiler/obligations/src/generate_detail.hpp	body.binders, body.automation);	body.binders, nullptr);	^e2e_contradiction$
apply-discharges-each-premise	compiler/obligations/src/generate_proofs.cpp	discharged = prove(body, premise, engine);	discharged = prove(body, premise, engine); if (discharged) { discharged = kernel::ProofTerm::reflexivity(); }	^(e2e_conditional_proof|e2e_instantiated_proof)$
application-project-left	compiler/obligations/src/generate_inference.cpp	descend(ApplicationStep::Left, *pair->left) ||	false ||	^e2e_disjunction$
application-project-right	compiler/obligations/src/generate_inference.cpp	|| descend(ApplicationStep::Right, *pair->right);	|| false;	^e2e_disjunction$
application-selected-side	compiler/obligations/src/generate_proofs.cpp	inferred.steps[index] == ApplicationStep::Right	inferred.steps[index] != ApplicationStep::Right	^e2e_disjunction$
application-inferred-conclusion	compiler/obligations/src/generate_inference.cpp	inferred.steps[step++] == ApplicationStep::Left	inferred.steps[step++] != ApplicationStep::Left	^e2e_disjunction$
instantiation-substitutes-the-argument	compiler/obligations/src/generate_evidence.cpp	auto eliminated = kernel::instantiate(*quantified.body, argument);	auto eliminated = *quantified.body;	^(e2e_instantiated_proof|e2e_conditional_proof)$
specialize-guard	compiler/obligations/src/generate_evidence.cpp	if (++premises > 32)	if (++premises > 0)	^e2e_applied_proofs$
specialize-order	compiler/obligations/src/generate_evidence.cpp	auto premise = kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{--index});	auto premise = kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{index--});	^e2e_applied_proofs$
specialize-path	compiler/obligations/src/generate_cases.cpp	const auto* quantified = next_quantifier(named);	const auto* quantified = std::get_if<kernel::Forall>(&named.node);	^e2e_applied_proofs$
specialize-parameter	compiler/elaboration/src/elaborate_statements.cpp	implication && implication->operands.size() == 2) {	false && implication && implication->operands.size() == 2) {	^e2e_applied_proofs$
specialize-tail	compiler/obligations/src/generate_cases.cpp	if (target && matches(*tail))	if (false && target && matches(*tail))	^e2e_applied_proofs$
specialize-compound	compiler/obligations/src/generate_cases.cpp	return target ? convertible(context, stated, *target)	return target ? false	^e2e_applied_proofs$
convert-shifts-the-goal-side	compiler/obligations/src/generate_evidence.cpp	kernel::Proposition::equality(to.type, hole, kernel::shift(to.rhs, 1)),	kernel::Proposition::equality(to.type, hole, to.rhs),	^(e2e_written_proof|e2e_conditional_proof)$
convert-keeps-the-premise-side	compiler/obligations/src/generate_evidence.cpp	kernel::Proposition::equality(to.type, kernel::shift(from.lhs, 1), hole),	kernel::Proposition::equality(to.type, from.lhs, hole),	^e2e_written_proof$
symmetry-shifts-the-kept-side	compiler/obligations/src/status.cpp	kernel::Proposition::equality(equality->type, kernel::shift(equality->rhs, 1),	kernel::Proposition::equality(equality->type, equality->rhs,	^unit_automation_compositions_test$
definitional-takes-the-side-it-names	compiler/obligations/src/status.cpp	const kernel::Proposition& side = prefer_right ? *disjunction->right : *disjunction->left;	const kernel::Proposition& side = prefer_right ? *disjunction->left : *disjunction->right;	^unit_automation_compositions_test$
rewrite-context-restates-the-goal-beneath-the-hole	compiler/obligations/src/generate_evidence.cpp	abstract_occurrences(kernel::shift(goal, 1), kernel::shift(target, 1), 0, found);	abstract_occurrences(goal, kernel::shift(target, 1), 0, found);	^unit_automation_compositions_test$
linkage-transports-the-named-value	compiler/automation/src/composition.cpp	function.result, function.named_value, function.returned_value, function.postcondition,	function.result, function.returned_value, function.named_value, function.postcondition,	^unit_contracts_test$
automation-cases-goal-shifted-past-the-hole	compiler/automation/src/disjunctions.cpp	k::Term::literal(k::kBoolean, 0), k::shift(goal, 1),	k::Term::literal(k::kBoolean, 0), goal,	^(unit_automation_compositions_test|unit_arithmetic_test)$
premise-selection-goal-shifted-past-the-hole	compiler/automation/src/arithmetic.cpp	k::Proposition::implication(*stated, k::shift(goal, 1)), std::move(*when_true), std::move(*when_false));	k::Proposition::implication(*stated, goal), std::move(*when_true), std::move(*when_false));	^(unit_automation_compositions_test|e2e_conditions)$
trusted-closure-outermost-first	compiler/obligations/src/generate_written_proofs.cpp	for (const TrustedPremise& premise : std::views::reverse(assumptions)) {	for (const TrustedPremise& premise : assumptions) {	^e2e_trust_closure$
trusted-dependency-discharged-at-its-hypothesis	compiler/obligations/src/law_evidence.cpp	kernel::ProofTerm::hypothesis(*index));	kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{0}));	^e2e_trust_closure$
omitted-case-closed-over-its-binders	compiler/obligations/src/generate_cases.cpp	: kernel::ProofTerm::forall_introduction(*introduced.binder, std::move(evidence));	: std::move(evidence);	^(e2e_omitted_case|e2e_trust_closure)$
loop-measure-domain	compiler/obligations/src/contracts_termination.cpp	specialize(defined_and(std::move(defined), lexicographically_below(next, here, types)), active.carried, values)	specialize(lexicographically_below(next, here, types), active.carried, values)	^negative_sequenced_calls$
lexicographic-earlier-falls-strictly	compiler/obligations/src/contracts_termination.cpp	compare(kernel::PrimOp::Less, index),	compare(kernel::PrimOp::LessEqual, index),	^negative_termination$
lexicographic-last-falls-strictly	compiler/obligations/src/contracts_termination.cpp	use == Ranking::Descent ? kernel::PrimOp::Less : kernel::PrimOp::LessEqual	use == Ranking::Descent ? kernel::PrimOp::LessEqual : kernel::PrimOp::LessEqual	^negative_termination$
override-measure-last	compiler/obligations/src/contracts_termination.cpp	use == Ranking::Descent ? kernel::PrimOp::Less : kernel::PrimOp::LessEqual	use == Ranking::Descent ? kernel::PrimOp::Less : kernel::PrimOp::GreaterEqual	^negative_virtual_functions$
bridge-refusal-category	compiler/driver/src/pipeline_diagnostics.cpp	return diagnostics::Category::UnsupportedSemantics;	return diagnostics::Category::CppSemantic;	^(negative_diagnostic_categories|negative_proof_instantiation|lsp_server_test)$
partial-contract-warned	compiler/driver/src/pipeline_diagnostics.cpp	warn_partial_contracts(program, module, outcome.counters.closure, engine);	(void)&warn_partial_contracts;	^(e2e_partial_correctness|e2e_erasure_directives|lsp_server_test)$
partial-warning-only-partial	compiler/driver/src/pipeline_diagnostics.cpp	if (claim.kind != obligations::ClaimKind::Contract || claim.total) {	if (claim.kind != obligations::ClaimKind::Contract) {	^e2e_partial_correctness$
partial-callees-recorded	compiler/obligations/src/contracts_termination.cpp	if (callee != index && !total[callee]) {	if (false && callee != index && !total[callee]) {	^(e2e_partial_correctness|e2e_cross_tu)$
partial-warning-not-for-refused	compiler/driver/src/pipeline_diagnostics.cpp	!function->contract->measures.empty()) {	false) {	^e2e_partial_correctness$
unending-loop-of-its-own	compiler/driver/src/pipeline_diagnostics.cpp	if (!contract.total && (!contract.unmeasured_loops.empty() || !explained)) {	if (!contract.total && !explained) {	^e2e_unending_loops$
unending-loop-unexplained	compiler/driver/src/pipeline_diagnostics.cpp	if (!contract.total && (!contract.unmeasured_loops.empty() || !explained)) {	if (!contract.total && (!contract.unmeasured_loops.empty() || (false && !explained))) {	^e2e_unending_loops$
unending-loop-not-an-unsafe-block	compiler/driver/src/pipeline_diagnostics.cpp	const bool explained = !contract.unsafe_regions.empty() || !contract.partial_callees.empty();	const bool explained = !contract.partial_callees.empty();	^e2e_unending_loops$
unending-loop-not-every-callee	compiler/driver/src/pipeline_diagnostics.cpp	const bool explained = !contract.unsafe_regions.empty() || !contract.partial_callees.empty();	const bool explained = !contract.unsafe_regions.empty();	^e2e_unending_loops$
unending-loop-of-a-callee	compiler/driver/src/pipeline_diagnostics.cpp	if (std::ranges::any_of(contracts[index].partial_callees,	if (false && std::ranges::any_of(contracts[index].partial_callees,	^e2e_unending_loops$
unending-loop-not-of-another-unit	compiler/driver/src/pipeline_diagnostics.cpp	return !contract.imported.has_value() && !contract.abstract && wanted(contract);	return !contract.abstract && wanted(contract);	^e2e_unending_loops$
unending-loop-not-of-an-abstract-function	compiler/driver/src/pipeline_diagnostics.cpp	return !contract.imported.has_value() && !contract.abstract && wanted(contract);	return !contract.imported.has_value() && wanted(contract);	^e2e_unending_loops$
unending-loop-of-a-refused-unit	compiler/driver/src/pipeline_diagnostics.cpp	if (found == nullptr || engine.has_errors()) {	if (found == nullptr) {	^negative_unending_loops$
unending-loop-in-a-module-interface	compiler/driver/src/pipeline_diagnostics.cpp	if (request.emit.module_interface) {	if (false && request.emit.module_interface) {	^negative_unending_loops$
unending-loop-compiled-here-alone	compiler/driver/src/pipeline_diagnostics.cpp	return function == nullptr || function->vague_linkage;	return true || function->vague_linkage;	^(e2e_unending_loops|negative_unending_loops)$
unending-loop-assumption-refused	compiler/driver/src/pipeline_diagnostics.cpp	if (const std::optional<std::string>& option = *assumed; option.has_value()) {	if (const std::optional<std::string>& option = *assumed; option.has_value() && option->empty()) {	^negative_unending_loops$
unending-loop-driver-without-an-answer	compiler/driver/src/pipeline_diagnostics.cpp	engine.report(taken_to_end(assumed.error(), *found, program.contracts, by_loop, module));	static_cast<void>(assumed.error());	^negative_unending_loops$
unending-loop-option-added	compiler/driver/src/arguments.cpp	if (std::ranges::any_of(replacements, [](const auto& unit) { return unit.second.loops_may_not_end; })) {	if (false && std::ranges::any_of(replacements, [](const auto& unit) { return unit.second.loops_may_not_end; })) {	^(e2e_unending_loops|e2e_erasure_equivalence)$
unending-loop-option-only-where-needed	compiler/driver/src/arguments.cpp	if (std::ranges::any_of(replacements, [](const auto& unit) { return unit.second.loops_may_not_end; })) {	if (true || std::ranges::any_of(replacements, [](const auto& unit) { return unit.second.loops_may_not_end; })) {	^e2e_unending_loops$
unending-loop-one-step-link	compiler/driver/src/one_step_link.cpp	replaced.emplace(alone.positional.front(), runtime->second);	replaced.emplace(alone.positional.front(), RuntimeProgram{runtime->second.path, false});	^e2e_unending_loops$
unending-loop-finite-option	compiler/driver/src/target.cpp	if (option == "-ffinite-loops")	if (false && option == "-ffinite-loops")	^negative_unending_loops$
unending-loop-forced-with-two-dashes	compiler/driver/src/target.cpp	name.remove_prefix(std::min(name.find_first_not_of('-'), name.size()));	name.remove_prefix(std::min<std::size_t>(1, name.size()));	^negative_unending_loops$
unending-loop-forced-attribute	compiler/driver/src/target.cpp	if (name.starts_with("force-attribute") || name.starts_with("forceattrs-csv-path"))	if (name.starts_with("forceattrs-csv-path"))	^negative_unending_loops$
unending-loop-forced-from-a-file	compiler/driver/src/target.cpp	if (name.starts_with("force-attribute") || name.starts_with("forceattrs-csv-path"))	if (name.starts_with("force-attribute"))	^negative_unending_loops$
taken-symbols-definitions	clang/src/symbol_refusals.cpp	if (known(verified, found.declaration)) {	if (true || known(verified, found.declaration)) {	^negative_taken_symbols$
taken-symbols-verified-declaration	clang/src/symbol_refusals.cpp	if (one.has_value() && !known(verified, function)) {	if (false && one.has_value() && !known(verified, function)) {	^negative_taken_symbols$
taken-symbols-labelled	clang/src/symbol_refusals.cpp	if (std::optional<std::string> label = label_of(declaration)) {	if (std::optional<std::string> label = label_of(declaration); false && label.has_value()) {	^negative_taken_symbols$
taken-symbols-used-static	clang/src/symbol_refusals.cpp	if (named_plainly(declaration)) {	if (false && named_plainly(declaration)) {	^negative_taken_symbols$
taken-symbols-used-static-declared-first	clang/src/symbol_refusals.cpp	return clang_isCursorDefinition(declaration) != 0 || clang_getCursorLinkage(declaration) == CXLinkage_Internal ||	return clang_isCursorDefinition(declaration) != 0 ||	^negative_taken_symbols$
taken-symbols-used-static-defined-apart	clang/src/symbol_refusals.cpp	CXCursor scope = clang_getCursorSemanticParent(clang_getCanonicalCursor(declaration));	CXCursor scope = clang_getCursorSemanticParent(declaration);	^negative_taken_symbols$
taken-symbols-unused-static	clang/src/symbol_refusals.cpp	return clang_getCursorKind(scope) == CXCursor_LinkageSpec && has_word(printed(declaration), "used");	return clang_getCursorKind(scope) == CXCursor_LinkageSpec && (has_word(printed(declaration), "used") || printed(declaration).contains("used"));	^e2e_own_symbols$
taken-symbols-variables	clang/src/symbol_refusals.cpp	if (owned.owner != SymbolOwner::Program && (function || owned.owner != SymbolOwner::Library)) {	if (owned.owner != SymbolOwner::Program && function) {	^negative_taken_symbols$
taken-symbols-variables-only-known	clang/src/symbol_refusals.cpp	if (owned.owner != SymbolOwner::Program && (function || owned.owner != SymbolOwner::Library)) {	if (owned.owner != SymbolOwner::Program) {	^e2e_own_symbols$
taken-symbols-structured-binding	clang/src/symbol_refusals.cpp	return name.empty() || name.starts_with('[') ||	return name.empty() ||	^e2e_own_symbols$
taken-symbols-name-with-c-linkage	clang/src/symbol_refusals.cpp	function && has_c_linkage(declaration) && library_builtin(name)) {	false && function && has_c_linkage(declaration) && library_builtin(name)) {	^negative_taken_symbols$
taken-symbols-name-without-c-linkage	clang/src/symbol_refusals.cpp	function && has_c_linkage(declaration) && library_builtin(name)) {	function && library_builtin(name)) {	^e2e_own_symbols$
taken-symbols-allocation	clang/src/symbol_refusals.cpp	} else if (!name.starts_with("operator new") && !name.starts_with("operator delete") && name != "terminate") {	} else if (!name.starts_with("operator delete") && name != "terminate") {	^negative_taken_symbols$
taken-symbols-aliased	clang/src/symbol_refusals.cpp	return text.find("alias(\"") != std::string::npos || text.find("ifunc(\"") != std::string::npos;	return text.find("ifunc(\"") != std::string::npos;	^negative_taken_symbols$
taken-symbols-resolved	clang/src/symbol_refusals.cpp	return text.find("alias(\"") != std::string::npos || text.find("ifunc(\"") != std::string::npos;	return text.find("alias(\"") != std::string::npos;	^negative_taken_symbols$
taken-symbols-listed-once	clang/src/symbol_refusals.cpp	if (one.has_value() && gives_definition(cursor) && !known(walk.found, cursor)) {	if (one.has_value() && gives_definition(cursor)) {	^negative_taken_symbols$
taken-symbols-declared-alone	clang/src/symbol_refusals.cpp	if (one.has_value() && gives_definition(cursor) && !known(walk.found, cursor)) {	if (one.has_value() && (gives_definition(cursor) || true) && !known(walk.found, cursor)) {	^e2e_own_symbols$
taken-symbols-unprefixed-label	clang/src/library_symbols.cpp	take_prefix(symbol, "\1"); // the mark of a symbol the target shall not prefix	(void)take_prefix(symbol, "\2");	^(negative_taken_symbols|unit_library_symbols_test)$
taken-symbols-prefix	clang/src/library_symbols.cpp	take_prefix(name, symbol_prefix(triple));	(void)symbol_prefix(triple);	^unit_library_symbols_test$
taken-symbols-listed	clang/src/library_symbols.cpp	const bool known = any_listed(kKnown, name) || library_builtin(name) || name.starts_with(kOpenMP);	const bool known = (false && any_listed(kKnown, name)) || library_builtin(name) || name.starts_with(kOpenMP);	^unit_library_symbols_test$
taken-symbols-called	clang/src/library_symbols.cpp	return any_listed(kCalled, name) || begins_with_any(name, kCalledFamilies) || operator_of_the_library(name) ||	return (false && any_listed(kCalled, name)) || begins_with_any(name, kCalledFamilies) || operator_of_the_library(name) ||	^unit_library_symbols_test$
taken-symbols-reserved	clang/src/library_symbols.cpp	return reserved_form(name) ? SymbolOwner::Implementation : SymbolOwner::Program;	return reserved_form(name) ? SymbolOwner::Program : SymbolOwner::Program;	^(negative_taken_symbols|unit_library_symbols_test)$
taken-symbols-strict-profile	clang/src/runtime_domain.cpp	refuse(definition);	if (definition.clause.empty()) { refuse(definition); }	^negative_taken_symbols$
taken-symbols-imported	compiler/driver/src/interface_io.cpp	if (owned.owner == clangbridge::SymbolOwner::Program) {	if (true || owned.owner == clangbridge::SymbolOwner::Program) {	^negative_taken_symbols$
taken-symbols-model-of-the-c-library	clang/src/numeric_functions.cpp	(!system_declaration(function) && !system_declaration(clang_getCanonicalCursor(function)))) {	(false && !system_declaration(function) && !system_declaration(clang_getCanonicalCursor(function)))) {	^negative_taken_symbols$
taken-symbols-model-of-std	clang/src/library_functions.cpp	if (!system_declaration(declaration))	if (false && !system_declaration(declaration))	^negative_taken_symbols$
taken-symbols-model-of-a-std-template	clang/src/library_functions.cpp	!in_std(clang_getCanonicalCursor(primary)) || !system_declaration(clang_getCanonicalCursor(primary))) {	!in_std(clang_getCanonicalCursor(primary))) {	^negative_taken_symbols$
init-statement-detected	clang/src/statements.cpp	} else if (spelled == ";" && nesting == 1) {	} else if (false) {	^(negative_verified_paths|negative_switch_statements|e2e_if_statements)$
if-init-runs	clang/src/control.cpp	prefix.push_back(parts[0]);	(void)0;	^(e2e_if_statements|negative_if_statements)$
if-condition-variable-declared	clang/src/control.cpp	prefix.push_back(parts[condition]);	(void)0;	^e2e_if_statements$
if-constexpr-selects	clang/src/control.cpp	if (holds) {	if (!holds) {	^(e2e_if_statements|negative_if_statements)$
if-constexpr-only-selected	clang/src/control.cpp	if (!header.constant) {	if (true) {	^e2e_if_statements$
if-consteval-refused	clang/src/control.cpp	if (head->immediate) {	if (false) {	^negative_if_statements$
if-condition-call-second-operand	clang/src/control.cpp	return lower_condition(operands[1], when_true, when_false, state, depth + 1, false, route_effects);	return lower_condition(operands[1], when_true, when_false, state, depth + 1, true, route_effects);	^(negative_condition_calls|negative_conditions_adversarial)$
if-condition-call-first-operand	clang/src/control.cpp	return lower_condition(operands[0], conjunction ? rest : when_true, conjunction ? when_false : rest, locals,	return lower_condition(operands[0], conjunction ? rest : when_true, conjunction ? when_false : rest, locals, depth + 1, true); (void)(	^negative_conditions_adversarial$
if-condition-call-named-writes	clang/src/control.cpp	return writes.has_value() && !(writes->opaque && writes_unsafely(unsafe, clang_getCursorReferenced(cursor)));	return writes.has_value() && (true || !(writes->opaque && writes_unsafely(unsafe, clang_getCursorReferenced(cursor))));	^negative_conditions_adversarial$
if-condition-call-if-only	clang/src/lowering.hpp	const Locals& locals, unsigned depth, bool if_condition = false,	const Locals& locals, unsigned depth, bool if_condition = true,	^(negative_condition_calls|negative_conditions_adversarial)$
if-condition-call-writes-bound	clang/src/control.cpp	body = unknown(state, changed, std::move(body), leaf);	(void)changed;	^e2e_condition_calls$
std-identity-through-linkage	clang/src/cursors.cpp	while (clang_getCursorKind(parent) == CXCursor_LinkageSpec)	while (false && clang_getCursorKind(parent) == CXCursor_LinkageSpec)	^e2e_include_orders$
std-identity-global-namespace	clang/src/types.cpp	clang_getCursorKind(bridge::enclosing_scope(parent)) != CXCursor_TranslationUnit)	false)	^negative_include_orders$
clamp-std-translation-unit	clang/src/library_functions.cpp	clang_getCursorKind(bridge::enclosing_scope(parent)) == CXCursor_TranslationUnit;	true;	^negative_clamped_values$
clamp-integer-types	clang/src/library_functions.cpp	if (!modeled_at(model, type)) {	if (false && !modeled_at(model, type)) {	^negative_clamped_values$
clamp-clause-refused	clang/src/library_functions.cpp	        if (signature.clause) {	        if (false) {	^negative_clamped_values$
clamp-arguments-scanned	clang/src/unmodeled_library.cpp	if (visit(argument, cursor, data) == CXChildVisit_Recurse) {	if (false && visit(argument, cursor, data) == CXChildVisit_Recurse) {	^negative_clamped_values$
clamp-precondition-owed	compiler/obligations/src/library.cpp	summary.preconditions.push_back(kernel::predicate(less(pre.variable(2), pre.variable(1)), false));	(void)0;	^negative_clamped_values$
clamp-returns-lower	compiler/obligations/src/library.cpp	both(kernel::predicate(below, true), returns(1)),	both(kernel::predicate(below, true), returns(2)),	^e2e_clamped_values$
least-greatest-bounds	compiler/obligations/src/library.cpp	const kernel::PrimOp bounds = least ?	const kernel::PrimOp bounds = !least ?	^e2e_library_values$
least-greatest-in-clause	compiler/obligations/src/generate_terms.cpp	least ? std::vector<kernel::Term>{*value, *chosen}	!least ? std::vector<kernel::Term>{*value, *chosen}	^e2e_library_values$
midpoint-bounds	compiler/obligations/src/library.cpp	post.variable(count), true),	post.variable(0), true),	^e2e_library_values$
clamp-rests-on-model	clang/src/sum_types.cpp	source::is_value_function(call->library->container) ||	false ||	^e2e_clamped_values$
switch-init-statement-refused	clang/src/switches.cpp	return reject("a 'switch' statement with an init-statement is modeled only where its body is a block");	(void)0;	^negative_head_initializers$
unsafe-block-range-initializer	clang/src/unsafe.cpp	if (kind == CXCursor_CXXForRangeStmt && range_for_initializes(cursor)) {	if (false && kind == CXCursor_CXXForRangeStmt && range_for_initializes(cursor)) {	^negative_head_initializers$
unsafe-block-switch-initializer	clang/src/unsafe.cpp	if (!head.has_value() || head->separator.has_value()) {	if (!head.has_value()) {	^negative_head_initializers$
head-initializer-of-a-loop	compiler/frontend/src/projection_paths.cpp	if ((!keyword.is_identifier("switch") && !keyword.is_identifier("for")) || 	if (!keyword.is_identifier("switch") || 	^unit_projection_test$|^e2e_head_initializers$
head-initializer-else-delimited	compiler/frontend/src/projection_paths.cpp	return otherwise ? statement_end(tokens, loops, *first + 2, depth + 1) : first;	return otherwise && depth > kMaxDepth ? statement_end(tokens, loops, *first + 2, depth + 1) : first;	^unit_projection_test$|^e2e_head_initializers$
head-initializer-projected	compiler/frontend/src/projection_paths.cpp	if (!head || head->separators.size() != 1) {	if (head) {	^unit_projection_test$|^e2e_head_initializers$
head-initializer-body-delimited	compiler/frontend/src/projection_paths.cpp	depth > kMaxDepth || unfollowed.contains(tokens[at].text) ||	depth > kMaxDepth ||	^unit_projection_test$|^negative_head_initializers$
head-initializer-directive-skipped	clang/src/statements.cpp	if (spelled == "#") {	if (false) {	^e2e_head_initializers$
switch-nested-label-refused	clang/src/switches.cpp	if (holds_switch_label(statement)) {	if (false && holds_switch_label(statement)) {	^negative_switch_statements$
switch-unreachable-prefix-refused	clang/src/switches.cpp	if (entries.empty() && !is_switch_label(statement)) {	if (false && entries.empty() && !is_switch_label(statement)) {	^negative_switch_statements$
switch-case-range-refused	clang/src/switches.cpp	if (!fallback && label.size() == 3) {	if (false && !fallback && label.size() == 3) {	^negative_switch_statements$
switch-fallthrough-only	clang/src/statements.cpp	return spelled == standard || spelled == qualified;	return true;	^negative_switch_statements$
logical-value-and-guard	clang/src/statements.cpp	chosen.node = conjunction ? Conditional{{std::move(first), std::move(second), std::move(constant)}}	chosen.node = conjunction ? Conditional{{std::move(second), std::move(first), std::move(constant)}}	^(e2e_conditions|negative_conditions)$
entry-alias-effect	clang/src/writes.cpp	differs.node = Binary{BinaryOp::NotEqual,	differs.node = Binary{BinaryOp::Equal,	^negative_entry_values$
entry-alias-separate	clang/src/writes.cpp	Conditional{{std::move(alias.same), std::move(differs), boolean_literal(false, statement)}}	Conditional{{boolean_literal(false, statement), std::move(differs), boolean_literal(false, statement)}}	^negative_entry_values$
entry-alias-output	clang/src/writes.cpp	if (!direct(target) || !direct(other) || !other.assigned	if (target.initialization || !direct(target) || !direct(other) || !other.assigned	^e2e_entry_values$
discarded-local-address	clang/src/control.cpp	!signature.clause && discarded_local_address(statement, locals)	signature.clause && discarded_local_address(statement, locals)	^scenario_storage_initialization$
discarded-conditional-write	clang/src/control.cpp	!signature.clause && kind == CXCursor_ConditionalOperator && integral(clang_getCursorType(statement))	signature.clause && kind == CXCursor_ConditionalOperator && integral(clang_getCursorType(statement))	^scenario_control_flow_branches$
discarded-logical-route	clang/src/statements.cpp	const bool constant_test = kind == CXCursor_DeclStmt	const bool constant_test = kind == CXCursor_ReturnStmt	^scenario_evaluation_order_sequenced$
braced-value-order	clang/src/nested_effects.cpp	visit(elements[index], read ? Use::Value : Use::Other,	visit(elements[index], read ? Use::Other : Use::Value,	^scenario_evaluation_order_sequenced$
logical-value-or-guard	clang/src/statements.cpp	: Conditional{{std::move(first), std::move(constant), std::move(second)}};	: Conditional{{std::move(second), std::move(constant), std::move(first)}};	^(e2e_conditions|negative_conditions)$
returned-arm-or-selects-false	clang/src/statements.cpp	selected.when_false = parts[1];	selected.when_true = parts[1];	^(e2e_conditions|negative_conditions)$
returned-arm-split	clang/src/selections.cpp	if (const auto selected = signature.clause ? std::nullopt : selected_value(value)) {	if (const auto selected = std::optional<detail::SelectedValue>{}) {	^(e2e_conditions|negative_conditions)$
returned-arm-binds-formed	clang/src/lowering.hpp	result = bind_formed_derefs(std::move(*result), at);	(void)at;	^(e2e_conditions|negative_conditions|e2e_containers|negative_containers)$
condition-leaf-formed	clang/src/control.cpp	(!signature.clause && !form_places(condition, state)))	(false && !form_places(condition, state)))	^(e2e_conditions|negative_containers)$
condition-route-loop	clang/src/loops.cpp	decided = lower_loop_condition(header.condition, *header.exit, iterate, leave, frame.head, depth + 1);	decided = lower_loop_condition(header.condition, *header.exit, leave, iterate, frame.head, depth + 1);	^(e2e_conditions|e2e_verified_loops)$
statement-arm-split	clang/src/selections.cpp	if (!selected || chosen_for(chosen_arms, selected->selection) != nullptr) {	if (true) {	^(e2e_conditions|negative_conditions)$
statement-arm-bound-on-route	clang/src/control.cpp	forming(statement, [&] { return lower_statement_form(statement, next, state, depth + 1); });	lower_statement_form(statement, next, state, depth + 1);	^(e2e_conditions|negative_conditions)$
nested-arm-formed-on-route	clang/src/formed_places.cpp	return !chosen->arm.has_value() || materialize_derefs(*chosen->arm, state, depth + 1);	return chosen != nullptr;	^(e2e_conditions|negative_conditions)$
nested-arm-read-on-route	clang/src/expressions.cpp	if (const ChosenArm* chosen = signature.chosen != nullptr ? chosen_for(*signature.chosen, cursor) : nullptr) {	if (const ChosenArm* chosen = static_cast<const ChosenArm*>(nullptr)) {	^(e2e_conditions|negative_conditions)$
nested-arm-found-in-operand	clang/src/statements.cpp	return value ? first_reading(*value, chosen, 0) : std::nullopt;	return value ? first_reading(*value, chosen, kMaxStatementDepth + 1) : std::nullopt;	^(e2e_conditions|negative_conditions)$
invariant-implication-direction	compiler/obligations/src/specification_connectives.cpp	kernel::Proposition::implication(left.truth, std::move(right.stated)));	kernel::Proposition::implication(std::move(right.stated), left.truth));	^(e2e_conditions|negative_conditions)$
invariant-formal-form	clang/src/loops.cpp	        if (form != nullptr) {	        if (form == nullptr && form != nullptr) {	^e2e_conditions$
negated-disjunction-both	compiler/frontend/src/formal_projection.cpp	return joined(Kind::Conjunction, negated(begin, at), negated(at + 1, end));	return joined(Kind::Disjunction, negated(begin, at), negated(at + 1, end));	^e2e_negated_propositions$
negated-conjunction-implies	compiler/frontend/src/formal_projection.cpp	return joined(Kind::Implication, stated(begin, at), negated(at + 1, end));	return joined(Kind::Conjunction, negated(begin, at), negated(at + 1, end));	^e2e_negated_propositions$
negated-capability-refused	compiler/frontend/src/formal_projection.cpp	if (!projected.failure && states_resource(projected.shape)) {	if (false && !projected.failure && states_resource(projected.shape)) {	^e2e_negated_propositions$
parenthesized-implication-operand	compiler/frontend/src/formal_projection.cpp	formal_at(stream, span_of(tokens, group, index), depth + 1, context))	depth > 4096 && formal_at(stream, span_of(tokens, group, index), depth + 1, context))	^(e2e_conditions|negative_conditions)$
element-bound-signed-lower	compiler/obligations/src/exact_counts.hpp	return kernel::Proposition::conjunction(std::move(nonnegative_index), std::move(below));	static_cast<void>(nonnegative_index); return below;	^(negative_negative_indices|e2e_member_storage)$
contract-reads-no-sequence-element	clang/src/sequences.cpp	    if (signature.clause) {	    if (signature.clause && false) {	^negative_sequence_boundaries$
composition-nested-selection	compiler/automation/src/composition.cpp	const auto* branch = std::get_if<kernel::Prim>(local ? &local->selection.node : &value.node);	const auto* branch = std::get_if<kernel::Prim>(&value.node);	^e2e_conditions$
composition-opens-the-local	compiler/automation/src/composition.cpp	return local ? kernel::instantiate(local->returned, arm) : arm;	return arm;	^e2e_conditional_locals$
composition-local-motive	compiler/automation/src/composition.cpp	local ? kernel::instantiate(kernel::shift(function.postcondition, 1, 1), local->returned)	local ? function.postcondition	^e2e_conditional_locals$
conditional-local-decided	compiler/obligations/src/contracts_routes.cpp	arm.push_back(Step{&choice->operands[0], nullptr, taken, &binding, &denoted});	arm.push_back(Step{&choice->operands[0], nullptr, taken});	^e2e_conditional_locals$
conditional-local-binder	compiler/obligations/src/contracts_build.cpp	const OpaqueBindings open{{step.decided->version, plan.parameters.size()}};	const OpaqueBindings open{{step.decided->version, 0}};	^e2e_conditional_locals$
conditional-local-later-path	compiler/obligations/src/contracts_build.cpp	refusals -= refused(step) ? 1 : 0;	refusals -= 0;	^e2e_conditional_locals$
conditional-local-first-path	compiler/obligations/src/contracts_build.cpp	if (step.decided != nullptr && step.positive && refusals == 0) {	if (step.decided != nullptr && step.positive && refusals >= 0) {	^unit_contracts_test$
logical-value-and-constant	clang/src/statements.cpp	selected.constant.node = IntLiteral{0};	selected.constant.node = IntLiteral{1};	^(e2e_conditions|negative_conditions)$
switch-condition-read-once	clang/src/switches.cpp	read.node = PlaceRef{version, anonymous_place("switch condition")};	read = *value;	^(e2e_switch_statements|negative_switch_statements)$
switch-condition-effects	clang/src/switches.cpp	body = unknown(state, changed, std::move(body), header.statement);	(void)changed;	^(e2e_switch_statements|negative_switch_statements)$
switch-case-compares-equal	clang/src/switches.cpp	matches.node = Binary{BinaryOp::Equal, {std::move(read), std::move(*literal)}};	matches.node = Binary{BinaryOp::NotEqual, {std::move(read), std::move(*literal)}};	^(e2e_switch_statements|negative_switch_statements|e2e_safety_subset)$
switch-default-entered	clang/src/switches.cpp	chain = std::move(entered[static_cast<std::size_t>(fallback - entries.begin())]);	chain = lower_statements(*header.exit, state, depth + 1);	^(e2e_switch_statements|negative_switch_statements)$
switch-break-innermost	clang/src/loops.cpp	if (!switch_frames.empty() && switch_frames.back()->loops_outside == frames.size()) {	if (!switch_frames.empty()) {	^(e2e_switch_statements|negative_switch_statements)$
switch-exit-closes-frame	clang/src/switches.cpp	switch_frames.resize(std::min(switch_frames.size(), frame.switches_outside));	(void)frame.switches_outside;	^e2e_switch_statements$
switch-continue-closes-frames	clang/src/loops.cpp	leave_switches_inside(frame);	(void)frame;	^e2e_switch_statements$
switch-label-reachable	clang/src/control.cpp	const bool labelled = (next.labels != nullptr && std::ranges::contains(*next.labels, next.index)) ||	const bool labelled = false ||	^(e2e_switch_statements|e2e_safety_subset)$
switch-labels-propagate	clang/src/control.cpp	next.labels = from.labels;	(void)from.labels;	^e2e_switch_statements$
comma-statement-left-operand	clang/src/control.cpp	return lower_statement(operands[0], then, locals, depth + 1);	return lower_statements(then, locals, depth + 1);	^(e2e_switch_statements|negative_switch_statements|negative_verified_locals)$
comma-nested-refused-by-name	clang/src/expressions.cpp	if (op == CXBinaryOperator_Comma) {	if (false && op == CXBinaryOperator_Comma) {	^(negative_switch_statements|e2e_safety_subset)$
lexer-records-directives	compiler/frontend/src/lexer.cpp	directives_.push_back(Directive{source::ByteSpan{offset_, cursor - offset_}, is_marker});	(void)is_marker;	^(unit_projection_test|e2e_erasure_directives)$
erasure-blank-keeps-directives	compiler/frontend/src/projector.hpp	if (const Directive* directive = directive_at(stream, base + offset); directive != nullptr) {	if (const Directive* directive = directive_at(stream, base + offset); false && directive != nullptr) {	^(unit_projection_test|e2e_erasure_directives)$
erasure-directive-kept	compiler/erasure/src/erase.cpp	directives_kept = false; // a directive erased with the C++L around it	directives_kept = true; // a directive erased with the C++L around it	^unit_projection_test$
analysis-directives-restated	compiler/frontend/src/projection.cpp	if (directive.span.offset >= span.offset && directive.span.end() <= span.end() && !directive.line_marker) {	if (false && directive.span.offset >= span.offset && directive.span.end() <= span.end() && !directive.line_marker) {	^(unit_projection_test|e2e_erasure_directives)$
directive-inside-expression-refused	compiler/frontend/src/projection_scopes.cpp	if (!misplaced) {	if (!misplaced || true) {	^(unit_projection_test|negative_erasure)$
lowering-pads-last-line	compiler/frontend/src/projection.cpp	        text.append(written_last - lowered_last, ' ');	        text.append(0, ' ');	^(unit_projection_test|e2e_erasure_positions)$
analysis-resumes-at-column	compiler/frontend/src/projection.cpp	    resumed.append(offset - line_start, ' ');	    resumed.append(0, ' ');	^(unit_projection_test|e2e_erasure_positions)$
erasure-columns-preserved	compiler/erasure/src/erase.cpp	            columns_preserved = false;	            (void)columns_preserved;	^unit_projection_test$
header-erasure-split-function	compiler/erasure/src/header.cpp	if ((keyword_here && clauses_elsewhere) || (clauses_here && keyword_elsewhere)) {	if (false && ((keyword_here && clauses_elsewhere) || (clauses_here && keyword_elsewhere))) {	^(unit_header_erasure_test|negative_erased_headers)$
header-erasure-refinement-refused	compiler/erasure/src/header.cpp	for (const frontend::RefinementType& refinement : reading.syntax.refinement_types) {	for (const frontend::RefinementType& refinement : std::vector<frontend::RefinementType>{}) {	^(unit_header_erasure_test|negative_erased_headers)$
header-erasure-validation-refused	compiler/erasure/src/header.cpp	for (const frontend::ValidationExpression& validation : reading.syntax.validations) {	for (const frontend::ValidationExpression& validation : std::vector<frontend::ValidationExpression>{}) {	^unit_header_erasure_test$
header-erasure-case-split-refused	compiler/erasure/src/header.cpp	for (const frontend::PathCaseSplit& split : reading.syntax.path_splits) {	for (const frontend::PathCaseSplit& split : std::vector<frontend::PathCaseSplit>{}) {	^unit_header_erasure_test$
header-erasure-unchecked-clauses-refused	compiler/erasure/src/header.cpp	for (const frontend::VerifiedFunction& layout : reading.syntax.unchecked_clauses) {	for (const frontend::VerifiedFunction& layout : std::vector<frontend::VerifiedFunction>{}) {	^(unit_header_erasure_test|negative_erased_headers)$
header-erasure-unmeasured-loop-refused	compiler/erasure/src/header.cpp	refuse_endless(reading, own);	(void)&refuse_endless;	^(unit_header_erasure_test|negative_erased_headers)$
header-erasure-loop-of-its-contract	compiler/erasure/src/header.cpp	if (own_token(reading, loop.contract) || own_token(reading, loop.definition) ||	if (own_token(reading, loop.definition) ||	^unit_header_erasure_test$
header-erasure-loop-of-its-definition	compiler/erasure/src/header.cpp	if (own_token(reading, loop.contract) || own_token(reading, loop.definition) ||	if (own_token(reading, loop.contract) ||	^unit_header_erasure_test$
header-erasure-loop-of-its-own	compiler/erasure/src/header.cpp	own_token(reading, loop.keyword)) {	false) {	^unit_header_erasure_test$
header-erasure-loop-of-an-included-header	compiler/erasure/src/header.cpp	own_token(reading, loop.keyword)) {	true) {	^unit_header_erasure_test$
unmeasured-loop-condition-of-a-do	compiler/frontend/src/unmeasured_loops.cpp	conditions.insert(matching_brace(tokens, token_at(tokens, stated->body_open) - 1) + 1);	(void)0;	^unit_header_erasure_test$
unmeasured-loop-of-an-unsafe-block	compiler/frontend/src/unmeasured_loops.cpp	if (std::ranges::any_of(syntax.unsafe_blocks, [&token](const UnsafeBlock& block) {	if (false && std::ranges::any_of(syntax.unsafe_blocks, [&token](const UnsafeBlock& block) {	^(unit_header_erasure_test|negative_erased_headers)$
unmeasured-loop-with-an-invariant-alone	compiler/frontend/src/unmeasured_loops.cpp	if (stated != syntax.loops.end() && stated->decreases.has_value()) {	if (stated != syntax.loops.end()) {	^unit_header_erasure_test$
unmeasured-loop-over-a-range	compiler/frontend/src/unmeasured_loops.cpp	if (token.is_identifier("for") && range_based(tokens, index + 1)) {	if (false && token.is_identifier("for") && range_based(tokens, index + 1)) {	^(unit_header_erasure_test|negative_erased_headers)$
unmeasured-loop-with-a-conditional	compiler/frontend/src/unmeasured_loops.cpp	return ranged && ended < 2;	return ranged && ended < 3;	^unit_header_erasure_test$
unmeasured-loop-over-a-bracketed-range	compiler/frontend/src/unmeasured_loops.cpp	index = detail::templates::bracket_end(tokens, index).value_or(close) - 1;	(void)0;	^unit_header_erasure_test$
unmeasured-loop-after-a-braced-initializer	compiler/frontend/src/unmeasured_loops.cpp	if (block && at < tokens.size() && !tokens[at].is_punctuator("{") && !tokens[at].is_punctuator(",") &&	if (block && at < tokens.size() && !tokens[at].is_punctuator(",") &&	^unit_header_erasure_test$
unmeasured-loop-after-two-initializers	compiler/frontend/src/unmeasured_loops.cpp	if (block && at < tokens.size() && !tokens[at].is_punctuator("{") && !tokens[at].is_punctuator(",") &&	if (block && at < tokens.size() && !tokens[at].is_punctuator("{") &&	^unit_header_erasure_test$
unmeasured-loop-after-a-conjunction	compiler/frontend/src/unmeasured_loops.cpp	!tokens[at].is_punctuator("&&") && !tokens[at].is_punctuator("||") && !tokens[at].is_identifier("catch")) {	!tokens[at].is_punctuator("||") && !tokens[at].is_identifier("catch")) {	^unit_header_erasure_test$
unmeasured-loop-after-a-disjunction	compiler/frontend/src/unmeasured_loops.cpp	!tokens[at].is_punctuator("&&") && !tokens[at].is_punctuator("||") && !tokens[at].is_identifier("catch")) {	!tokens[at].is_punctuator("&&") && !tokens[at].is_identifier("catch")) {	^unit_header_erasure_test$
unmeasured-loop-of-a-handler	compiler/frontend/src/unmeasured_loops.cpp	!tokens[at].is_punctuator("&&") && !tokens[at].is_punctuator("||") && !tokens[at].is_identifier("catch")) {	!tokens[at].is_punctuator("&&") && !tokens[at].is_punctuator("||")) {	^unit_header_erasure_test$
unmeasured-loop-class-of-a-typedef	compiler/frontend/src/unmeasured_loops.cpp	renames = renames || before.is_identifier("typedef");	(void)0;	^unit_header_erasure_test$
unmeasured-loop-class-of-an-alias	compiler/frontend/src/unmeasured_loops.cpp	} else if (renames || before.is_punctuator("}") || before.is_identifier("using") ||	} else if (renames || before.is_punctuator("}") ||	^unit_header_erasure_test$
unmeasured-loop-class-named-after-its-body	compiler/frontend/src/unmeasured_loops.cpp	} else if (renames || before.is_punctuator("}") || before.is_identifier("using") ||	} else if (renames || before.is_identifier("using") ||	^unit_header_erasure_test$
unmeasured-loop-class-beside-a-namespace	compiler/frontend/src/unmeasured_loops.cpp	before.is_identifier("namespace")) {	false) {	^unit_header_erasure_test$
unmeasured-loop-class-with-an-attribute	compiler/frontend/src/unmeasured_loops.cpp	named = past_attributes(tokens, index);	named = index;	^unit_header_erasure_test$
unmeasured-loop-of-another-class	compiler/frontend/src/unmeasured_loops.cpp	declared = true;	declared = false;	^unit_header_erasure_test$
unmeasured-loop-of-another-name	compiler/frontend/src/unmeasured_loops.cpp	if (!wanted.starts_with(tokens[name].text) || wanted != declarator_name_text(tokens, name)) {	if (!wanted.starts_with(tokens[name].text)) {	^unit_header_erasure_test$
unmeasured-loop-of-a-function-beside-a-member	compiler/frontend/src/unmeasured_loops.cpp	return !declared.member;	return true;	^unit_header_erasure_test$
unmeasured-loop-of-its-class	compiler/frontend/src/unmeasured_loops.cpp	return scope == declared.class_name || !names_a_class(tokens, scope);	return (false && scope == declared.class_name) || !names_a_class(tokens, scope);	^unit_header_erasure_test$
unmeasured-loop-of-any-class	compiler/frontend/src/unmeasured_loops.cpp	return scope == declared.class_name || !names_a_class(tokens, scope);	return true || !names_a_class(tokens, scope);	^unit_header_erasure_test$
unmeasured-loop-of-a-definition-apart	compiler/frontend/src/unmeasured_loops.cpp	apart.push_back(&declared);	(void)0;	^(unit_header_erasure_test|negative_erased_headers)$
unmeasured-loop-of-a-call-in-a-body	compiler/frontend/src/unmeasured_loops.cpp	if (tokens[index].is_punctuator("{") && scope_kind_before(tokens, index) != ScopeKind::Namespace) {	if (false && scope_kind_before(tokens, index) != ScopeKind::Namespace) {	^unit_header_erasure_test$
header-erasure-mixed-file	compiler/erasure/src/header.cpp	if (elsewhere) {	if (false && elsewhere) {	^unit_header_erasure_test$
header-erasure-macro-spelled	compiler/erasure/src/header.cpp	if (opening == kUnmapped || closing == kUnmapped) {	if (false && (opening == kUnmapped || closing == kUnmapped)) {	^(unit_header_erasure_test|negative_erased_headers)$
header-inner-construct	compiler/erasure/src/header.cpp	reading.written[token] == kUnmapped &&	false && reading.written[token] == kUnmapped &&	^unit_header_erasure_test$
header-inner-domain	compiler/erasure/src/header.cpp	|| writes_domain(tokens, token)	|| false	^unit_header_erasure_test$
header-directive-lines	compiler/erasure/src/header.cpp	while (line < last)	while (false && line < last)	^unit_header_erasure_test$
header-line-expression	compiler/erasure/src/header.cpp	!directive.line_marker && tokens.front().is_identifier("line")	false && tokens.front().is_identifier("line")	^unit_header_erasure_test$
header-trusted-word	compiler/erasure/src/header.cpp	"proves", "trusted", "type",	"proves", "type",	^unit_header_erasure_test$
header-type-word	compiler/erasure/src/header.cpp	"trusted", "type", "verified"	"trusted", "verified"	^unit_header_erasure_test$
header-directive-digraph	compiler/frontend/src/lexer.cpp	directive.substr(hash).starts_with("%:") ? 2 : 1	false ? 2 : 1	^unit_lexer_test$
header-directive-join	compiler/frontend/src/lexer.cpp	return joined_lines(directive.substr(start), false, nullptr);	return std::string(directive.substr(start));	^unit_lexer_test$
header-directive-space	compiler/frontend/src/lexer.cpp	while (end > offset_ && is_horizontal_space(text_[end - 1]))	while (false && end > offset_ && is_horizontal_space(text_[end - 1]))	^unit_lexer_test$
marker-octal-bytes	compiler/frontend/src/lexer.cpp	value = value * 8 +	value = value * 10 +	^unit_lexer_test$
marker-octal-width	compiler/frontend/src/lexer.cpp	next - cursor < 3	next - cursor < 4	^unit_lexer_test$
marker-byte-range	compiler/frontend/src/lexer.cpp	if (value > 255)	if (false && value > 255)	^unit_lexer_test$
marker-control-character	compiler/frontend/src/lexer.cpp	return bytes[position];	return position == 0 ? bytes[position] : escaped;	^unit_lexer_test$
marker-restore-path	compiler/source/src/location.cpp	if (byte < 32 || byte >= 127 || character == '?')	if (byte >= 127 || character == '?')	^unit_lexer_test$
marker-quote-delimiter	compiler/source/src/location.cpp	if (character == '\\' || character == '"')	if (character == '\\')	^unit_lexer_test$
marker-path-digit	compiler/source/src/location.cpp	{6, 3, 0}	{3, 0}	^unit_lexer_test$
marker-no-trigraph	compiler/source/src/location.cpp	byte >= 127 || character == '?'	byte >= 127	^unit_lexer_test$
marker-location	compiler/source/src/location.cpp	std::to_string(line) +	std::to_string(line + 1) +	^e2e_erasure_source_mapping$
marker-probe-parameter	compiler/analysis/src/analyze.cpp	diagnostic.location = stream.location_of(*token);	diagnostic.location.column = stream.location_of(*token).column + 1;	^e2e_erasure_source_mapping$
abi-storage-exception-pattern	clang/src/abi_snapshot.hpp	field(signature);	field("constructor");	^unit_abi_snapshot_test$
abi-referent-layout	clang/src/abi_snapshot.hpp	return field("complete-referent") && type(target, depth + 1);	return field("complete-referent");	^unit_abi_snapshot_test$
abi-referent-enum	clang/src/abi_snapshot.hpp	target.kind == CXType_Record || target.kind == CXType_Enum	target.kind == CXType_Record	^unit_abi_snapshot_test$
abi-referent-links	clang/src/abi_snapshot.hpp	(depth == 0 || direct_argument) && canonical.kind != CXType_MemberPointer	(static_cast<void>(direct_argument), true) && canonical.kind != CXType_MemberPointer	^unit_abi_snapshot_test$
abi-referent-definition	clang/src/abi_snapshot.hpp	!clang_Cursor_isNull(clang_getCursorDefinition(declaration))) {	true) {	^unit_abi_snapshot_test$
abi-referent-pointer	clang/src/abi_snapshot.hpp	(depth == 0 || direct_argument) && canonical.kind != CXType_MemberPointer	(depth == 0 || direct_argument) && canonical.kind != CXType_Pointer	^unit_abi_snapshot_test$
abi-referent-lvalue	clang/src/abi_snapshot.hpp	(depth == 0 || direct_argument) && canonical.kind != CXType_MemberPointer	(depth == 0 || direct_argument) && canonical.kind != CXType_LValueReference	^unit_abi_snapshot_test$
abi-referent-rvalue	clang/src/abi_snapshot.hpp	(depth == 0 || direct_argument) && canonical.kind != CXType_MemberPointer	(depth == 0 || direct_argument) && canonical.kind != CXType_RValueReference	^unit_abi_snapshot_test$
abi-field-offset	clang/src/abi_snapshot.hpp	const auto offset = clang_Cursor_getOffsetOfField(member);	const auto offset = clang_Cursor_getOffsetOfField(member) < 0 ? -1 : 0;	^unit_abi_snapshot_test$
abi-field-bit-width	clang/src/abi_snapshot.hpp	v.self->field(std::to_string(clang_getFieldDeclBitWidth(member))) &&	v.self->field("width") &&	^unit_abi_snapshot_test$
abi-base-offset	clang/src/abi_snapshot.hpp	const auto offset = clang_getOffsetOfBase(v.parent, base);	const auto offset = clang_getOffsetOfBase(v.parent, base) < 0 ? -1 : 0;	^unit_abi_snapshot_test$
abi-type-size	clang/src/abi_snapshot.hpp	!field(std::to_string(size)) || !field(std::to_string(clang_Type_getAlignOf(canonical))) ||	!field("size") || !field("alignment") ||	^unit_abi_snapshot_test$
distinct-call-default	clang/src/distinct_objects.cpp	call.arguments.push_back(boolean_literal(apart, at));	call.arguments.push_back(boolean_literal(apart || true, at));	^(e2e|negative)_distinct_references$
distinct-call-named	clang/src/distinct_objects.cpp	const bool apart = left && right && clang_equalCursors(*left, *right) == 0;	const bool apart = left && right;	^(e2e|negative)_distinct_references$
distinct-call-reference	clang/src/distinct_objects.cpp	if ((kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl) || type == CXType_LValueReference ||	if ((kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl) || type == CXType_RValueReference ||	^(e2e|negative)_distinct_references$
distinct-call-apart	clang/src/calls.cpp	return one != other && !may_alias(state[one], state[other]) && !may_alias(state[other], state[one]);	return one != other;	^(e2e|negative)_distinct_references$
distinct-call-same	clang/src/calls.cpp	return one != other && !may_alias(state[one], state[other]) && !may_alias(state[other], state[one]);	return !may_alias(state[one], state[other]) || true;	^(e2e|negative)_distinct_references$
distinct-call-shown	clang/src/calls.cpp	call->arguments[slot] = boolean_literal(true, cursor);	call->arguments[slot] = boolean_literal(false, cursor);	^(e2e|negative)_distinct_references$
distinct-form-equal	clang/src/distinct_objects.cpp	if (op != CXBinaryOperator_NE) {	if (op != CXBinaryOperator_NE && op != CXBinaryOperator_EQ) {	^(e2e|negative)_distinct_references$
distinct-form-ordered	clang/src/distinct_objects.cpp	if (op != CXBinaryOperator_NE) {	if (op != CXBinaryOperator_NE && op != CXBinaryOperator_LT) {	^(e2e|negative)_distinct_references$
distinct-form-disjunct	clang/src/distinct_objects.cpp	if (op == CXBinaryOperator_LAnd) {	if (op == CXBinaryOperator_LAnd || op == CXBinaryOperator_LOr) {	^(e2e|negative)_distinct_references$
distinct-form-itself	clang/src/distinct_objects.cpp	if (!first || !second || *first == *second) {	if (!first || !second) {	^(e2e|negative)_distinct_references$
distinct-form-scalar	clang/src/distinct_objects.cpp	return scalar_object(object) ? std::optional(clang_getUnqualifiedType(object)) : std::nullopt;	return scalar_object(object) || true ? std::optional(clang_getUnqualifiedType(object)) : std::nullopt;	^(e2e|negative)_distinct_references$
distinct-form-lvalue	clang/src/distinct_objects.cpp	if (written.kind != CXType_LValueReference) {	if (written.kind != CXType_LValueReference && written.kind != CXType_RValueReference) {	^(e2e|negative)_distinct_references$
distinct-body-pair	clang/src/distinct_objects.cpp	return stated.left == first && stated.right == second;	return stated.left == first || stated.right == second;	^(e2e|negative)_distinct_references$
distinct-body-apart	clang/src/aliasing.cpp	!signature.stated_distinct->apart(signature.parameters, target.declaration, other.declaration));	signature.stated_distinct->apart(signature.parameters, target.declaration, other.declaration));	^(e2e|negative)_distinct_references$
pointee-order-same	clang/src/pointee_values.cpp	return static_cast<std::size_t>(stated - selection.precondition_probes.begin()) < clause.precondition;	return static_cast<std::size_t>(stated - selection.precondition_probes.begin()) <= clause.precondition;	^(e2e|negative)_pointee_values$
pointee-order-any	clang/src/pointee_values.cpp	return static_cast<std::size_t>(stated - selection.precondition_probes.begin()) < clause.precondition;	return stated != selection.precondition_probes.end() || clause.precondition != 0;	^(e2e|negative)_pointee_values$
pointee-entry-readable	clang/src/pointee_values.cpp	const bool left = clause.is_postcondition && !entry;	const bool left = clause.is_postcondition;	^(e2e|negative)_pointee_values$
pointee-premise-readable	clang/src/pointee_values.cpp	const bool left = clause.is_postcondition && !entry;	const bool left = !entry;	^(e2e|negative)_pointee_values$
pointee-capability	clang/src/pointee_values.cpp	if (!granted(true) && !(left && granted(false))) {	if (!granted(true) && !(left && granted(false)) && false) {	^(e2e|negative)_pointee_values$
pointee-grant-nullable	clang/src/bridge.cpp	if (stated.extent.empty() && !stated.nullable && contract.arguments.empty() &&	if (stated.extent.empty() && contract.arguments.empty() &&	^(e2e|negative)_pointee_values$
pointee-grant-sized	clang/src/bridge.cpp	if (stated.extent.empty() && !stated.nullable && contract.arguments.empty() &&	if (!stated.nullable && contract.arguments.empty() &&	^(e2e|negative)_pointee_values$
pointee-scalar	clang/src/pointee_values.cpp	if (clang_isVolatileQualifiedType(object) != 0 || !integral(object.kind)) {	if (clang_isVolatileQualifiedType(object) != 0) {	^(e2e|negative)_pointee_values$
pointee-refined	clang/src/pointee_values.cpp	if (refinements && (declared.kind != CXType_Pointer || !integral(clang_getPointeeType(declared).kind))) {	if (!refinements && (declared.kind != CXType_Pointer || !integral(clang_getPointeeType(declared).kind))) {	^(e2e|negative)_pointee_values$
pointee-entry-bound	clang/src/body_entry.cpp	if (std::optional<Expr> found = entered_pointee(lowering, local, function.location)) {	if (std::optional<Expr> found = std::optional<Expr>{}) {	^(e2e|negative)_pointee_values$
pointee-entry-place	clang/src/body_entry.cpp	if (!enter_pointees(lowering, entry)) {	if (false && !enter_pointees(lowering, entry)) {	^(e2e|negative)_pointee_values$
pointee-call-effects	clang/src/calls.cpp	if (!writes && !unsafe_callee && spoken->empty() &&	if (!writes && !unsafe_callee &&	^(e2e|negative)_pointee_values$
pointee-old-read	clang/src/entry_values.cpp	if (reads_pointee_value(cursor, signature)) {	if (reads_pointee_value(cursor, signature) && false) {	^(e2e|negative)_pointee_values$
pointee-clause-read	clang/src/formed_places.cpp	if (bridge::type_identity_comparison(cursor) || reads_pointee_value(cursor, signature))	if (bridge::type_identity_comparison(cursor))	^(e2e|negative)_pointee_values$
pointee-return-order	clang/src/distinct_objects.cpp	const std::size_t after = std::min(returned->operands.size(), written + 1);	const std::size_t after = std::max(returned->operands.size(), written + 1);	^(e2e|negative)_pointee_values$
pointee-unplaced	clang/src/distinct_objects.cpp	} else if (named->index >= restated.parameters && named->index < kUnplaced) {	} else if (named->index >= restated.parameters && (named->index < kUnplaced || true)) {	^(e2e|negative)_pointee_values$
caught-base-match	clang/src/handlers.cpp	if (classes && plain_base(object, handler)) {	if (false && classes && plain_base(object, handler)) {	^(e2e|negative)_caught_objects$
caught-base-public	clang/src/handlers.cpp	clang_getCXXAccessSpecifier(inner) == CX_CXXPublic && clang_isVirtualBase(inner) == 0});	clang_isVirtualBase(inner) == 0});	^(e2e|negative)_caught_objects$
caught-base-unambiguous	clang/src/handlers.cpp	return ways.known && ways.plain && ways.count == 1;	return ways.known && ways.plain && ways.count >= 1;	^(e2e|negative)_caught_objects$
caught-base-position	clang/src/handlers.cpp	aggregates::member_at(whole, {aggregates::component_step(whole.type, (*positions)[member])});	aggregates::member_at(whole, {aggregates::component_step(whole.type, member)});	^(e2e|negative)_caught_objects$
caught-value-bound	clang/src/handlers.cpp	whole.has_value() ? aggregates::member_at(*whole, leaves[leaf - 1].path) : std::nullopt;	false ? aggregates::member_at(*whole, leaves[leaf - 1].path) : std::nullopt;	^(e2e|negative)_caught_objects$
caught-rethrow-written	clang/src/handlers.cpp	again.value.front() = std::move(*whole);	static_cast<void>(whole);	^(e2e|negative)_caught_objects$
caught-rethrow-base	clang/src/handlers.cpp	const auto base = std::ranges::find(*positions, member);	const auto base = positions->end();	^(e2e|negative)_caught_objects$
caught-rethrow-inside	clang/src/handlers.cpp	if (protected_inside && follows_object(open.handler)) {	if (false && protected_inside && follows_object(open.handler)) {	^(e2e|negative)_caught_objects$
caught-unstated-inside	clang/src/handlers.cpp	if (thrown.value.empty()) {	if (false) {	^(e2e|negative)_caught_objects$
caught-refined	clang/src/handlers.cpp	[](const AggregateLeaf& leaf) { return !leaf.type.refinements.empty(); })	[](const AggregateLeaf& leaf) { return leaf.type.refinements.size() > 99; })	^(e2e|negative)_caught_objects$
caught-destroyed	clang/src/handlers.cpp	!requires_program_destruction(object)) {	(true || !requires_program_destruction(object))) {	^(e2e|negative)_caught_objects$
caught-thrown-list	clang/src/exceptions.cpp	clang_Cursor_isNull(list) == 0 && clang_getCanonicalType(clang_getCursorType(list)).kind == CXType_Record) {	false && clang_getCanonicalType(clang_getCursorType(list)).kind == CXType_Record) {	^(e2e|negative)_caught_objects$
bound-only-references	clang/src/bound_members.cpp	if (members.size() != fields.size()) {	if (false && members.size() != fields.size()) {	^(e2e|negative)_bound_members$
bound-const	clang/src/bound_members.cpp	if (clang_isConstQualifiedType(object) != 0 || clang_isVolatileQualifiedType(object) != 0 ||	if (clang_isVolatileQualifiedType(object) != 0 ||	^(e2e|negative)_bound_members$
bound-delegation	clang/src/bound_members.cpp	if (parts->delegation.has_value()) {	if (false && parts->delegation.has_value()) {	^(e2e|negative)_bound_members$
bound-named-once	clang/src/bound_members.cpp	uses_of(definition, *parameter) != 1) {	uses_of(definition, *parameter) < 1) {	^(e2e|negative)_bound_members$
bound-destructor-only	clang/src/bound_members.cpp	if (clang_getCursorKind(at) != CXCursor_Destructor) {	if (false && clang_getCursorKind(at) != CXCursor_Destructor) {	^(e2e|negative)_bound_members$
bound-clause-member	clang/src/bound_members.cpp	read.node = ParameterRef{kBound - static_cast<std::uint32_t>(*member), bound.spelling};	read.node = ParameterRef{kBound, bound.spelling};	^(e2e|negative)_bound_members$
bound-member-ordinal	clang/src/bound_members.cpp	local.path.front().index == ordinal &&	local.path.front().index <= ordinal &&	^(e2e|negative)_bound_members$
bound-loop	clang/src/constructed_objects.cpp	if (reference || clang_getCursorKind(declaration) != CXCursor_VarDecl || !frames.empty() || !inlines.empty() ||	if (reference || clang_getCursorKind(declaration) != CXCursor_VarDecl || !inlines.empty() ||	^(e2e|negative)_bound_members$
bound-one-variable	clang/src/constructed_objects.cpp	return other.referent == place && clang_equalCursors(other.declaration, declaration) != 0;	return other.referent == place && clang_equalCursors(other.declaration, declaration) == 0;	^(e2e|negative)_bound_members$
bound-aliases	clang/src/destructions.cpp	if (!std::ranges::contains(handed, changed))	if (false && !std::ranges::contains(handed, changed))	^(e2e|negative)_bound_members$
bound-effect-position	clang/src/destructions.cpp	CallEffect{static_cast<std::uint32_t>(step.embedded.size() + member), place.version, place.type});	CallEffect{static_cast<std::uint32_t>(step.embedded.size()), place.version, place.type});	^(e2e|negative)_bound_members$
bound-receiver	clang/src/passed_objects.cpp	const bool binds_only = !bound_members(canonical, refinements).empty();	const bool binds_only = false;	^(e2e|negative)_bound_members$
bound-initializer	clang/src/constructions.cpp	if (std::ranges::any_of(parts->references, [&](const MemberInitializer& bound) {	if (std::ranges::none_of(parts->references, [&](const MemberInitializer& bound) {	^(e2e|negative)_bound_members$
header-erasure-unread-enclosed	compiler/erasure/src/header.cpp	if (written.tokens_on(line) != nullptr && !reading.lines.contains(line)) {	if (false && written.tokens_on(line) != nullptr && !reading.lines.contains(line)) {	^(unit_header_erasure_test|negative_erased_headers)$
header-erasure-directive-kept	compiler/erasure/src/header.cpp	        if (written.directive(line)) {	        if (false && written.directive(line)) {	^(unit_header_erasure_test|e2e_erased_headers|negative_erased_headers)$
header-erasure-unread-word	compiler/erasure/src/header.cpp	if (begins_construct(words[index]) || writes_domain(words, index)) {	if (false && (begins_construct(words[index]) || writes_domain(words, index))) {	^(unit_header_erasure_test|negative_erased_headers)$
header-erasure-macro-definition	compiler/erasure/src/header.cpp	if (begins_construct(tokens[index]) || writes_domain(tokens, index)) {	if (false && (begins_construct(tokens[index]) || writes_domain(tokens, index))) {	^(unit_header_erasure_test|negative_erased_headers)$
header-erasure-line-directive	compiler/erasure/src/header.cpp	if (directive.line_marker) {	if (false && directive.line_marker) {	^(unit_header_erasure_test|negative_erased_headers)$
header-erasure-deletion-keeps-directives	compiler/erasure/src/header.cpp	!header.directive(header.line_of(offset));	true;	^unit_header_erasure_test$
header-erasure-construct-left	compiler/erasure/src/header.cpp	left(span);	(void)span;	^unit_header_erasure_test$
header-erasure-domain-left	compiler/erasure/src/header.cpp	if (after.header.has_value() && tokens[index].file == *after.header && writes_domain(tokens, index)) {	if (false && after.header.has_value() && tokens[index].file == *after.header && writes_domain(tokens, index)) {	^unit_header_erasure_test$
header-erasure-reading-errors	compiler/erasure/src/header.cpp	if (before_engine.has_errors() || after_engine.has_errors()) {	if (false && (before_engine.has_errors() || after_engine.has_errors())) {	^unit_header_erasure_test$
header-erasure-reading-compared	compiler/erasure/src/header.cpp	if (index == expected.size() && index == found.size()) {	if (true || (index == expected.size() && index == found.size())) {	^(unit_header_erasure_test|negative_erased_headers)$
header-erasure-line-compared	compiler/erasure/src/header.cpp	expected[index].line == found[index].line) {	true) {	^unit_header_erasure_test$
header-erasure-cxx-read-first	compiler/driver/src/header_erasure.cpp	if (index == 0) {	if (false && index == 0) {	^negative_erased_headers$
header-erasure-erased-reading-checked	compiler/driver/src/header_erasure.cpp	if (!erasure::check_erased_reading(header, readings[index], *text, engine)) {	if (false && !erasure::check_erased_reading(header, readings[index], *text, engine)) {	^negative_erased_headers$
header-erasure-native-acceptance	compiler/driver/src/header_erasure.cpp	if (accepted.exit_code != 0) {	if (false && accepted.exit_code != 0) {	^negative_erased_headers$
header-erasure-header-itself	compiler/driver/src/header_erasure.cpp	if (std::filesystem::equivalent(header, options.emit_erased_header, same_error) && !same_error) {	if (false && std::filesystem::equivalent(header, options.emit_erased_header, same_error) && !same_error) {	^negative_erased_headers$
header-erasure-reading-dialect	compiler/erasure/src/header.cpp	frontend::lex(given.preprocessed, path, given.dialect)	frontend::lex(given.preprocessed, path)	^unit_header_erasure_test$
cpp98-formal-names	compiler/frontend/src/words.cpp	(cplusplus != 199711 && std::ranges::contains(kSince11, word)) ||	std::ranges::contains(kSince11, word) ||	^unit_words_test$
cpp98-unused-probes	compiler/frontend/src/projection_declarations.cpp	emit_steps(emit_steps, proof.statements, proof_parameters);	ensure_case_helpers(); emit_steps(emit_steps, proof.statements, proof_parameters);	^unit_projection_test$
cpp26-mode-identity	compiler/driver/src/target.cpp	{202400, "2c"},	{202400, "23"},	^conformance_standard_modes$
cpp26-model-binding	resource/models/src/configuration.cpp	return Standard::Cxx26;	return Standard::Cxx23;	^unit_resource_models_test$
cpp26-model-range	resource/models/src/configuration.cpp	if (value == 202400U) {	if (value >= 202400U) {	^unit_resource_models_test$
cpp26-model-replay	resource/models/src/summaries.cpp	Standard::Cxx23, Standard::Cxx26}) {	Standard::Cxx23}) {	^unit_resource_summaries_test$
c-header-standard	compiler/driver/src/header_erasure.cpp	return is_c_standard(argument.substr(argument.find('=') + 1)) == mode.cxx;	return !mode.cxx;	^negative_c_interop$
c-native-driver	compiler/driver/src/driver.cpp	arguments.insert(arguments.begin(), "--driver-mode=gcc");	(void)arguments;	^e2e_c_interop$
c-only-interface	compiler/driver/src/driver.cpp	if (native_only && uses_verification) {	if (false && native_only && uses_verification) {	^negative_c_interop$
c-language-selection	src/lsp/src/compile_commands.cpp	if (file.extension() == ".c" && driver::is_c_standard(options.standard)) {	if (false && file.extension() == ".c" && driver::is_c_standard(options.standard)) {	^lsp_compile_commands_test$
header-erasure-objective-cpp-dialect	compiler/driver/src/header_erasure.cpp	{"Objective-C++", "objective-c++-header", true, frontend::Dialect::ObjectiveCpp},	{"Objective-C++", "objective-c++-header", true, frontend::Dialect::Cpp},	^e2e_erased_headers$
objective-cpp-native-suffix	compiler/driver/src/options.cpp	&& !named_header && !forced_source	&& !named_header && (!forced_source || objective_cpp)	^unit_driver_languages_test$|^negative_objective_cpp$
objective-cpp-header-mode	compiler/driver/src/options.cpp	input.is_header = named_header && !objective_c && !objective_cpp;	input.is_header = named_header;	^unit_driver_languages_test$|^e2e_objective_cpp$
header-erasure-objective-c-dialect	compiler/driver/src/header_erasure.cpp	{"Objective-C", "objective-c-header", false, frontend::Dialect::ObjectiveCpp},	{"Objective-C", "objective-c-header", false, frontend::Dialect::Cpp},	^e2e_erased_headers$
lowering-moves-columns-refused	compiler/frontend/src/projection_refinements.cpp	        if (lowering_moves_columns(stream, refinement.range.span, lowering)) {	        if (false && lowering_moves_columns(stream, refinement.range.span, lowering)) {	^(unit_projection_test|negative_erasure)$
validation-in-proof-syntax-refused	compiler/frontend/src/projection_refinements.cpp	        if (in_ghost || in_proof_syntax) {	        if (false && (in_ghost || in_proof_syntax)) {	^negative_erasure$
declarator-list-ends-clauses	compiler/frontend/src/recognizer_declarators.cpp	nesting == 0 && token.is_punctuator(",")	false && (nesting == 0 && token.is_punctuator(","))	^unit_recognizer_test$
specifier-scope-is-a-name	compiler/frontend/src/recognizer_declarators.cpp	if (next >= tokens.size() || names_a_scope(tokens, index)) {	if (next >= tokens.size()) {	^unit_recognizer_test$|^conformance_words_as_cpp$
specifier-word-scope-is-a-name	compiler/frontend/src/recognizer_declarators.cpp	tokens[index].is_identifier(word) && !names_a_scope(tokens, index);	tokens[index].is_identifier(word) && true;	^unit_recognizer_test$
declarator-attribute-is-no-name	compiler/frontend/src/recognizer_declarators.cpp	is_one_of(tokens[cursor], attributes) &&	false && is_one_of(tokens[cursor], attributes) &&	^unit_recognizer_test$
declarator-asm-is-no-name	compiler/frontend/src/recognizer_declarators.cpp	after.is_identifier("asm") ||	false ||	^unit_recognizer_test$
concept-verified	compiler/frontend/src/recognizer_scan.cpp	(verified_concept || imported)	((verified_concept && false) || imported)	^unit_recognizer_test$
concept-pure	compiler/frontend/src/recognizer_scan.cpp	(pure_concept || imported)	((pure_concept && false) || imported)	^unit_recognizer_test$
concept-imported	compiler/frontend/src/recognizer_scan.cpp	module_import && *module_import < word	false	^unit_recognizer_test$
concept-decltype-auto	compiler/frontend/src/recognizer_scan.cpp	&& !decltype_auto)	&& (!decltype_auto || true))	^unit_recognizer_test$
concept-keep-contract	compiler/frontend/src/recognizer_scan.cpp	!detail::recognizer::is_specification_clause(tokens[next])	true	^unit_recognizer_test$
concept-keep-trailing	compiler/frontend/src/recognizer_scan.cpp	!trailing_return_type(tokens, close + 1, next);	true;	^unit_recognizer_test$
clause-word-statement-prefix	compiler/frontend/src/recognizer_scan.cpp	if (is_one_of(tokens[first], kStatements))	if (false && is_one_of(tokens[first], kStatements))	^unit_recognizer_test$
clause-word-expression-prefix	compiler/frontend/src/recognizer_scan.cpp	if (std::ranges::find(kDeclarator, token.text) == kDeclarator.end() && brackets == 0 && angles == 0)	if (false && std::ranges::find(kDeclarator, token.text) == kDeclarator.end() && brackets == 0 && angles == 0)	^unit_recognizer_test$
clause-word-after-template-header	compiler/frontend/src/recognizer_scan.cpp	tokens[at + 1].is_punctuator("<") && (at == first || !tokens[at - 1].is_punctuator("::")))	false)	^unit_recognizer_test$
clause-word-past-attributes	compiler/frontend/src/recognizer_scan.cpp	const std::size_t head = past_attributes(tokens, index);	const std::size_t head = past_attributes(tokens, index) * 0 + index;	^unit_recognizer_test$
clause-word-template-header	compiler/frontend/src/recognizer_scan.cpp	else if (token.is_punctuator("<") && brackets == 0)	else if (false && brackets == 0)	^unit_recognizer_test$
law-body-error-once	compiler/frontend/src/recognizer_laws.cpp	if (engine.error_count() == errors && (!read || body.statements.empty())) {	if (engine.error_count() >= errors && (!read || body.statements.empty())) {	^unit_recognizer_test$
law-end-at-token	compiler/frontend/src/recognizer_laws.cpp	report(engine, stream, cursor < tokens.size() ? tokens[cursor] : tokens.back(),	report(engine, stream, tokens[index],	^unit_recognizer_test$
verified-clause-tail-at-token	compiler/frontend/src/recognizer_state.hpp	if (body < tokens.size() && !tokens[body].is_punctuator("{") && !tokens[body].is_punctuator("=") &&	if (false && !tokens[body].is_punctuator("{") && !tokens[body].is_punctuator("=") &&	^unit_recognizer_test$
concept-arrow-in-requirement	compiler/frontend/src/recognizer_functions.cpp	tokens[cursor].is_identifier("requires") && templates::constraint_end(tokens, cursor)) {	false && tokens[cursor].is_identifier("requires") && templates::constraint_end(tokens, cursor)) {	^conformance_ordinary_cpp$
ghost-scope-is-a-name	compiler/frontend/src/recognizer_statements.cpp	if (index + 1 >= tokens.size() || (tokens[index + 1].kind != TokenKind::Identifier && !domain)) {	if (index + 1 >= tokens.size() || (tokens[index + 1].kind != TokenKind::Identifier && !domain && !tokens[index + 1].is_punctuator("::"))) {	^unit_recognizer_test$|^conformance_words_as_cpp$
split-scope-is-a-name	compiler/frontend/src/recognizer_statements.cpp	if (names_a_scope(tokens, index)) {	if (false && names_a_scope(tokens, index)) {	^unit_recognizer_test$
contradiction-scope-is-a-name	compiler/frontend/src/recognizer_statements.cpp	if (names_a_scope(tokens, keyword)) {	if (false && names_a_scope(tokens, keyword)) {	^unit_recognizer_test$
specifiers-after-type-decide-nothing	compiler/frontend/src/recognizer_declarators.cpp	(is_one_of(tokens[cursor], kSpecifiersAfterType) || tokens[cursor].is_identifier("explicit"))) {	(false || tokens[cursor].is_identifier("explicit"))) {	^unit_recognizer_test$|^conformance_words_as_cpp$
explicit-has-no-return-type	compiler/frontend/src/recognizer_declarators.cpp	if (tokens[cursor].is_identifier("explicit")) {	if (false && tokens[cursor].is_identifier("explicit")) {	^unit_recognizer_test$
operator-function-is-not-a-type	compiler/frontend/src/recognizer_declarators.cpp	tokens[cursor].is_identifier("operator") ||	false ||	^unit_recognizer_test$|^conformance_words_as_cpp$
alternative-operator-is-not-a-type	compiler/frontend/src/recognizer_declarators.cpp	is_one_of(tokens[cursor], kAlternativeOperators)) {	(false && is_one_of(tokens[cursor], kAlternativeOperators))) {	^unit_recognizer_test$|^conformance_words_as_cpp$
constructor-after-specifiers-recognized	compiler/frontend/src/recognizer_scan.cpp	while (declarator < tokens.size() && (is_one_of(tokens[declarator], kSpecifiersAfterType) ||	while (declarator < tokens.size() && (false ||	^unit_recognizer_test$
loop-body-declaration-left-to-cpp	compiler/frontend/src/recognizer_statements.cpp	if (written.size() == 1 && declaration_follows &&	if (false && written.size() == 1 && declaration_follows &&	^unit_recognizer_test$|^conformance_words_as_cpp$
loop-declaration-needs-a-declarator	compiler/frontend/src/recognizer_statements.cpp	parenthesized_declarator(tokens, written[0].keyword + 1, written[0].close) &&	(true || parenthesized_declarator(tokens, written[0].keyword + 1, written[0].close)) &&	^unit_recognizer_test$
loop-body-statement-is-no-initializer	compiler/frontend/src/recognizer_statements.cpp	!holds_a_statement(tokens, cursor, body_close)) {	(true || !holds_a_statement(tokens, cursor, body_close))) {	^unit_recognizer_test$
where-after-operator-is-cpp	compiler/frontend/src/recognizer_laws.cpp	before.kind == TokenKind::Punctuator && !before.is_punctuator("=") &&	false && before.kind == TokenKind::Punctuator && !before.is_punctuator("=") &&	^unit_recognizer_test$|^conformance_words_as_cpp$
law-whole-declaration	compiler/frontend/src/recognizer_laws.cpp	engine.error_count() != before	false && engine.error_count() != before	^unit_recognizer_test$
law-clause-has-tokens	compiler/frontend/src/recognizer_laws.cpp	clause_close == cursor + 2	clause_close < cursor + 2	^unit_recognizer_test$
proof-has-proposition	compiler/frontend/src/recognizer_proofs.cpp	proves_close == proves + 2	proves_close < proves + 2	^unit_recognizer_test$
contract-measure-last	compiler/frontend/src/recognizer.cpp	if (std::ranges::contains(seen, ClauseKind::Decreases)) {	if (false) {	^unit_recognizer_test$
function-invariant-entry	compiler/elaboration/src/elaborate_contracts.cpp	ordinary = conjoin(std::move(ordinary), std::move(*expected));	(void)ordinary;	^e2e_contract_boundaries$
function-invariant-exit	compiler/elaboration/src/elaborate_contracts.cpp	parts.emplace_back(std::move(*exit), postcondition_location);	(void)exit;	^negative_contract_boundaries$
wp-result-substitution	compiler/obligations/src/contracts_build.cpp	goal = kernel::instantiate(goal, assignment->value);	(void)assignment;	^e2e_contract_boundaries$
override-capability-place	compiler/obligations/src/contracts_overrides.cpp	positions[index] != required.place.root.id || given.kind != required.kind ||	given.kind != required.kind ||	^negative_contract_boundaries$
override-capability-extent	compiler/obligations/src/contracts_overrides.cpp	positions[count->parameter] == needed->parameter;	true;	^negative_contract_boundaries$
override-capability-guard	compiler/obligations/src/contracts_overrides.cpp	(given.nullable && !required.nullable) || given.extent.size() != required.extent.size())	given.extent.size() != required.extent.size())	^negative_contract_boundaries$
virtual-initializer-complete	clang/src/constructors.cpp	!declared_final(clang_getCursorDefinition(record)))	false)	^negative_multiple_inheritance$
virtual-unwind-identity	clang/src/destructions.cpp	declared_part = clang_getCanonicalCursor(clang_getTypeDeclaration(shared));	declared_part = clang_getNullCursor();	^e2e_contract_boundaries$
intermediate-destructor-cleanup	clang/src/destructions.cpp	if (std::ranges::any_of(*virtuals, requires_program_destruction))	if (false)	^negative_contract_boundaries$
base-pointer-origin	clang/src/base_subobjects.cpp	if (!base_upcast(target, object))	if (false && !base_upcast(target, object))	^negative_contract_boundaries$
fixed-function-immutable	clang/src/call_objects.cpp	pointer.kind != CXType_Pointer || !clang_isConstQualifiedType(pointer) ||	pointer.kind != CXType_Pointer ||	^negative_subset_boundaries$
cast-integer-identity	clang/src/refused_casts.cpp	!clang_equalTypes(clang_getUnqualifiedType(origin), clang_getUnqualifiedType(target))	false	^negative_subset_boundaries$
union-active-field	clang/src/aggregate_values.cpp	members.empty() || !clang_equalCursors(members.front(), field)	members.empty()	^negative_subset_boundaries$
asm-clobber-refusal	clang/src/refused_constructs.cpp	clang_Cursor_getGCCAssemblyNumClobbers(statement) != 0	false	^negative_subset_boundaries$
asm-volatile-purity	clang/src/static_storage.cpp	if (clang_getCursorKind(body) == CXCursor_GCCAsmStmt)	if (false)	^negative_subset_boundaries$
scalar-delete-kind	clang/src/scalar_lifetimes.cpp	return count == i + 2 && at(i) == "delete" && clang_getTokenKind(tokens[i + 1]) == CXToken_Identifier;	return at(i) == "delete";	^negative_subset_boundaries$
scalar-placement-overload	clang/src/scalar_lifetimes.cpp	!standard_placement(statement)	(static_cast<void>(standard_placement(statement)), false)	^negative_subset_boundaries$
coroutine-suspend	clang/src/coroutines.cpp	!returns_false(method_body(suspend, record, "await_suspend", 1, signature))	false	^negative_subset_boundaries$
coroutine-completion	clang/src/coroutines.cpp	!children_of(*body).empty() ||	false ||	^negative_subset_boundaries$
module-bmi-evidence	clang/src/bridge.cpp	local ? definition : cursor	(local || !clang_Cursor_isNull(definition)) ? definition : cursor	^negative_subset_boundaries$
rtti-identity	clang/src/base_subobjects.cpp	return (clang_equalCursors(*left, *right) != 0) == (op == "operator==");	return op == "operator==";	^negative_contract_boundaries$
rtti-effective-mode	compiler/driver/src/target.cpp	if (!rtti)	if (false)	^negative_objective_cpp_interfaces$
exceptions-effective-mode	compiler/driver/src/target.cpp	if (!exceptions)	if (false)	^negative_objective_cpp_interfaces$
rtti-public-bases	clang/src/base_subobjects.cpp	|| !walk.public_bases)	|| false)	^e2e_rtti$
rtti-result	clang/src/base_subobjects.cpp	return contains(target);	return !contains(target);	^e2e_rtti$
rtti-typed-null	clang/src/base_subobjects.cpp	if (clang_getCursorKind(*address) == CXCursor_CXXNullPtrLiteralExpr)	if (false)	^e2e_rtti$
rtti-named-class	clang/src/base_subobjects.cpp	token != "const" && token != "volatile"	token != "*" && token != "const" && token != "volatile"	^e2e_rtti$
rtti-null-dereference	clang/src/base_subobjects.cpp	if (object && !clang_Cursor_isNull(*object))	if (object && clang_Cursor_isNull(*object))	^e2e_verified_observations$
module-export-discovery	clang/src/collect.cpp	current.exports = true;	current.exports = false;	^e2e_named_modules$
module-import-visible	clang/src/collect.cpp	*current.imports = true;	*current.imports = false;	^negative_module_exports$
module-import-overrides	clang/src/dispatch.cpp	if (imports_ && !declared_final(method)	if (false && imports_ && !declared_final(method)	^negative_module_exports$
module-export-proof-text	clang/src/proof_instantiation.cpp	if (kind_of(root) == CXCursor_TranslationUnit) {	if (false && kind_of(root) == CXCursor_TranslationUnit) {	^negative_module_exports$
index-guarded-domain	compiler/obligations/src/generate.cpp	std::optional<kernel::Proposition> guard = std::move(domain);	std::optional<kernel::Proposition> guard;	^e2e_dependent_applications$
clause-result-capture	compiler/obligations/src/generate_propositions.cpp	relocate_quantifiers(relocated, parameter_count - extra, extra)	relocate_quantifiers(relocated, parameter_count - extra, 0)	^unit_quantified_propositions_test$
clause-index-domain	compiler/obligations/src/contracts_membership.cpp	const auto& guards = applications ? *applications->guards : program.guarded;	const auto& guards = program.guarded;	^e2e_dependent_applications$
contract-valid-order	compiler/frontend/src/recognizer_state.hpp	if (!ordered && refuse_unsupported) {	if (false && !ordered && refuse_unsupported) {	^unit_recognizer_test$
contract-clause-has-tokens	compiler/frontend/src/recognizer_functions.cpp	clause_close == cursor + 2	clause_close < cursor + 2	^unit_recognizer_test$
contract-loop-clause-order	compiler/frontend/src/recognizer_statements.cpp	ordered.push_back(decreases);	(void)decreases;	^unit_recognizer_test$
contract-loop-invalid	compiler/frontend/src/recognizer_statements.cpp	if (!check_clause_sequence(ordered, engine)) {	if (!check_clause_sequence(ordered, engine) && false) {	^unit_recognizer_test$
contract-measure-admissible	compiler/frontend/src/recognizer.cpp	accepted = {ClauseKind::Expects, ClauseKind::Invariant, ClauseKind::Ensures, ClauseKind::Decreases};	accepted = {ClauseKind::Expects, ClauseKind::Invariant, ClauseKind::Ensures};	^unit_draft_recognition_test$
contract-rewrite-conditional	compiler/automation/src/arithmetic_rewriting.cpp	proof = by_conditional(current);	proof = std::nullopt;	^e2e_verified_calls$
symmetry-binder	compiler/automation/src/arithmetic_rewriting.cpp	k::shift(equality.rhs, 1), variable(0)	equality.rhs, variable(0)	^(unit_arithmetic_test|e2e_rewritten_proof)$
symmetry-sides	compiler/automation/src/arithmetic_rewriting.cpp	std::swap(equality.lhs, equality.rhs);	(void)equality;	^(unit_arithmetic_test|e2e_rewritten_proof)$
symmetry-replay	compiler/automation/src/arithmetic_rewriting.cpp	steps.clear();	(void)steps;	^(unit_arithmetic_test|e2e_rewritten_proof)$
symmetry-expand	compiler/automation/src/arithmetic_rewriting.cpp	if (rewrite(current, known, steps)) {	if (false) {	^(unit_arithmetic_test|e2e_rewritten_proof)$
symmetry-normalize	compiler/automation/src/arithmetic_rewriting.cpp	if (definitional(current))	if (false)	^(unit_arithmetic_test|e2e_rewritten_proof)$
symmetry-order	compiler/automation/src/arithmetic_rewriting.cpp	proof = by_arithmetic(current);	proof = std::nullopt;	^(unit_arithmetic_test|e2e_rewritten_proof)$
ghost-warning-only-in-verified-body	compiler/frontend/src/recognizer_settle.cpp	if (!in_verified_body(written.keyword)) {	if (false && !in_verified_body(written.keyword)) {	^unit_recognizer_test$|^conformance_words_as_cpp$|^e2e_ghost_state$
unsafe-warning-only-where-meant	compiler/frontend/src/recognizer_settle.cpp	if (in_verified_body(written.keyword) ||	if (true || in_verified_body(written.keyword) ||	^unit_recognizer_test$|^conformance_words_as_cpp$
unsafe-warning-for-a-statement-block	compiler/frontend/src/recognizer_settle.cpp	holds_a_statement(tokens, written.keyword + 1, written.terminator)) {	(false && holds_a_statement(tokens, written.keyword + 1, written.terminator))) {	^unit_recognizer_test$
module-import-may-name-any-word	compiler/frontend/src/recognizer_state.hpp	return module_import;	return false ? module_import : std::nullopt;	^unit_recognizer_test$|^conformance_words_as_cpp$
module-import-detected	compiler/frontend/src/recognizer_statements.cpp	if (begins && (next.kind == TokenKind::Identifier || next.is_punctuator(":") || next.is_punctuator("<") ||	if (false && begins && (next.kind == TokenKind::Identifier || next.is_punctuator(":") || next.is_punctuator("<") ||	^unit_recognizer_test$|^conformance_words_as_cpp$
module-import-begins-a-declaration	compiler/frontend/src/recognizer_statements.cpp	const bool begins = at == 0 || tokens[at - 1].is_punctuator(";") || tokens[at - 1].is_punctuator("}") ||	const bool begins = true || at == 0 || tokens[at - 1].is_punctuator(";") || tokens[at - 1].is_punctuator("}") ||	^unit_recognizer_test$
cppl-warnings-silenced-by-w	compiler/driver/src/driver.cpp	if (silenced && diagnostic.severity == diagnostics::Severity::Warning) {	if (false && silenced && diagnostic.severity == diagnostics::Severity::Warning) {	^conformance_words_as_cpp$
cppl-errors-never-silenced	compiler/driver/src/driver.cpp	diagnostic.severity == diagnostics::Severity::Warning) {	true) {	^conformance_words_as_cpp$
mem-initializers-hold-no-clause	compiler/frontend/src/recognizer_declarators.cpp	if (nesting == 0 && token.is_punctuator(":")) {	if (false && nesting == 0 && token.is_punctuator(":")) {	^unit_recognizer_test$|^conformance_words_as_cpp$
trailing-return-names-its-type	compiler/frontend/src/recognizer_declarators.cpp	if (nesting == 0 && !awaiting_return_type && !tokens[cursor - 1].is_punctuator("::") &&	if (nesting == 0 && (true || !awaiting_return_type) && !tokens[cursor - 1].is_punctuator("::") &&	^unit_recognizer_test$|^conformance_words_as_cpp$
qualified-clause-word-is-a-name	compiler/frontend/src/recognizer_declarators.cpp	!tokens[cursor - 1].is_punctuator("::") &&	(true || !tokens[cursor - 1].is_punctuator("::")) &&	^unit_recognizer_test$|^conformance_words_as_cpp$
statement-keyword-is-no-declarator	compiler/frontend/src/recognizer_declarators.cpp	tokens[index].is_identifier("decltype") || is_one_of(tokens[index], kOperandKeywords);	tokens[index].is_identifier("decltype") || (false && is_one_of(tokens[index], kOperandKeywords));	^unit_recognizer_test$|^conformance_words_as_cpp$
declarator-past-template-arguments	compiler/frontend/src/recognizer_declarators.cpp	next = *arguments;	next = cursor + 1;	^(unit_recognizer_test|negative_bracketed_declarators)$
declarator-past-attributes	compiler/frontend/src/recognizer_declarators.cpp	cursor = past_attributes(tokens, next);	cursor = next;	^(unit_recognizer_test|negative_bracketed_declarators)$
declarator-parameters-past-attributes	compiler/frontend/src/recognizer_declarators.cpp	std::size_t at = past_attributes(tokens, declarator_id_end(tokens, name));	std::size_t at = declarator_id_end(tokens, name);	^(unit_recognizer_test|negative_bracketed_declarators)$
declarator-specialization-arguments	compiler/frontend/src/recognizer_declarators.cpp	return templates::list_end(tokens, end).value_or(end);	return end;	^(unit_recognizer_test|negative_bracketed_declarators)$
declarator-enclosed-name	compiler/frontend/src/recognizer_declarators.cpp	enclosed = enclosed_name(tokens, cursor); enclosed.has_value()) {	enclosed = enclosed_name(tokens, cursor); enclosed.has_value() && token.is_punctuator("[")) {	^(unit_recognizer_test|negative_bracketed_declarators)$
declarator-enclosed-qualified-name	compiler/frontend/src/recognizer_declarators.cpp	name = tokens[past + 1].is_identifier("template") ? past + 2 : past + 1;	return std::nullopt;	^unit_recognizer_test$
return-type-before-enclosed-name	compiler/frontend/src/recognizer_declarators.cpp	after.is_punctuator("&&") || enclosed_name(tokens, cursor).has_value();	after.is_punctuator("&&");	^(unit_recognizer_test|negative_bracketed_declarators)$
global-scope-follows-a-type	compiler/frontend/src/recognizer_declarators.cpp	tokens[previous].kind != TokenKind::Identifier || is_keyword(tokens[previous])) {	tokens[previous].kind != TokenKind::Identifier) {	^(unit_recognizer_test|negative_bracketed_declarators)$
qualified-name-states-a-template	compiler/frontend/src/recognizer_declarators.cpp	start > 1 && tokens[start - 1].is_identifier("template") ? start - 2 : start - 1;	start - 1;	^unit_recognizer_test$
explicit-condition-names-nothing	compiler/frontend/src/recognizer_declarators.cpp	"delete", "explicit", "for"	"delete", "for"	^unit_recognizer_test$
explicit-condition-read-back	compiler/frontend/src/recognizer.cpp	tokens[scan - 1].is_identifier("explicit"));	false);	^(unit_recognizer_test|negative_bracketed_declarators)$
explicit-condition-is-no-type	compiler/frontend/src/recognizer_state.hpp	if (tokens[specifier].is_identifier("explicit") && tokens[specifier + 1].is_punctuator("(")) {	if (false && tokens[specifier].is_identifier("explicit") && tokens[specifier + 1].is_punctuator("(")) {	^unit_recognizer_test$
scope-head-operands	compiler/frontend/src/recognizer_statements.cpp	return *open > 0 && is_one_of(tokens[*open - 1], words) ? std::optional{*open - 1} : std::nullopt;	return (static_cast<void>(words), std::nullopt);	^(unit_recognizer_test|negative_bracketed_declarators)$
scope-head-is-no-function	compiler/frontend/src/recognizer_statements.cpp	return *open > 0 && is_one_of(tokens[*open - 1], words) ? std::optional{*open - 1} : std::nullopt;	return (static_cast<void>(words), open);	^unit_recognizer_test$
scope-head-template-arguments	compiler/frontend/src/recognizer_statements.cpp	return detail::templates::list_start(tokens, close, kMaxSpecifierTokens);	return std::nullopt;	^(unit_recognizer_test|negative_bracketed_declarators)$
loop-keyword-is-no-declarator	compiler/frontend/src/recognizer_statements.cpp	tokens[cursor].kind != TokenKind::Identifier || is_keyword(tokens[cursor])) {	tokens[cursor].kind != TokenKind::Identifier) {	^(unit_recognizer_test|negative_bracketed_declarators)$
instantiation-arguments-stated	compiler/frontend/src/recognizer_functions.cpp	past > arguments && !tokens[arguments + 1].is_punctuator(">");	past > arguments;	^(unit_recognizer_test|unit_projection_test)$
instantiation-declared-type	compiler/frontend/src/recognizer_functions.cpp	if (start == *name) {	if (start == *name && end == 0) {	^(unit_recognizer_test|unit_projection_test|negative_bracketed_declarators)$
instantiation-refined-argument-read	compiler/frontend/src/projection_paths.cpp	if (!verified_here || !instantiation.states_arguments) {	if (!verified_here || true) {	^(unit_projection_test|negative_bracketed_declarators)$
instantiation-deduced-unreferenced	compiler/frontend/src/projection_paths.cpp	if (!verified_here || !instantiation.states_arguments) {	if (!verified_here) {	^(unit_projection_test|negative_bracketed_declarators)$
instantiation-written-position	compiler/frontend/src/projection_paths.cpp	reference += at_written_position(stream, instantiation.id_expression);	reference.copy(stream, instantiation.id_expression);	^(unit_projection_test|negative_bracketed_declarators)$
instantiation-is-no-storage	clang/src/collect.cpp	if (kind == CXCursor_VarDecl && !generated_name(cursor, *collector.selection))	if (kind == CXCursor_VarDecl)	^negative_bracketed_declarators$
split-helper-is-no-function	clang/src/collect.cpp	(kind != CXCursor_FunctionDecl || clang_Cursor_getNumTemplateArguments(cursor) <= 0)	clang_Cursor_getNumTemplateArguments(cursor) <= 0	^e2e_case_split$
split-helper-parameter-name	compiler/frontend/src/projection_paths.cpp	const std::string subject = options.generated_prefix + "subject";	const std::string subject = "T";	^e2e_case_split$
split-helper-before-specifiers	compiler/frontend/src/projection_paths.cpp	verified.template_header.length != 0 ? verified.template_header.offset : verified.declaration_offset;	verified.template_header.length != 0 ? verified.template_header.offset : verified.keyword.offset;	^e2e_case_split$
split-helper-instantiates-nothing	clang/src/proof_instantiation.cpp	if (!matches(name) || generated_name(name)) {	if (!matches(name)) {	^e2e_case_split$
measure-past-template-arguments	compiler/frontend/src/recognizer.cpp	detail::templates::arguments_end(tokens, at, last, condition)) {	detail::templates::arguments_end(tokens, last, at, condition)) {	^(unit_recognizer_test|negative_bracketed_declarators)$
measure-condition-compares	compiler/frontend/src/recognizer.cpp	detail::templates::arguments_end(tokens, at, last, condition)) {	detail::templates::arguments_end(tokens, at, last, condition && last == 0)) {	^unit_recognizer_test$
second-measure-is-a-component	compiler/frontend/src/recognizer.cpp	return kind == ClauseKind::Decreases	return kind == ClauseKind::Decreases && conclusion && !conclusion	^(unit_recognizer_test|negative_written_proofs)$
proof-term-template-arguments	compiler/frontend/src/recognizer_proofs.cpp	index = detail::templates::arguments_end(tokens, index, close, true)	index = detail::templates::arguments_end(tokens, close, index, true)	^(unit_recognizer_test|negative_bracketed_declarators)$
proof-terms-may-compare	compiler/frontend/src/recognizer_proofs.cpp	index = detail::templates::arguments_end(tokens, index, close, true)	index = detail::templates::arguments_end(tokens, index, close, false)	^unit_recognizer_test$
arguments-before-a-name	compiler/frontend/src/template_headers.cpp	if (next.kind != TokenKind::Punctuator) {	if (next.kind == TokenKind::EndOfFile) {	^(unit_recognizer_test|negative_bracketed_declarators)$
arguments-before-an-operand	compiler/frontend/src/template_headers.cpp	if (std::ranges::find(operands, next.text) == operands.end()) {	if (true || std::ranges::find(operands, next.text) == operands.end()) {	^(unit_recognizer_test|negative_bracketed_declarators)$
arguments-hold-a-condition	compiler/frontend/src/template_headers.cpp	return comparisons || condition ? std::nullopt : past;	return comparisons || (condition && end == 0) ? std::nullopt : past;	^unit_recognizer_test$
arguments-of-a-cast	compiler/frontend/src/template_headers.cpp	(open > 0 && recognizer::is_one_of(tokens[open - 1], casts))) {	(open > 0 && end == 0 && recognizer::is_one_of(tokens[open - 1], casts))) {	^unit_recognizer_test$
arguments-with-a-type	compiler/frontend/src/template_headers.cpp	} else if (recognizer::is_type_keyword(tokens[at]) && !opens(tokens[at + 1])) {	} else if (end == 0 && recognizer::is_type_keyword(tokens[at]) && !opens(tokens[at + 1])) {	^unit_recognizer_test$
arguments-with-a-conversion	compiler/frontend/src/template_headers.cpp	} else if (recognizer::is_type_keyword(tokens[at]) && !opens(tokens[at + 1])) {	} else if (recognizer::is_type_keyword(tokens[at])) {	^unit_recognizer_test$
call-capability-kind	compiler/obligations/src/contracts_evaluation.cpp	return (candidate.kind == required.kind || range) &&	return (true || range) &&	^negative_memory_capabilities$
call-capability-pointer	compiler/obligations/src/contracts_evaluation.cpp	candidate.place.root.id == passed->parameter && (!candidate.nullable || required.nullable) &&	(true || candidate.place.root.id == passed->parameter) && (!candidate.nullable || required.nullable) &&	^negative_memory_capabilities$
call-capability-extent	compiler/obligations/src/contracts_evaluation.cpp	if (!required.extent.empty()) {	if (false && !required.extent.empty()) {	^negative_memory_capabilities$
memory-assumption-trusted-only	compiler/elaboration/src/elaborate_contracts.cpp	    if (!declaration.trusted) {	    if (false && !declaration.trusted) {	^negative_trusted_dependencies$
trusted-proof-conflict	compiler/obligations/src/generate_written_proofs.cpp	if (obligation.trusted) {	if (false) {	^e2e_trusted_assumptions$
memory-use-kind	compiler/obligations/src/contracts_conditions.cpp	grant.kind != supplied.kind || grant.nullable	grant.nullable	^e2e_trusted_assumptions$
memory-use-subject	compiler/obligations/src/contracts_conditions.cpp	use.arguments[position] != grant.place.root.id ||	false ||	^e2e_trusted_assumptions$
memory-use-premise	compiler/obligations/src/contracts_conditions.cpp	if (law->premise) {	if (false && law->premise) {	^e2e_trusted_assumptions$
memory-use-transitive	compiler/obligations/src/trust.cpp	changed = memory[index].emplace(site, std::move(inherited)).second || changed;	changed = (false && memory[index].emplace(site, std::move(inherited)).second) || changed;	^e2e_trusted_assumptions$
memory-use-export	compiler/obligations/src/interface.cpp	for (const auto& use : claim.memory_uses) {	for (const auto& use : claim.memory_uses) { if (!use.name.empty()) continue;	^e2e_trusted_assumptions$
memory-law-evidence-name	compiler/elaboration/src/elaborate_statements.cpp	(trusted || memory != 0)	(trusted || false)	^negative_trusted_dependencies$
memory-law-overload-count	compiler/elaboration/src/elaborate_statements.cpp	candidates.laws.size() > 1	(candidates.laws.size() > 1 && memory < 2)	^negative_trusted_dependencies$
evidence-proof-scope	compiler/frontend/src/namespaces.cpp	detail::spells(namespace_path(syntax, proof.name_span.offset), around, names)	true	^negative_named_laws$
evidence-law-scope	compiler/frontend/src/namespaces.cpp	detail::spells(namespace_path(syntax, law.name_span.offset), around, names)	true	^negative_named_laws$
evidence-qualified-hypothesis	compiler/elaboration/src/elaborate_statements.cpp	statement.evidence_scope.empty() && assumed[position - 1]	assumed[position - 1]	^negative_named_laws$
evidence-shadowed-namespace	compiler/frontend/src/namespaces.cpp	if (!names.empty() && std::ranges::any_of(syntax.namespaces,	if (false && !names.empty() && std::ranges::any_of(syntax.namespaces,	^negative_named_laws$
memory-law-index-domain	compiler/obligations/src/generate.cpp	program, definitions, assumption.parameters, assumption.dependent_parameters, std::move(body));	program, definitions, assumption.parameters, {}, std::move(body));	^e2e_trusted_assumptions$
memory-law-index-defined	compiler/obligations/src/generate.cpp	extent_obligations.push_back(std::move(domain));	static_cast<void>(domain);	^e2e_trusted_assumptions$
verified-specifier-span	compiler/frontend/src/recognizer_state.hpp	verified.keyword = tokens[index].span;	verified.keyword = source::ByteSpan{tokens[specifiers_start(tokens, index)].span.offset, tokens[index].span.end() - tokens[specifiers_start(tokens, index)].span.offset};	^e2e_erasure_equivalence$
unsafe-block-havoc	clang/src/unsafe_calls.cpp	const std::vector<std::size_t> reached = unsafe_reach(state);	const std::vector<std::size_t> reached;	^negative_unsafe_boundary$
unsafe-names-escape	clang/src/body_entry.cpp	lowering.escaped.insert(named);	(void)named;	^negative_unsafe_boundary$
unsafe-revokes-capabilities	clang/src/unsafe_calls.cpp	state.revoked = run;	static_cast<void>(run);	^negative_unsafe_boundary$
capability-rechecked-on-reuse	clang/src/formed_places.cpp	rejection = capability_refusal(state, spelled, required);	if (existing) { return existing; } rejection = capability_refusal(state, spelled, required);	^negative_unsafe_boundary$|^negative_memory_capabilities$
capability-reuse-callable-position	clang/src/formed_places.cpp	granted_capability(state, signature.position(static_cast<std::size_t>(at - parameters.begin())),	granted_capability(state, static_cast<std::uint32_t>(at - parameters.begin()),	^e2e_memory_capabilities$
capability-first-object-bound	clang/src/lowering.cpp	if (stated.extent.empty()) {	if (true) {	^negative_memory_capabilities$
capability-reuse-bound	clang/src/formed_places.cpp	} else if (owed.empty() || !same_term(owed.front(), bounds->extents.front())) {	} else if (false && (owed.empty() || !same_term(owed.front(), bounds->extents.front()))) {	^negative_memory_capabilities$
capability-one-object-end	clang/src/formed_places.cpp	region_constant(1, access.object)	region_constant(2, access.object)	^negative_verified_storage$
capability-one-object-start	clang/src/formed_places.cpp	region_constant(1, access.object)	region_constant(0, access.object)	^e2e_nullable_capabilities$
capability-literal-index	clang/src/formed_places.cpp	region_constant(taken.index, access.object)	region_constant(0, access.object)	^negative_selected_elements$
capability-index-domain	clang/src/formed_places.cpp	result.type.width = 32;	result.type.width = 8;	^e2e_nullable_capabilities$
capability-receiver-bound	clang/src/formed_places.cpp	if (!access.indexes_region) {	if (false && !access.indexes_region) {	^negative_memory_capabilities$
capability-empty-receiver-bound	clang/src/formed_places.cpp	if (receiver->leaves.empty() && !reach_pointee(state, object->access, Capability::Kind::Readable, terms)) {	if (false) {	^negative_memory_capabilities$
base-list-destroyed-base	clang/src/declarations.cpp	convert_type(base, 0, ReferenceModel::Opaque, refinements, DestructorModel::Scoped);	convert_type(base, 0, ReferenceModel::Opaque, refinements);	^negative_constructor_adversarial$
variant-emplace-index	clang/src/sum_recognition.cpp	return *index + 1;	return 1;	^negative_sum_type_operations$
variant-emplace-unique	clang/src/sum_recognition.cpp	found = static_cast<std::uint32_t>(position) + 1;	return static_cast<std::uint32_t>(position) + 1;	^negative_sum_type_operations$
variant-named-cv	clang/src/sum_recognition.cpp	const CXType target = clang_getCanonicalType(wanted);	const CXType target = value_type(wanted);	^negative_sum_type_operations$
sum-payload-destroyed	clang/src/sum_types.cpp	if (destroys_program_object(payload_type(	if (false && destroys_program_object(payload_type(	^negative_sum_type_operations$
parameter-destroyed	clang/src/body_entry.cpp	if (clang_getArrayElementType(passed).kind == CXType_Invalid && destroys_program_object(passed)) {	if (false && clang_getArrayElementType(passed).kind == CXType_Invalid && destroys_program_object(passed)) {	^negative_struct_values$
variant-destructor-all-alternatives	clang/src/types.cpp	if (!modeled_element(clang_Type_getTemplateArgumentAsType(type, static_cast<unsigned>(i))))	if (i == 0 && !modeled_element(clang_Type_getTemplateArgumentAsType(type, static_cast<unsigned>(i))))	^negative_struct_values$
destroyed-library-payload	clang/src/types.cpp	if (destroys_program_object(clang_Type_getTemplateArgumentAsType(type, static_cast<unsigned>(at)),	if (false && destroys_program_object(clang_Type_getTemplateArgumentAsType(type, static_cast<unsigned>(at)),	^negative_struct_values$
destroyed-sequence-elements	clang/src/library_destruction.cpp	return owning->allocator != at && runs(clang_Type_getTemplateArgumentAsType(type, at));	return owning->name != "vector" && owning->allocator != at && runs(clang_Type_getTemplateArgumentAsType(type, at));	^negative_struct_values$
destroyed-provided	clang/src/types.cpp	if (has_user_provided_destructor(clang_getCursorDefinition(declaration))) {	if (false && has_user_provided_destructor(clang_getCursorDefinition(declaration))) {	^negative_struct_values$
destroyed-parts	clang/src/types.cpp	std::ranges::any_of(parts, [&](CXType part) { return destroys_program_object(part, depth + 1); });	(false && std::ranges::any_of(parts, [&](CXType part) { return destroys_program_object(part, depth + 1); }));	^negative_struct_values$
destroyed-parameter-followed	clang/src/body_entry.cpp	if (candidates[index].sequence.has_value() || lowering.scheduled(candidates[index].declaration)) {	if (candidates[index].sequence.has_value()) {	^e2e_passed_objects$
passed-object-verified-callee	clang/src/passed_objects.cpp	!std::ranges::contains(*signature.verified, physical_offset(clang_getCanonicalCursor(callee)))) {	false) {	^negative_struct_values$
passed-object-exposed-arguments	clang/src/body_entry.cpp	std::ranges::move(passing, std::back_inserter(function.exposed_calls));	passing.clear();	^negative_struct_values$
aggregate-part-initialized	clang/src/passed_objects.cpp	lowering.throwing_sites(elements[index], false, false, found, 0);	if (index > elements.size()) lowering.throwing_sites(elements[index], false, false, found, 0);	^negative_struct_values$
aggregate-part-element	clang/src/passed_objects.cpp	return index != 0 && destroys_program_object(clang_getArrayElementType(type));	return false;	^negative_struct_values$
aggregate-part-base	clang/src/passed_objects.cpp	static_cast<std::vector<CXType>*>(data)->push_back(clang_getCursorType(base));	if (data == nullptr) static_cast<std::vector<CXType>*>(data)->push_back(clang_getCursorType(base));	^negative_struct_values$
passed-object-other-arguments	clang/src/passed_objects.cpp	if (other == index || clang_Cursor_isNull(evaluated) != 0) {	if (other != index || clang_Cursor_isNull(evaluated) != 0) {	^negative_struct_values$
passed-object-temporary-kept	clang/src/passed_objects.cpp	if (!names && !passed) {	if (!names && !passed && false) {	^negative_(struct_values|sequence_generations)$
passed-object-no-temporary	clang/src/passed_objects.cpp	initializing.push_back(call_argument(cursor, callee, index));	static_cast<void>(index);	^e2e_passed_objects$
library-destruction-allocator	clang/src/library_destruction.cpp	!library_template(clang_Type_getTemplateArgumentAsType(type, *owning->allocator), "allocator"))) {	false)) {	^negative_struct_values$
library-destruction-deleter	clang/src/library_destruction.cpp	if (arguments != 2 || !library_template(clang_Type_getTemplateArgumentAsType(type, 1), "default_delete")) {	if (arguments != 2) {	^negative_struct_values$
library-destruction-overridden	clang/src/library_destruction.cpp	return found.deallocates || (found.overridable && !last);	return found.deallocates || (found.overridable && !last && false);	^negative_struct_values$
library-destruction-deallocation	clang/src/library_destruction.cpp	return found.deallocates || (found.overridable && !last);	return found.overridable && !last;	^negative_struct_values$
library-destruction-elements	clang/src/library_destruction.cpp	return owning->allocator != at && runs(clang_Type_getTemplateArgumentAsType(type, at));	return owning->allocator != at && owning->allocator == at && runs(clang_Type_getTemplateArgumentAsType(type, at));	^negative_struct_values$
library-destruction-owned	clang/src/library_destruction.cpp	return runs(owned) || (owned.kind == CXType_Record && deletes_by_program(owned));	return owned.kind == CXType_Record && deletes_by_program(owned);	^negative_struct_values$
asserting-attribute-type	clang/src/asserting_attributes.cpp	.ends_with("__attribute__((noreturn))")	.starts_with("__attribute__((noreturn))")	^negative_verified_functions$
assumed-storage-restrict-object	clang/src/asserting_attributes.cpp	if (restrict_qualified(declaration) || 	if (	^negative_assumed_storage$
assumed-storage-restrict-parameter	clang/src/asserting_attributes.cpp	 || std::ranges::any_of(parameters_of(declaration), restrict_qualified)	 || false	^negative_assumed_storage$
assumed-storage-restrict-body	clang/src/assumed_storage.cpp	if (restrict_qualified(declaration)) {	if (false && restrict_qualified(declaration)) {	^negative_assumed_storage$
assumed-storage-better-alignment	clang/src/assumed_storage.cpp	return own > 0 && clang_Type_getAlignOf(designated) > own;	return own < 0 && clang_Type_getAlignOf(designated) > own;	^negative_assumed_storage$
assumed-storage-any-other-alignment	clang/src/assumed_storage.cpp	return own > 0 && clang_Type_getAlignOf(designated) > own;	return own > 0 && clang_Type_getAlignOf(designated) != own;	^negative_assumed_storage$
assumed-storage-template-argument	clang/src/assumed_storage.cpp	if (better_aligned(argument)) {	if (false && better_aligned(argument)) {	^negative_assumed_storage$
assumed-storage-align-value-alias	clang/src/assumed_storage.cpp	        if (has_attribute(declaration, "align_value")) {	        if (false && has_attribute(declaration, "align_value")) {	^negative_assumed_storage$
assumed-storage-signature	clang/src/asserting_attributes.cpp	name.has_value() ? std::nullopt : assumed_alignment(clang_getCursorType(declaration));	std::nullopt;	^negative_assumed_storage$
assumed-storage-body	clang/src/body_entry.cpp	storage = assumed_storage(scanned, invariant_prefix)	storage = assumed_storage(clang_getNullCursor(), invariant_prefix)	^negative_assumed_storage$
assumed-storage-in-an-unsafe-block	clang/src/assumed_storage.cpp	if (unsafe_marker_of(cursor, *scan.prefix).has_value()) {	if (false && unsafe_marker_of(cursor, *scan.prefix).has_value()) {	^negative_assumed_storage$
assumed-storage-not-deduced	clang/src/assumed_storage.cpp	designated.kind != CXType_Invalid && clang_equalTypes(designated, type) == 0	designated.kind != CXType_Invalid	^e2e_lambda_statements$
packed-members-body	clang/src/body_entry.cpp	misaligned_storage(scanned, invariant_prefix)	misaligned_storage(clang_getNullCursor(), invariant_prefix)	^negative_packed_members$
packed-members-lambda-body	clang/src/body_entry.cpp	refused = misaligned_storage(lambda_body, invariant_prefix);	refused = std::nullopt;	^negative_packed_members$
packed-members-specification	clang/src/misaligned_storage.cpp	if (generated(function)) {	if (false && generated(function)) {	^negative_packed_members$
packed-members-argument	clang/src/misaligned_storage.cpp	bound(argument, clang_getArgType(function, static_cast<unsigned>(parameter)));	by_name(argument);	^negative_packed_members$
packed-members-argument-left-out	clang/src/misaligned_storage.cpp	if (parameter >= 0 && is_default_argument(argument)) {	if (false && parameter >= 0 && is_default_argument(argument)) {	^negative_packed_members$
packed-members-object	clang/src/misaligned_storage.cpp	handed(parts.front());	by_name(parts.front());	^negative_packed_members$
packed-members-capture	clang/src/misaligned_storage.cpp	bound(initializer, clang_getCursorType(clang_getCursorReferenced(part)));	by_name(initializer);	^negative_packed_members$
packed-members-range	clang/src/misaligned_storage.cpp	handed(parts[at]);	by_name(parts[at]);	^negative_packed_members$
packed-members-choice	clang/src/misaligned_storage.cpp	return otherwise.alignment < taken.alignment ? otherwise : taken;	return otherwise.alignment < taken.alignment ? taken : otherwise;	^negative_packed_members$
packed-members-variable	clang/src/misaligned_storage.cpp	declared_alignment(declaration, whole), declaration	declared_alignment(declaration, whole) > 0 ? whole : whole, declaration	^negative_packed_members$
packed-members-base	clang/src/misaligned_storage.cpp	return search.whole;	return whole;	^negative_packed_members$
packed-members-value	clang/src/misaligned_storage.cpp	return same_type(type, from) && !reads_value(expression, operand) ? of(operand) : whole;	return same_type(type, from) ? of(operand) : whole;	^negative_packed_members$
packed-members-copy	clang/src/misaligned_storage.cpp	runs_nothing(clang_getCursorType(call), false);	clang_isPODType(clang_getCanonicalType(clang_getCursorType(call))) != 0;	^negative_packed_members$
packed-members-created	clang/src/misaligned_storage.cpp	creates(clang_getCursorType(call), call);	static_cast<void>(call);	^negative_packed_members$
packed-members-created-in-a-list	clang/src/misaligned_storage.cpp	creates(type, list);	static_cast<void>(list);	^negative_packed_members$
packed-members-created-by-a-constructor	clang/src/misaligned_storage.cpp	creates(object_, body);	static_cast<void>(body);	^negative_packed_members$
inserted-calls-refused	compiler/driver/src/call_variants.cpp	if (!option->has_value()) {	if (option.has_value()) {	^negative_inserted_calls$
inserted-calls-configured	compiler/driver/src/call_variants.cpp	if (request.profile != source::MemoryProfile::Ordinary ||	if (true ||	^negative_inserted_calls$
inserted-calls-entry	compiler/driver/src/target.cpp	return option.starts_with("-finstrument-function") || option == "-pg"	return option == "-finstrument-functions" || option == "-pg"	^negative_inserted_calls$
inserted-calls-xray	compiler/driver/src/target.cpp	 || option == "-fxray-instrument" ||	 ||	^negative_inserted_calls$
inserted-calls-coverage	compiler/driver/src/target.cpp	option.starts_with("-fsanitize-coverage-trace-") || option == "-fsanitize-coverage-indirect-calls" ||	option == "-fsanitize-coverage-trace-pc" || option == "-fsanitize-coverage-indirect-calls" ||	^negative_inserted_calls$
inserted-calls-edges	compiler/driver/src/target.cpp	return edges == job.end() || counts ? std::nullopt : std::optional(*edges);	return edges == job.end() || counts || true ? std::nullopt : std::optional(*edges);	^negative_inserted_calls$
inserted-calls-counters	compiler/driver/src/target.cpp	return edges == job.end() || counts ? std::nullopt : std::optional(*edges);	return edges == job.end() || (counts && false) ? std::nullopt : std::optional(*edges);	^negative_inserted_calls$
openmp-variant-directive	compiler/driver/src/call_variants.cpp	return rest.starts_with("omp") && rest.contains("variant");	return rest.starts_with("omp declare") && rest.contains("variant");	^negative_openmp_variants$
openmp-variant-attribute	compiler/driver/src/call_variants.cpp	if (openmp && variant) {	if (openmp && variant && false) {	^negative_openmp_variants$
openmp-variant-by-the-macro	compiler/driver/src/call_variants.cpp	#if __has_cpp_attribute(omp::directive)	#if defined(_OPENMP)	^negative_openmp_variants$
openmp-variant-without-openmp	compiler/driver/src/call_variants.cpp	return answer == "off" ? std::nullopt : found;	return answer == "off" ? found : found;	^negative_openmp_variants$
library-entity-class	clang/src/types.cpp	return kind == K::Record || library_entity(declaration) ? kind : K::Record;	return kind;	^negative_own_specializations$|^negative_third_party_headers$
library-entity-template	clang/src/types.cpp	 == name && in_std(primary) && library_entity(declaration);	 == name && in_std(primary);	^negative_own_specializations$
library-entity-named-instantiation	clang/src/implementation_entities.cpp	*static_cast<bool*>(data) = true;	*static_cast<bool*>(data) = false;	^negative_own_specializations$
library-entity-definition	clang/src/implementation_entities.cpp	return implementation_entity(definition_of(pattern));	return implementation_entity(pattern);	^negative_own_specializations$
library-entity-move	clang/src/sequences.cpp	if (!in_std(callee) || !library_entity(callee)) {	if (!in_std(callee)) {	^negative_own_specializations$
library-entity-moved-object	clang/src/call_objects.cpp	(name == "move" || name == "forward") && library_entity(function)	(name == "move" || name == "forward") && declared_in_std(function)	^negative_own_specializations$
library-entity-alternative	clang/src/sum_recognition.cpp	call.name == "holds_alternative") && library_entity(callee)	call.name == "holds_alternative") && in_std(callee)	^negative_own_specializations$
library-entity-sum-comparison	clang/src/sum_recognition.cpp	call.name == "operator!=") && library_entity(callee)	call.name == "operator!=") && in_std(callee)	^negative_own_specializations$
library-entity-make-optional	clang/src/sum_recognition.cpp	call.name == "make_optional" && library_entity(callee)	call.name == "make_optional" && in_std(callee)	^negative_own_specializations$
library-entity-component	clang/src/product_types.cpp	!library_entity(callee) || clang_Cursor_getNumTemplateArguments(callee) < 1	!declared_in_std(callee) || clang_Cursor_getNumTemplateArguments(callee) < 1	^negative_own_specializations$
library-entity-product-comparison	clang/src/product_comparison.cpp	!library_entity(callee) || clang_Cursor_getNumArguments(callee) != 2	clang_Cursor_getNumArguments(callee) != 2	^negative_own_specializations$
library-order-scalar	clang/src/product_comparison.cpp	before.node = Binary{BinaryOp::Less, {first, second}};	before.node = Binary{BinaryOp::Greater, {first, second}};	^scenario_library_products_and_results$
library-order-lexicographic	clang/src/product_comparison.cpp	logical(BinaryOp::And, std::move(made.equal[index]), std::move(before))	logical(BinaryOp::Or, std::move(made.equal[index]), std::move(before))	^scenario_library_products_and_results$
library-order-optional	clang/src/product_comparison.cpp	logical(BinaryOp::And, component_of(right, 0),	logical(BinaryOp::And, component_of(left, 0),	^scenario_library_sums$
library-order-complement	clang/src/product_comparison.cpp	comparison.order == BinaryOp::LessEqual || comparison.order == BinaryOp::GreaterEqual	comparison.order == BinaryOp::GreaterEqual	^negative_library_members$
library-order-zero-first	clang/src/three_way.cpp	clang_Cursor_getArgument(order, left ? 1 : 0)	clang_Cursor_getArgument(order, 1)	^e2e_library_values$
library-entity-limits	clang/src/numeric_functions.cpp	in_std(clang_getCanonicalCursor(primary)) && library_entity(function);	in_std(clang_getCanonicalCursor(primary));	^negative_own_specializations$
library-function-replaced	clang/src/symbol_refusals.cpp	 != 0 && replaces_library_function(cursor)) {	 != 0 && false && replaces_library_function(cursor)) {	^negative_own_specializations$
library-function-swap-of-a-scalar	clang/src/symbol_refusals.cpp	 != "swap" || (given != CXType_Record && given != CXType_Enum);	 != "swap" || (false && given != CXType_Record && given != CXType_Enum);	^negative_own_specializations$
library-function-swap-of-a-class	clang/src/symbol_refusals.cpp	 != "swap" || (given != CXType_Record && given != CXType_Enum);	 != "exchange" || (given != CXType_Record && given != CXType_Enum);	^negative_own_specializations$
digraph-as-written	compiler/frontend/src/lexer.cpp	token.text = primary_spelling(token.text);	static_cast<void>(primary_spelling(token.text));	^unit_lexer_test$|^negative_openmp_variants$
digraph-before-a-scope	compiler/frontend/src/lexer.cpp	if (text.starts_with("<::") && 	if (false && text.starts_with("<::") && 	^unit_lexer_test$
asserting-attribute-const	clang/src/asserting_attributes.cpp	result = "const";	result.reset();	^negative_verified_functions$
asserting-attribute-pure	clang/src/asserting_attributes.cpp	result = "pure";	result.reset();	^negative_verified_functions$
asserting-attribute-named	clang/src/asserting_attributes.cpp	if (std::ranges::find(kAsserting, name) != kAsserting.end()) {	if (false && std::ranges::find(kAsserting, name) != kAsserting.end()) {	^negative_verified_functions$
asserting-attribute-parameter	clang/src/asserting_attributes.cpp	if (kind == CXCursor_ParmDecl) {	if (false && kind == CXCursor_ParmDecl) {	^negative_verified_functions$
asserting-attribute-redeclaration	clang/src/collect.cpp	verified.push_back(clang_getCanonicalCursor(declaration));	verified.push_back(declaration);	^negative_verified_functions$
asserting-attribute-closure	clang/src/asserting_attributes.cpp	const bool closure = 	const bool closure = false && 	^negative_verified_functions$
asserting-attribute-own-text	clang/src/collect.cpp	&& clang_File_isEqual(file, own) == 0;	&& clang_File_isEqual(file, own) == 0 && false;	^unit_resource_hardening_test$
offset-of-another-file	clang/src/refinements.cpp	    return offset_elsewhere(file, offset);	    return static_cast<std::size_t>(offset) + (offset_elsewhere(file, offset) & 0U);	^unit_imported_offsets_test$|^negative_imported_offsets$
offset-at-macro-expansion	clang/src/refinements.cpp	    if (clang_Location_isFromMainFile(resolved) != 0) {	    if (clang_Location_isFromMainFile(resolved) != 0 && false) {	^unit_imported_offsets_test$
attribute-cleanup	clang/src/asserting_attributes.cpp	if (kind == CXCursor_UnexposedAttr && attribute_name(cursor) == "cleanup") {	if (false && kind == CXCursor_UnexposedAttr && attribute_name(cursor) == "cleanup") {	^negative_verified_functions$
unsafe-revokes-call-capabilities	compiler/obligations/src/contracts_conditions.cpp	scope.unsafe = location;	(void)location;	^negative_unsafe_boundary$
unsafe-exit-paths	clang/src/unsafe.cpp	    for (const CXCursor exit : std::views::reverse(exits)) {	    for (const CXCursor exit : std::views::reverse(std::vector<CXCursor>{})) {	^negative_unsafe_boundary$|^negative_switch_statements$|^negative_control_effects_adversarial$
unsafe-exit-inner-label-stays	clang/src/unsafe.cpp	    return clang_getCursorKind(label) == CXCursor_LabelStmt &&	    return false && clang_getCursorKind(label) == CXCursor_LabelStmt &&	^e2e_unsafe_exits$
unsafe-exit-inner-break-stays	clang/src/unsafe.cpp	(kind == CXCursor_BreakStmt && breakable == 0)	(kind == CXCursor_BreakStmt)	^e2e_unsafe_exits$
unsafe-exit-refined-record-refused	clang/src/unsafe.cpp	    if (!type.refinements.empty() && (depth > 0 || !scalar)) {	    if (false) {	^negative_unsafe_boundary$
unsafe-exit-computed-goto-refused	clang/src/unsafe.cpp	    if (kind == CXCursor_IndirectGotoStmt) {	    if (false) {	^negative_unsafe_boundary$
ffi-asm-jump	clang/src/unsafe.cpp	kind == CXCursor_GCCAsmStmt && clang_Cursor_isGCCAssemblyHasGoto(cursor)	false	^e2e_ffi_platform$
ffi-asm-ms-flow	clang/src/unsafe.cpp	if (kind == CXCursor_MSAsmStmt) {	if (false) {	^e2e_ffi_platform$
ffi-asm-rebind	clang/src/unsafe.cpp	kind == CXCursor_GCCAsmStmt && named_declarations(root).contains(clang_hashCursor(declaration))	false	^e2e_ffi_platform$
unsafe-call-outside-block	compiler/elaboration/src/elaborate.cpp	if (unsafe_call != callees.end()) {	if (false && unsafe_call != callees.end()) {	^negative_unsafe_boundary$
unsafe-pure-refused	compiler/elaboration/src/elaborate.cpp	candidate.pure && contains_unsafe_region(	false && contains_unsafe_region(	^negative_unsafe_boundary$
unsafe-contract-refused	compiler/frontend/src/recognizer_settle.cpp	if (std::size_t clause_index = 0; has_specification_clause(tokens, *name, clause_index)) {	if (std::size_t clause_index = 0; false && has_specification_clause(tokens, *name, clause_index)) {	^negative_unsafe_boundary$|^unit_recognizer_test$
unsafe-closure-through-calls	compiler/obligations/src/trust.cpp	regions[index].emplace(where, UnsafeDependency{region.location, false}).second	(false && regions[index].emplace(where, UnsafeDependency{region.location, false}).second)	^e2e_unsafe_boundary$
unsafe-not-assumption-free	compiler/driver/src/trust_report.cpp	!obligations::rests_on_unsafe_code(claim) && !obligations::rests_on_library_models(claim) &&	!obligations::rests_on_library_models(claim) &&	^e2e_unsafe_boundary$
unsafe-operator-object-rebinds	clang/src/unsafe.cpp	if (as_operator && rooted_in(clang_Cursor_getArgument(root, 0), declaration) &&	if (false && rooted_in(clang_Cursor_getArgument(root, 0), declaration) &&	^negative_unsafe_boundary$
unsafe-operator-arguments-follow-object	clang/src/unsafe.cpp	const int skipped = as_operator || static_operator_form(root, callee) ? 1 : 0;	const int skipped = static_operator_form(root, callee) ? 1 : 0;	^negative_unsafe_boundary$
unsafe-cast-place-rooted	clang/src/unsafe.cpp	return (is_cast(kind) || comma) && rooted_in(operands.back(), declaration, depth + 1);	return comma && rooted_in(operands.back(), declaration, depth + 1);	^negative_unsafe_boundary$
unsafe-chosen-place-rooted	clang/src/unsafe.cpp	if (kind == CXCursor_ConditionalOperator) {	if (false) {	^negative_unsafe_boundary$
unsafe-range-elements-rebound	clang/src/unsafe.cpp	// The elements a range `for` names by reference are those of its range.	if (kind == CXCursor_CXXForRangeStmt) return false;	^negative_unsafe_boundary$
unsafe-decomposition-rebinds	clang/src/unsafe.cpp	if ((kind == CXCursor_VarDecl || is_decomposition(root)) && writable(root)) {	if (kind == CXCursor_VarDecl && writable(root)) {	^negative_unsafe_boundary$
unsafe-const-binding-cast-away	clang/src/unsafe.cpp	return source::may_write(passing) || (casting && source::aliases_storage(passing));	return source::may_write(passing);	^negative_unsafe_boundary$
unsafe-const-argument-opaque	clang/src/unsafe.cpp	const bool opaque = writes_unsafely(effects, callee);	const bool opaque = false;	^negative_unsafe_boundary$
unsafe-function-pointer-argument	clang/src/unsafe.cpp	const bool unresolved = clang_Cursor_getNumArguments(callee) < 0;	const bool unresolved = false;	^negative_unsafe_boundary$
unsafe-library-const-subscript-kept	clang/src/unsafe.cpp	!library_const_subscript(callee)) {	(true || !library_const_subscript(callee))) {	^negative_unsafe_callees$
library-model-not-assumption-free	compiler/driver/src/trust_report.cpp	!obligations::rests_on_library_models(claim) &&	true &&	^e2e_containers$
xtu-external-dependency-listed	compiler/driver/src/trust_report_text.cpp	std::cout << "    rests on the " << imported_from(imported) << ", "	std::cout << ""	^e2e_cross_tu$|^negative_cross_tu$
xtu-import-not-assumption-free	compiler/driver/src/trust_report.cpp	return claim.imported.empty() && !obligations::rests_on_trusted_laws(claim) &&	return !obligations::rests_on_trusted_laws(claim) &&	^e2e_cross_tu$|^negative_cross_tu$|^e2e_cross_feature$|^e2e_integration_ledger$|^e2e_containers$
xtu-provenance-stated	compiler/driver/src/trust_report_text.cpp	if (summary.imports.empty() && summary.interfaces_imported == 0) {	if (true) {	^e2e_cross_tu$|^negative_cross_tu$|^e2e_containers$|^e2e_trust_report_json$
xtu-provenance-unused-interfaces	compiler/driver/src/trust_report.cpp	summary.imports.empty() && summary.interfaces_imported == 0 ? "none_imported"	summary.imports.empty() ? "none_imported"	^unit_trust_report_test$|^e2e_trust_report_json$
xtu-provenance-interfaces-counted	compiler/driver/src/driver.cpp	summary.interfaces_imported = imported_interfaces.size();	(void)imported_interfaces;	^e2e_trust_report_json$
trust-json-closure-flag	compiler/driver/src/trust_report.cpp	json.boolean(!obligations::rests_on_trusted_laws(claim));	json.boolean(true);	^unit_trust_report_test$|^e2e_trust_report_json$
trust-layers-kernel	compiler/driver/src/trust_model.hpp	kProofAuthority = "cppl_kernel"	kProofAuthority = "automation"	^unit_trust_report_test$
trust-layers-axioms	compiler/driver/src/trust_model.hpp	std::string_view, 0> kPrimitiveAxioms{}	std::string_view, 1> kPrimitiveAxioms{"hidden"}	^unit_trust_report_test$
trust-layers-profile	compiler/driver/src/trust_model.hpp	summary.memory_safety && summary.memory_safety->decided	summary.memory_safety.has_value()	^unit_trust_report_test$
trust-layers-profile-checker	compiler/driver/src/trust_model.hpp	correspondence.components.emplace_back("resource_checker");	logical.components.emplace_back("resource_checker");	^unit_trust_report_test$
trust-layers-runtime-local	compiler/driver/src/trust_model.hpp	!summary.runtime_sites.empty() ||	false ||	^unit_trust_report_test$
trust-layers-runtime-claims	compiler/driver/src/trust_model.hpp	std::ranges::any_of(summary.claims, obligations::rests_on_runtime_checks) ||	false ||	^unit_trust_report_test$
trust-layers-runtime-import	compiler/driver/src/trust_model.hpp	return !record.runtime.empty();	return record.runtime.empty();	^unit_trust_report_test$
trust-layers-model-local	compiler/driver/src/trust_model.hpp	std::ranges::any_of(summary.claims, obligations::rests_on_library_models) ||	false ||	^unit_trust_report_test$
trust-layers-model-import	compiler/driver/src/trust_model.hpp	return !record.models.empty();	return record.models.empty();	^unit_trust_report_test$
trust-layers-reader-present	compiler/driver/src/trust_model.hpp	summary.interfaces_imported != 0 || !summary.imports.empty()	!summary.imports.empty()	^unit_trust_report_test$
trust-layers-reader-relied	compiler/driver/src/trust_model.hpp	summary.interfaces_imported != 0 || !summary.imports.empty()	summary.interfaces_imported != 0	^unit_trust_report_test$
trust-layers-contracts	compiler/driver/src/trust_model.hpp	if (!summary.imports.empty()) {	if (summary.interfaces_imported != 0) {	^unit_trust_report_test$
trust-layers-library-loaded	compiler/driver/src/trust_model.hpp	summary.link && summary.link->loaded != 0	summary.link.has_value()	^unit_trust_report_test$
trust-layers-json	compiler/driver/src/trust_report.cpp	json.string(detail::kProofAuthority);	json.string("solver");	^unit_trust_report_test$
trust-layers-text	compiler/driver/src/trust_report_text.cpp	<< kProofAuthority <<	<< "solver" <<	^e2e_trust_report_json$
lsp-current-compile	src/lsp/src/server.cpp	pending == pending_compiles_.end() || pending->second != result.revision	pending == pending_compiles_.end()	^lsp_server_test$
lsp-clear-verdict-on-edit	src/lsp/src/document.cpp	verified_version_.reset();	verified_version_ = version;	^lsp_document_test$
lsp-compile-thread-stack	src/lsp/src/compile_thread.cpp	int error = pthread_attr_setstacksize(&attributes, kCompileStack);	int error = 0;	^lsp_workspace_index_test$
diagnostic-trusted-premises	compiler/obligations/src/status.cpp	failure.offered_trusted_laws.push_back(premise.name);	failure.offered_trusted_laws.push_back(premise.name.substr(0, 0));	^negative_counterexamples$
diagnostic-closed-collections	compiler/automation/src/evidence.cpp	search->closed_collections = refuted->closed;	search->closed_collections = false;	^negative_counterexamples$
diagnostic-range-least	compiler/obligations/src/definedness_diagnostics.cpp	kernel::describe(least(integer))	kernel::describe(greatest(integer))	^negative_signed_arithmetic$
diagnostic-range-greatest	compiler/obligations/src/definedness_diagnostics.cpp	kernel::describe(greatest(integer))	kernel::describe(least(integer))	^negative_bit_fields$
diagnostic-range-promotion	compiler/obligations/src/definedness_diagnostics.cpp	the exact result must be in the range	the result must be in the range	^negative_signed_arithmetic$
diagnostic-range-quotient	compiler/obligations/src/definedness_diagnostics.cpp	the quotient must be in the range	the result must be in the range	^negative_signed_arithmetic$
diagnostic-range-conversion	compiler/obligations/src/definedness_diagnostics.cpp	the destination requires a value in the range	the operand requires a value in the range	^negative_enum_casts$
diagnostic-range-shift	compiler/obligations/src/definedness_diagnostics.cpp	the shifted value must be in the range	the result must be in the range	^negative_bit_operations$
diagnostic-goal-status	compiler/obligations/src/status.cpp	failure.status = describe(Status::Unresolved);	failure.status = describe(Status::Proven);	^(unit_counterexample_test|lsp_background_test)$
trust-contract-evidence	compiler/obligations/src/trust.cpp	closure.claims.back().evidence_indices = std::move(contract_evidence[index]);	closure.claims.back().evidence_indices.clear();	^e2e_trust_report_json$
trust-boundary-scan	compiler/driver/src/profile_domain.cpp	request.observe_boundaries = boundaries != nullptr;	request.observe_boundaries = false;	^e2e_trust_report_json$
trust-native-entry	clang/src/runtime_domain.cpp	boundary = BoundaryKind::NativeEntry;	boundary = BoundaryKind::IndirectCall;	^e2e_native_interop$
wasm-pointer-width	compiler/driver/src/target.cpp	defined_value(*macros, "__POINTER_WIDTH__") != width	false	^e2e_wasm$
wasm-size-width	compiler/driver/src/target.cpp	defined_value(*macros, "__SIZE_WIDTH__") != width	false	^e2e_wasm$
wasm-size-bytes	compiler/driver/src/target.cpp	defined_value(*macros, "__SIZEOF_SIZE_T__") != bytes	false	^e2e_wasm$
wasm-difference-width	compiler/driver/src/target.cpp	defined_value(*macros, "__PTRDIFF_WIDTH__") != width	false	^e2e_wasm$
trust-json-objective-cpp-scope	compiler/driver/src/trust_report.cpp	json.key("objective_c");	json.key("omitted_objective_c");	^unit_trust_report_test$|^e2e_objective_cpp$
trust-json-assumption-free-flag	compiler/driver/src/trust_report.cpp	json.boolean(assumption_free(claim));	json.boolean(true);	^unit_trust_report_test$|^e2e_trust_report_json$
trust-json-escaped	compiler/driver/src/report_json.hpp	if (character == '"' || character == '\\') {	if (false) {	^unit_trust_report_test$
trust-json-displayed	compiler/driver/src/report_json.hpp	for (const char character : artifact::displayed(value)) {	for (const char character : std::string(value)) {	^unit_trust_report_test$
trust-json-withdrawn-on-failure	compiler/driver/src/withdrawal.cpp	        withdraw_trust_report(options.emit_trust_report);	        (void)options.emit_trust_report;	^e2e_trust_report_json$
trust-json-withdraws-only-reports	compiler/driver/src/trust_report.cpp	if (first != kTrustReportPrefix) {	if (false) {	^unit_trust_report_test$|^e2e_trust_report_json$
trust-translation-stated-text	compiler/driver/src/trust_report_text.cpp	std::cout << "Trusted translation:         not verified: C++ semantics as Clang resolves them, the bridge, "	std::cout << ""	^e2e_trust_report_json$
trust-translation-stated-json	compiler/driver/src/trust_report.cpp	json.key("verified");	json.key("verified"); json.boolean(true); json.key("stated");	^unit_trust_report_test$|^e2e_trust_report_json$
trust-json-needs-a-compile	compiler/driver/src/driver.cpp	if (!options.emit_trust_report.empty() && (options.passthrough || options.inputs.empty())) {	if (false) {	^e2e_trust_report_json$
xtu-unsafe-imported	compiler/obligations/src/contracts.cpp	recorded->entry.unsafe, recorded->entry.depends,	std::vector<artifact::UnsafeBlock>{}, recorded->entry.depends,	^e2e_cross_tu$|^unit_cross_unit_contracts_test$
library-model-closure-through-calls	compiler/obligations/src/trust.cpp	changed = models[index].emplace(model, LibraryDependency{model, false}).second || changed;	changed = (models[index].contains(model) && false) || changed;	^e2e_containers$
container-stale-view	clang/src/storage_reads.cpp	root.version == entry.borrows->version	true	^negative_containers$|^negative_integration_ledger$|^negative_cross_feature$|^negative_sequence_attacks$
character-view-backing	clang/src/formed_places.cpp	!region.parameter.has_value() || granted(state, *region.parameter, required)	region.family == source::RepresentationKind::StringView || !region.parameter.has_value() || granted(state, *region.parameter, required)	^negative_containers$
character-view-count	clang/src/formal.cpp	(capability.kind != Capability::Kind::Readable || arguments != 2)	(capability.kind != Capability::Kind::Readable)	^negative_containers$
character-view-traits	clang/src/types.cpp	if (kind == K::StringView) {	if (kind == K::None) {	^negative_containers$
character-view-whole-body	clang/src/unmodeled_library.cpp	family == "basic_string_view" && character_view_use(cursor)	family == "basic_string_view" && (clang_isExpression(clang_getCursorKind(cursor)) || character_view_use(cursor))	^negative_containers$
character-view-identity	compiler/obligations/src/contracts_evaluation.cpp	candidate.place.root.id == passed->parameter && (!candidate.nullable || required.nullable)	(candidate.place.root.id == passed->parameter || actual.type.representation.kind == source::RepresentationKind::StringView) && (!candidate.nullable || required.nullable)	^negative_containers$
character-view-null-guard	clang/src/formal.cpp	if (span && nullable)	if (!span && nullable)	^negative_containers$
owner-input-grant	clang/src/body_entry.cpp	if (!lowering.granted(entry, position, Capability::Kind::Readable))	if (lowering.granted(entry, position, Capability::Kind::Writable))	^negative_standard_library$
owner-input-dereference	clang/src/smart_pointers.cpp	checked.node = InitializedRead{{std::move(present), std::move(payload)}};	checked.node = std::move(payload.node);	^negative_standard_library$
owner-input-identity	clang/src/smart_pointers.cpp	return clang_equalCursors(call->receiver, bound.first);	return clang_equalCursors(call->receiver, bound.first) || bound.second == 0;	^negative_standard_library$
owner-input-count	clang/src/formal.cpp	owner && (arguments != 2 || nullable || capability.kind != Capability::Kind::Readable)	owner && (nullable || capability.kind != Capability::Kind::Readable)	^negative_standard_library$
owner-input-capture	compiler/frontend/src/formal_projection.cpp	states_resource(left.shape) || states_resource(right.shape) ? "[&]" : "[=]"	states_resource(left.shape) || states_resource(right.shape) ? "[=]" : "[&]"	^e2e_standard_library$
view-range-grant	clang/src/body_entry.cpp	if (lowering.granted(entry, position, Capability::Kind::ValidRange) ||	if (position < parameters.size() ||	^negative_containers$
view-range-revocation	clang/src/sequences.cpp	if (locals.revoked || !region->parameter || !std::ranges::contains(locals.valid_ranges, *region->parameter))	if (!region->parameter || !std::ranges::contains(locals.valid_ranges, *region->parameter))	^negative_containers$
view-range-forward	compiler/obligations/src/contracts_evaluation.cpp	return (candidate.kind == required.kind || range) &&	return (candidate.kind == required.kind || range || candidate.kind == vir::CapabilityKind::ValidRange) &&	^negative_containers$
view-range-length	compiler/obligations/src/library.cpp	SummaryTerms::compare(kernel::PrimOp::LessEqual, *length, pre.variable(1), pre.length(0)));	SummaryTerms::compare(kernel::PrimOp::LessEqual, *length, pre.length(0), pre.length(0)));	^negative_containers$
view-range-version	clang/src/sequence_statements.cpp	state[*view].version = version;	state[*view].version = state[*view].version + 0U;	^negative_containers$
view-range-count	compiler/frontend/src/formal_projection.cpp	if (kind == Kind::ValidRange && !capability_pointer(tokens, begin, end))	if (kind == Kind::ValidRange && begin == end)	^unit_resource_intrinsics_projection_test$
view-range-lookup	compiler/frontend/src/formal_projection.cpp	return at > begin && (tokens[at - 1].is_punctuator("::")	return at > begin && (tokens[at - 1].is_punctuator(":")	^unit_resource_intrinsics_projection_test$
sequence-end-first	clang/src/sequences.cpp	return fixed(0);	return fixed(1);	^e2e_containers$
sequence-end-last	clang/src/sequences.cpp	return fixed(known->count - 1);	return fixed(0);	^e2e_containers$
sequence-end-array	clang/src/sequences.cpp	return call.name == "front" ? 0U : static_cast<std::uint32_t>(*extent - 1);	return call.name == "back" ? 0U : static_cast<std::uint32_t>(*extent - 1);	^negative_containers$
sequence-end-object	clang/src/sequences.cpp	return same_term(index, region_length(*region, locals, cursor));	return same_term(index, region_length(*region, locals, cursor)) || region->accessed.has_value();	^negative_containers$
sequence-end-view	clang/src/sequences.cpp	if (call.family != source::RepresentationKind::String || call.name != "operator[]" || call.arguments.size() != 1)	if ((call.family != source::RepresentationKind::String && call.family != source::RepresentationKind::StringView) || call.name != "operator[]" || call.arguments.size() != 1)	^negative_containers$
array-view-selection	clang/src/sequences.cpp	call->family = source::RepresentationKind::StdArray;	call->family = source::RepresentationKind::Span;	^e2e_containers$
array-view-other-use	clang/src/sequences.cpp	if (clang_isDeclaration(kind) == 0 && clang_equalCursors(clang_getCursorReferenced(root), declaration) != 0) {	if (clang_isDeclaration(kind) == 0 && clang_equalCursors(clang_getCursorReferenced(root), root) != 0) {	^negative_containers$
array-view-capture	clang/src/sequences.cpp	return apart ? std::optional<CXCursor>{root} : within(call->arguments);	return within(call->arguments);	^negative_containers$
array-view-unsafe-name	clang/src/unsafe.cpp	found.insert(clang_hashCursor(clang_getCursorReferenced(*array)));	found.insert(clang_hashCursor(declaration));	^negative_containers$
sequence-end-index	clang/src/effect_steps.cpp	if (index_call && invalidated.empty() && indexed_length(*value))	if (index_call && !invalidated.empty() && indexed_length(*value))	^e2e_containers$
container-element-generation	clang/src/storage_reads.cpp	root.version == generation.version	true	^negative_containers$|^negative_sequence_attacks$
container-result-refinement	clang/src/sequence_statements.cpp	if (!element_type.refinements.empty())	if (false)	^negative_containers$
container-size-decltype	clang/src/refinements.cpp	clang_getCursorKind(children.front()) == CXCursor_UnaryExpr	true	^negative_containers$
container-assignment-alias	clang/src/sequence_statements.cpp	if (may_alias(state[*root], state[*source])) {	if (false) {	^negative_containers$
sequence-push-generation	clang/src/sequence_statements.cpp	previous && previous->version == state[*root].version	previous.has_value()	^negative_containers$
sequence-push-position	clang/src/sequence_statements.cpp	const auto position = previous->count;	const auto position = previous->count + 1u;	^e2e_containers$
sequence-push-clear	clang/src/sequence_statements.cpp	Local::Sequence::Length{owner.version, 0}	Local::Sequence::Length{owner.version, 1}	^e2e_containers$
sequence-push-value	clang/src/sequence_statements.cpp	argument.node = PlaceRef{pushed_version, anonymous_place("element pushed into " + name)};	argument.node = IntLiteral{0};	^e2e_containers$
sequence-push-bound	clang/src/sequence_statements.cpp	bound.node = ElementBound{element.extent, {element.index_value.front(), std::move(*body)}};	bound = std::move(*body);	^e2e_containers$
container-string-fill-evaluated	clang/src/sequence_statements.cpp	if (count == 2) {	if (count == 2 && family != K::String) {	^negative_containers$
container-view-grant	compiler/obligations/src/contracts_evaluation.cpp	certified = std::holds_alternative<vir::PlaceRef>(container.node);	certified = true;	^negative_containers$
container-temporary-data	clang/src/expressions.cpp	if (data->family == source::RepresentationKind::Span &&	if (false && data->family == source::RepresentationKind::Span &&	^negative_containers$
sequence-handler-effects	clang/src/unsafe_effects.cpp	new_handler_ = !complete || found;	new_handler_ = !complete && found;	^scenario_unsafe_effects_(new_handler|allocation_callbacks)$
sequence-handler-construction	clang/src/sequence_statements.cpp	constructed && count != 0 && runs_allocation_handler	false && constructed && count != 0 && runs_allocation_handler	^scenario_unsafe_effects_allocation_callbacks$
sequence-mutator-new-generation	clang/src/sequence_statements.cpp	effects.push_back(new_generation(state[*root], where));	(void)where;	^negative_containers$|^negative_sequence_attacks$
call-two-writable-views	clang/src/calls.cpp	for (const std::size_t other : written_roots) {	for (const std::size_t other : std::vector<std::size_t>{}) {	^negative_sequence_boundaries$
call-span-parameter-written-twice	clang/src/calls.cpp	if (writes && std::ranges::any_of(written_span_parameters, [&](CXCursor written_parameter) {	if (false && writes && std::ranges::any_of(written_span_parameters, [&](CXCursor written_parameter) {	^negative_sequence_boundaries$
unsafe-callee-writes-const-references	clang/src/calls.cpp	        if (position.writable || (unsafe_callee && !constant_storage(state[position.storage]))) {	        if (position.writable) {	^negative_unsafe_callees$
unsafe-callee-through-calls	clang/src/unsafe_effects.cpp	if (other != nullptr && other->effects) {	if (false && other != nullptr && other->effects) {	^negative_unsafe_callees$
unsafe-callee-from-interface	clang/src/unsafe_effects.cpp	if (record->second.has_value()) {	if (false && record->second.has_value()) {	^negative_unsafe_callees$
unsafe-callee-temporary-post-state	clang/src/calls.cpp	std::move(declared)});	std::move(declared)}), call->effects.pop_back();	^negative_unsafe_callees$
unsafe-call-effect	clang/src/unsafe_calls.cpp	if (unsafe_effects == nullptr || signature.clause || !unsafe_effects->of(callee)) {	if (true) {	^negative_unsafe_reach$
unsafe-call-in-an-expression	clang/src/unsafe_calls.cpp	if (running.calls.empty()) {	if (true) {	^negative_unsafe_reach$
unsafe-call-beside-a-read	clang/src/unsafe_calls.cpp	if (torn.contains(entry.version)) {	if (false) {	^negative_unsafe_reach$
unsafe-call-in-a-loop	clang/src/loops.cpp	reached[index] = !constant_storage(frame.head[index]);	static_cast<void>(index);	^negative_unsafe_reach$
unsafe-call-in-an-earlier-round	clang/src/unsafe_calls.cpp	keep_handed(part, head);	static_cast<void>(head);	^negative_unsafe_reach$
unsafe-call-before-a-handler	clang/src/unsafe_calls.cpp	watch->ran = run;	static_cast<void>(run);	^negative_unsafe_reach$
unsafe-call-in-a-thrown-value	clang/src/exceptions.cpp	|| state.versions() != locals.versions()) {	) {	^negative_unsafe_reach$
unsafe-call-by-a-destructor	clang/src/unsafe_effects.cpp	sites.push_back(Site{at, member});	static_cast<void>(member);	^negative_unsafe_reach$
unsafe-call-by-a-default-argument	clang/src/unsafe_effects.cpp	sites_of(*initializer, extent, found, depth + 1);	static_cast<void>(initializer);	^negative_unsafe_reach$
unsafe-call-behind-a-return	clang/src/destructions.cpp	live_entry(locals, scheduled.declaration).has_value() && unsafe_effects->returns_held(at, held)) {	false && live_entry(locals, scheduled.declaration).has_value()) {	^negative_unsafe_reach$
unsafe-call-beside-a-constructor	clang/src/product_types.cpp	leaves[leaf].beside = given;	static_cast<void>(given);	^negative_unsafe_reach$
unsafe-call-ends-capability	clang/src/expressions.cpp	if (std::optional<std::string> ended = complete_arguments(signature, operands, call, referenced, cursor)) {	if (std::optional<std::string> ended = std::optional<std::string>{}) {	^negative_unsafe_reach$
unsafe-call-cause-told	clang/src/unsafe_calls.cpp	causes.insert_or_assign(place.version, cause);	static_cast<void>(cause);	^negative_unsafe_reach$
unsafe-call-keeps-handed	clang/src/unsafe_calls.cpp	unsafe_effects->kept_by(evaluated, state.kept);	static_cast<void>(evaluated);	^negative_unsafe_reach$
unsafe-call-keeps-object	clang/src/constructed_objects.cpp	keep_object(declaration, after);	static_cast<void>(declaration);	^negative_unsafe_reach$
unsafe-call-keeps-destroyed	clang/src/destructions.cpp	keep_object(root, after);	static_cast<void>(root);	^negative_unsafe_reach$
unsafe-call-keeps-made	clang/src/unsafe_calls.cpp	return unsafe_effects->holds_declared(declaration, initializer, held);	return false;	^negative_unsafe_reach$
unsafe-call-keeps-moved	clang/src/sequence_statements.cpp	keep_object(state[*root].declaration, state);	static_cast<void>(state);	^negative_unsafe_reach$
unsafe-call-keeps-elements	clang/src/unsafe.cpp	if ((reached[index] || lent) && !entry.referent.has_value()) {	if ((reached[index] || (false && lent)) && !entry.referent.has_value()) {	^negative_unsafe_reach$
unsafe-call-keeps-elements-alone	clang/src/unsafe_effects.cpp	if (lends_elements(argument, by_reference, kept.elements)) {	if (false && lends_elements(argument, by_reference, kept.elements)) {	^negative_unsafe_reach$
unsafe-call-keeps-named-part	clang/src/write_scan.cpp	kind != CXCursor_ParmDecl && !decomposition_of(declaration).has_value()) {	kind != CXCursor_ParmDecl) {	^negative_unsafe_reach$
unsafe-returned-object-held	clang/src/unsafe_effects.cpp	holds = returns_held(definition, held);	holds = false;	^negative_unsafe_reach$
unsafe-moved-container-held	clang/src/unsafe_effects.cpp	if (holds_made(initializer) || moves_from(initializer, held)) {	if (holds_made(initializer)) {	^negative_unsafe_reach$
unsafe-class-parameter-held	clang/src/body_entry.cpp	entry.kept.objects.insert(clang_hashCursor(parameter));	static_cast<void>(parameter);	^negative_unsafe_reach$
unsafe-unmodeled-parameter-held	clang/src/body_entry.cpp	} else if (lowering.runs_unsafe && clang_getCanonicalType(passed).kind == CXType_Record) {	} else if (false && clang_getCanonicalType(passed).kind == CXType_Record) {	^negative_unsafe_reach$
unsafe-constant-object-kept	clang/src/unsafe_calls.cpp	if (constant_storage(place)) {	if (false && constant_storage(place)) {	^negative_unsafe_reach$
unsafe-mutable-member-written	clang/src/unsafe.cpp	!grants_write(type);	(clang_isConstQualifiedType(type) != 0 || !grants_write(type));	^negative_unsafe_reach$
unsafe-local-made-anew	clang/src/declarations.cpp	clang_hashCursor(declaration); locals.kept.contains(made)) {	clang_hashCursor(declaration); false && locals.kept.contains(made)) {	^negative_unsafe_reach$
call-statement-silent-temporaries	clang/src/control.cpp	if (clang_getCursorKind(inner) == CXCursor_CallExpr && temporaries_destroy_silently(statement)) {	if (clang_getCursorKind(inner) == CXCursor_CallExpr && (temporaries_destroy_silently(statement) || true)) {	^negative_sequence_generations$
compile-time-constant-expression	clang/src/expressions.cpp	if (kind == CXCursor_UnaryExpr || kind == CXCursor_RequiresExpr || kind == CXCursor_SizeOfPackExpr) {	if (false && (kind == CXCursor_UnaryExpr || kind == CXCursor_RequiresExpr || kind == CXCursor_SizeOfPackExpr)) {	^e2e_safety_subset$
static-assertion-decided-by-clang	clang/src/declarations.cpp	    if (clang_getCursorKind(declaration) == CXCursor_StaticAssert) {	    if (false && clang_getCursorKind(declaration) == CXCursor_StaticAssert) {	^e2e_safety_subset$
unsafe-callee-const-view-refined-elements	clang/src/calls.cpp	if (const auto& held = *state[root].sequence; !held.element.refinements.empty()) {	if (const auto& held = *state[root].sequence; false && !held.element.refinements.empty()) {	^negative_unsafe_callees$
global-constant-read	clang/src/expressions.cpp	            clang_Cursor_hasVarDeclGlobalStorage(referenced) != 0) {	            clang_Cursor_hasVarDeclGlobalStorage(referenced) != 0 && false) {	^negative_global_constants$
global-constant-const-only	clang/src/expressions.cpp	            if (clang_isConstQualifiedType(declared) != 0 && clang_isVolatileQualifiedType(declared) == 0) {	            if (clang_isVolatileQualifiedType(declared) == 0) {	^negative_global_constants$
unscoped-enumeration-converts	clang/src/enumerations.cpp	if (nested.kind != CXType_Enum || clang_EnumDecl_isScoped(clang_getTypeDeclaration(nested)) != 0 ||	if (true || nested.kind != CXType_Enum || clang_EnumDecl_isScoped(clang_getTypeDeclaration(nested)) != 0 ||	^(negative_global_constants|e2e_unscoped_enumerations)$
unscoped-enumeration-modeled	clang/src/types.cpp	const bool opaque_enumeration = clang_Cursor_isNull(definition) != 0;	const bool opaque_enumeration = clang_EnumDecl_isScoped(declaration) == 0 || clang_Cursor_isNull(definition) != 0;	^negative_global_constants$|^negative_proof_cases$
boolean-conversion-direction	clang/src/conversions.cpp	    if (type.kind == TypeKind::Bool) {	    if (type.kind != TypeKind::Bool) {	^negative_boolean_conversions$
integer-to-boolean-nonzero	clang/src/conversions.cpp	nonzero.node = Binary{BinaryOp::NotEqual, {std::move(operand), std::move(zero)}};	nonzero.node = Binary{BinaryOp::Equal, {std::move(operand), std::move(zero)}};	^negative_boolean_conversions$
boolean-conversion-implicit	clang/src/expressions.cpp	if (kind == CXCursor_UnexposedExpr && boolean_pair(original, converted)) {	if (false && kind == CXCursor_UnexposedExpr && boolean_pair(original, converted)) {	^negative_boolean_conversions$
boolean-conversion-written	clang/src/expressions.cpp	            if (destination.kind == TypeKind::Bool && source.kind == TypeKind::Bool) {	            if (false && destination.kind == TypeKind::Bool && source.kind == TypeKind::Bool) {	^negative_boolean_conversions$
requires-expression-constant	clang/src/expressions.cpp	if (kind == CXCursor_UnaryExpr || kind == CXCursor_RequiresExpr || kind == CXCursor_SizeOfPackExpr) {	if (kind == CXCursor_UnaryExpr || false || kind == CXCursor_SizeOfPackExpr) {	^e2e_safety_subset$
label-names-statement	clang/src/control.cpp	    if (kind == CXCursor_LabelStmt) {	    if (false && kind == CXCursor_LabelStmt) {	^e2e_safety_subset$
reference-binds-temporary	clang/src/declarations.cpp	bool binds_temporary = reference && is_prvalue(initializer);	bool binds_temporary = false && reference && is_prvalue(initializer);	^e2e_safety_subset$
linkage-specification-is-namespace-scope	compiler/frontend/src/recognizer_statements.cpp	if (brace >= 2 && tokens[brace - 1].kind == TokenKind::StringLiteral && tokens[brace - 2].is_identifier("extern")) {	if (false && brace >= 2 && tokens[brace - 1].kind == TokenKind::StringLiteral && tokens[brace - 2].is_identifier("extern")) {	^e2e_safety_subset$
call-statement-temporaries-mutator-only	clang/src/control.cpp	if (clang_getCursorKind(inner) == CXCursor_CallExpr && sequence_call(inner).has_value()) {	if (clang_getCursorKind(inner) == CXCursor_CallExpr) {	^negative_sequence_generations$
call-writable-span-havocs-pointees	clang/src/storage_reads.cpp	return convert_type(canonical).representation.kind == source::RepresentationKind::Span &&	return false && convert_type(canonical).representation.kind == source::RepresentationKind::Span &&	^negative_sequence_boundaries$
const-reference-mutable-member	clang/src/storage_reads.cpp	if (!grants_write(clang_getPointeeType(canonical)))	if (clang_isConstQualifiedType(clang_getPointeeType(canonical)) != 0)	^(e2e|negative)_const_access_paths$
const-access-nested-member	clang/src/storage_reads.cpp	holds_mutable(clang_getCursorType(field), *state.seen, state.depth + 1);	false;	^(e2e|negative)_const_access_paths$
const-access-inherited-member	clang/src/storage_reads.cpp	state.found = holds_mutable(clang_getCursorType(base), *state.seen, state.depth + 1);	state.found = holds_mutable(clang_getCursorType(base), *state.seen, state.depth + 1) && false;	^(e2e|negative)_const_access_paths$
const-access-reader-calls-writer	clang/src/effect_calls.cpp	(has_implicit_object(callee) && may_write_object(callee))	false	^(e2e|negative)_const_access_paths$
unsafe-reaches-viewed-container	clang/src/unsafe.cpp	reach(*held->views);	(void)held;	^negative_sequence_attacks$
unsafe-reaches-whole-object	clang/src/unsafe.cpp	reach(other);	(void)other;	^negative_unsafe_reach$
unsafe-refined-container-refused	clang/src/unsafe_calls.cpp	held.has_value() && !held->element.refinements.empty() &&	held.has_value() && false && !held->element.refinements.empty() &&	^negative_sequence_attacks$|^negative_sequence_boundaries$
array-reference-element-refinement	clang/src/types.cpp	type = reference_value_type(type);	type = canonical;	^negative_refined_references$
hidden-refinement-spelling-refused	clang/src/refinements.cpp	if (written.type.kind == CXType_Unexposed && unnamed &&	if (false && written.type.kind == CXType_Unexposed && unnamed &&	^negative_refinement_types$
written-type-named-in-full	clang/src/written_types.cpp	const bool same = take(clang_getFullyQualifiedName(written, policy, 1)) ==	const bool same = true || take(clang_getFullyQualifiedName(written, policy, 1)) ==	^(unit_written_types_test|negative_pointer_spellings)$
missing-written-type	clang/src/refinements.cpp	if (written.type.kind == CXType_Invalid)	if (false && written.type.kind == CXType_Invalid)	^unit_written_types_test$
pointee-of-a-pattern	clang/src/written_types.cpp	argument = pointed_argument(written, declaration, *alias);	argument = (static_cast<void>(pointed_argument(written, declaration, *alias)), kUnfollowed);	^(unit_written_types_test|negative_pointer_spellings)$
pointee-of-a-volatile-pattern	clang/src/written_types.cpp	clang_isVolatileQualifiedType(designated) == 0 &&	true &&	^unit_written_types_test$
pointee-of-a-computed-type	clang/src/written_types.cpp	return spelled_canonically(written) ? designated : kUnfollowed;	return designated;	^unit_written_types_test$
element-of-an-array-parameter	clang/src/written_types.cpp	clang_getArrayElementType(spelled_canonically(written) ? clang_getCanonicalType(written) : written);	clang_getArrayElementType(written);	^negative_pointer_spellings$
reference-spelled-by-a-pattern	clang/src/access.cpp	? clang_getNonReferenceType(written)	? clang_getPointeeType(written)	^(unit_written_types_test|negative_pointer_spellings)$
unfollowed-pointee-refused	clang/src/refined_pointees.cpp	if (refinements != nullptr && !refinements->empty()) {	if (false && refinements != nullptr && !refinements->empty()) {	^negative_pointer_spellings$
refined-pointee-by-an-alias	clang/src/refined_pointees.cpp	const std::expected<CXType, std::string> pointee = pointee_type(pointer);	const std::expected<CXType, std::string> pointee = clang_getPointeeType(clang_getCursorType(pointer));	^negative_pointer_spellings$
several-arrays-by-an-alias	clang/src/formed_places.cpp	const CXType pointer = clang_getCanonicalType(clang_getCursorType(access.declaration));	const CXType pointer = clang_getCursorType(access.declaration);	^negative_pointer_spellings$
designated-place-by-an-alias	clang/src/formed_places.cpp	std::expected<CXType, std::string> written = pointee_type(declaration);	std::expected<CXType, std::string> written = clang_getPointeeType(clang_getCursorType(declaration));	^negative_pointer_spellings$
unread-delete-by-an-alias	clang/src/throwing_sites.cpp	clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(operand.front())))	clang_getPointeeType(clang_getCursorType(operand.front()))	^negative_unsafe_exits_adversarial$
template-argument-default-refinement	clang/src/collect.cpp	if (auto by_default = defaulted(named)) {	if (auto by_default = std::optional<RefinedTemplateArgument>{}) {	^negative_refinement_types$
template-argument-decltype-refinement	clang/src/collect.cpp	if (kind == CXCursor_DeclRefExpr && user_template.has_value()) {	if (false && kind == CXCursor_DeclRefExpr && user_template.has_value()) {	^negative_refinement_types$
template-specializations-indexed	clang/src/instantiations.cpp	collector.specializations.push_back(specialization);	(void)specialization;	^negative_template_identity$
template-index-resolves-specialization	clang/src/instantiations.cpp	const CXCursor referenced = clang_getCursorReferenced(reference->cursor);	const CXCursor referenced = reference->referencedEntity->cursor;	^negative_template_identity$
declaration-name-table	clang/src/symbols.cpp	    return named->second->name(cursor, std::move(usr));	    return usr;	^unit_declaration_names_test$|^e2e_declaration_names$|^negative_declaration_names$
declaration-name-linked	clang/src/symbols.cpp	    if (count != 0) {	    if (false) {	^unit_declaration_names_test$|^e2e_declaration_names$
declaration-name-place	clang/src/symbols.cpp	symbol = linkage.empty() ? std::string() : linked_symbol(usr, linkage);	symbol = linked_symbol(usr, linkage);	^unit_declaration_names_test$
declaration-name-erased-linkage	clang/src/symbols.cpp	return entry.linkage == linkage && (entry.symbol == usr || entry.symbol == linked);	return entry.symbol == usr || entry.symbol == linked;	^unit_declaration_names_test$|^e2e_declaration_names$
declaration-name-erased-linked	clang/src/symbols.cpp	(entry.symbol == usr || entry.symbol == linked)	(entry.symbol == usr)	^unit_declaration_names_test$|^e2e_declaration_names$
declaration-name-function	clang/src/bridge.cpp	function.usr = detail::symbol_of(cursor);	function.usr = take(clang_getCursorUSR(cursor));	^e2e_declaration_names$|^negative_declaration_names$
declaration-name-callee	clang/src/expressions.cpp	call.callee_usr = symbol_of(referenced);	call.callee_usr = take(clang_getCursorUSR(referenced));	^e2e_declaration_names$|^negative_declaration_names$
declaration-name-contract-owner	clang/src/collect.cpp	std::string symbol = symbol_of(specialization);	std::string symbol = take(clang_getCursorUSR(specialization));	^unit_declaration_names_test$|^e2e_declaration_names$
declaration-name-instantiation	clang/src/instantiations.cpp	std::string symbol = symbol_of(specialization);	std::string symbol = take(clang_getCursorUSR(specialization));	^e2e_declaration_names$
explicit-specialization-named	clang/src/collect.cpp	    if (explicit_specialization(referenced, *primary, collector)) {	    if (false) {	^unit_specialization_kinds_test$|^negative_specialization_arguments$
explicit-specialization-instantiated-body	clang/src/instantiations.cpp	primary.has_value() && explicit_specialization(specialization, *primary, collector)	primary.has_value() && false	^unit_specialization_kinds_test$|^negative_specialization_arguments$
explicit-specialization-written	clang/src/collect.cpp	return clang_equalCursors(clang_getCanonicalCursor(function), canonical) != 0;	return clang_equalCursors(clang_getCanonicalCursor(function), canonical) != 0 || true;	^unit_specialization_kinds_test$
default-argument-evaluated-at-call	clang/src/expressions.cpp	if (is_default_argument(argument)) {	if (false && is_default_argument(argument)) {	^e2e_default_arguments$|^negative_default_arguments$
default-argument-refusal-named	clang/src/default_arguments.cpp	refused->reason = "the default argument of " + owner +	refused->reason = std::string() +	^negative_default_arguments$
default-argument-reference-refused	clang/src/calls.cpp	if (is_default_argument(argument)) {	if (false && is_default_argument(argument)) {	^negative_default_arguments$
default-argument-ghost-effects	clang/src/ghost.cpp	if (std::optional<std::string> found = ghost_effect(*initializer, depth + 1)) {	if (std::optional<std::string> found = std::nullopt) {	^negative_default_arguments$
default-argument-ghost-calls	clang/src/ghost.cpp	collect_calls(*initializer, ghost, depth + 1);	(void)initializer;	^negative_default_arguments$
probe-parameters-without-defaults	compiler/frontend/src/projection_parameters.cpp	} else if (depth == 0 && !current.has_value() && token.is_punctuator("=")) {	} else if (false && depth == 0 && !current.has_value() && token.is_punctuator("=")) {	^unit_default_arguments_test$|^e2e_default_arguments$
probe-default-not-delimited	compiler/frontend/src/projection_parameters.cpp	if (angles != 0 && !defaults.ambiguous.has_value()) {	if (false && angles != 0 && !defaults.ambiguous.has_value()) {	^unit_default_arguments_test$|^negative_default_arguments$
contract-probe-parameter-count	compiler/elaboration/src/elaborate_contracts.cpp	restated == Restated::UpToOne	true || restated == Restated::UpToOne	^unit_default_arguments_test$
contract-probe-parameter-types	compiler/elaboration/src/elaborate_contracts.cpp	const clangbridge::Type& stated = probe->parameters[index].type;	const clangbridge::Type& stated = function.parameters[index].type;	^unit_default_arguments_test$
range-for-initialization-refused	clang/src/range_for.cpp	if (range_for_initializes(statement)) {	if (false && range_for_initializes(statement)) {	^negative_head_initializers$
range-for-invariant-before-variable	clang/src/loops.cpp	named_declarations(initializer).contains(clang_hashCursor(header.range->variable))) {	false) {	^negative_range_for$
range-for-range-is-a-name	clang/src/range_for.cpp	if (clang_getCursorKind(named) != CXCursor_DeclRefExpr) {	if (false) {	^negative_range_for$|^negative_sequence_boundaries$|^negative_verified_loops$
range-for-unmodeled-range-refused	clang/src/range_for.cpp	return reject("the range of the range-based for at " + where + " is '" + range.range + "' of type '" +	(void)std::string("the range of the range-based for at " + where + " is '" + range.range + "' of type '" +	^negative_range_for$
range-for-aggregate-elements-refused	clang/src/range_elements.cpp	if (clang_equalTypes(without_qualifiers(declared), without_qualifiers(element_of(array))) == 0) {	if (false && clang_equalTypes(without_qualifiers(declared), without_qualifiers(element_of(array))) == 0) {	^negative_range_for$
range-for-span-parameter-reference	clang/src/range_for.cpp	if (range.reference && range.sequence && !range.region.root.has_value()) {	if (false) {	^negative_range_for$
range-for-storage-kept	clang/src/range_for.cpp	locals[root].version == frame.head[root].version) {	true) {	^negative_range_for$|^negative_sequence_attacks$
range-for-element-alias-carried	clang/src/range_for.cpp	if (!range.writable || range.declared) {	if (true) {	^e2e_range_for$
range-for-generated-measure	clang/src/loops.cpp	measures.push_back(range_measure(*header.range, frame.head));	(void)frame;	^e2e_range_for$
range-for-condition-bounds-position	clang/src/range_for.cpp	below.op = BinaryOp::Less;	below.op = BinaryOp::LessEqual;	^e2e_range_for$
operator-parameters-after-operator	compiler/frontend/src/recognizer_declarators.cpp	return at + 2;	return name + 1;	^unit_recognizer_test$|^negative_verified_methods$
operator-conversion-function-verified	compiler/frontend/src/recognizer_state.hpp	if (type_start >= declarator && !constructor && !conversion) {	if (type_start >= declarator && !constructor) {	^unit_recognizer_test$|^e2e_operator_calls$
call-element-beside-reallocatable-container	clang/src/calls.cpp	(container.storage != owner && !may_alias(holder, state[owner]))) {	true || (container.storage != owner && !may_alias(holder, state[owner]))) {	^negative_sequence_boundaries$
deref-symbolic-index-overlaps	clang/src/aliasing.cpp	if (other.has_symbolic_step() || target.has_symbolic_step()) {	if (false && (other.has_symbolic_step() || target.has_symbolic_step())) {	^negative_memory_capabilities$
record-user-destructor-unmodeled	clang/src/types.cpp	destructors == DestructorModel::Refused && hierarchy_provides_destructor(canonical)	false && destructors == DestructorModel::Refused && hierarchy_provides_destructor(canonical)	^negative_(destructors|destructor_casts_adversarial)$
format-keeps-directives	compiler/formatter/src/format.cpp	return spans_overlap(edit.span, source::ByteSpan{begin, end - begin});	return false && spans_overlap(edit.span, source::ByteSpan{begin, end - begin});	^formatter_test$
format-document-fixed-point	compiler/formatter/src/format.cpp	    if (!ranges.empty() || !first.ok || first.edits.empty()) {	    if (true) {	^formatter_test$
lsp-meaning-option-unverified	src/lsp/src/compile_commands.cpp	if (argument.starts_with("-f") && !passed_on(argument) && !ignorable_flag(argument)) {	if (false && argument.starts_with("-f") && !passed_on(argument) && !ignorable_flag(argument)) {	^lsp_compile_commands_test$
template-argument-refinement-use-site	clang/src/collect.cpp	collector.refused_arguments.emplace_back(refined_template_argument_refusal(*refined), cursor);	(void)refined;	^negative_refinement_types$
template-argument-refinement-verified-body	clang/src/bridge.cpp	if (const auto refined = refined_template_argument(cursor, *found.selection)) {	if (const auto refined = refined_template_argument(cursor, *found.selection); false && refined) {	^negative_refinement_types$
template-argument-refinement-through-alias	clang/src/collect.cpp	if (auto hidden = refined_template_argument(named, selection, depth + 1)) {	if (auto hidden = std::optional<RefinedTemplateArgument>{}) {	^negative_refinement_types$
unsafe-block-new-generation	clang/src/unsafe_calls.cpp	new_generation(place, run.what);	static_cast<void>(run.what);	^negative_containers$|^negative_sequence_attacks$
container-span-capability	clang/src/formed_places.cpp	if (!region.parameter.has_value() || granted(state, *region.parameter, required)) {	if (true) {	^negative_containers$
container-call-disjointness	clang/src/calls.cpp	if (other == root || may_alias(state[other], state[root])) {	if (false && (other == root || may_alias(state[other], state[root]))) {	^negative_containers$
span-copy-hands-storage	clang/src/calls.cpp	return handed_storage(call->arguments.front(), state);	return std::nullopt;	^negative_sequence_boundaries$
container-clause-index	compiler/obligations/src/definedness.cpp	site(Definedness::ElementIndex);	(void)site;	^negative_containers$
container-receiver-position	clang/src/sequences.cpp	fixed.path.back() = PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(i)};	fixed.path.back() = PlaceStep{PlaceStep::Kind::Element, 0};	^negative_containers$
container-receiver-projection	compiler/elaboration/src/elaborate_elements.cpp	return members->operands[path.front()];	return members->operands.front();	^negative_containers$
container-empty-element	clang/src/types.cpp	if (!array && count == 0 && !modeled_element(element)) {	if (false) {	^negative_containers$
container-empty-subscript	clang/src/sequences.cpp	            if (extent == 0)	            if (false)	^negative_containers$
container-empty-comparison	clang/src/product_comparison.cpp	return boolean_literal(comparison.equality, cursor);	return boolean_literal(!comparison.equality, cursor);	^e2e_containers$
container-empty-initializer	clang/src/declarations.cpp	if (empty_product) {	if (empty_product || empty_array) {	^negative_containers$
container-refined-writable-view	clang/src/calls.cpp	if (!state[root].sequence->element.refinements.empty()) {	if (false && !state[root].sequence->element.refinements.empty()) {	^negative_containers$
container-mutable-call-aliases	clang/src/calls.cpp	!may_alias(state[target], state[other])) {	true) {	^negative_containers$|^negative_cross_feature$
container-copy-refinement	clang/src/sequence_statements.cpp	if (auto gap = refinement_gap(root, declaring[*origin])) {	if (auto gap = refinement_gap(root, declaring[*origin]); false) {	^negative_containers$
container-refined-mutable-reference	clang/src/calls.cpp	if (handed.sequence.has_value() && !handed.sequence->element.refinements.empty()) {	if (false) {	^negative_containers$
container-element-beside-view	clang/src/calls.cpp	if (root == owner || may_alias(state[root], state[owner])) {	if (false) {	^negative_containers$
container-refined-result	clang/src/body_entry.cpp	if (const bool refined_result = !element->refinements.empty(); refined_result) {	if (const bool refined_result = false; refined_result) {	^negative_containers$
container-refined-std-array	clang/src/types.cpp	if (!stated || !stated->empty()) {	if (false) {	^negative_containers$
container-refined-span-local	clang/src/sequence_statements.cpp	!written || !written->refinements.empty()) {	false) {	^negative_containers$
trusted-memory-kind	compiler/obligations/src/generate.cpp	(cap.kind != vir::CapabilityKind::Readable && cap.kind != vir::CapabilityKind::Writable) ||	false ||	^unit_contracts_test$
vir-archive-version	vir/src/archive.cpp	archive.starts_with(magic)	!archive.empty()	^unit_vir_archive_test$
vir-archive-library-tag	vir/src/archive.cpp	return kind <= source::RepresentationKind::	return kind <= source::RepresentationKind::PrefixEqual && kind <= source::RepresentationKind::	^unit_vir_archive_test$
vir-archive-digest	vir/src/archive.cpp	source::hash_bytes(payload).to_hex() == archive.substr(payload.size(), 64)	!payload.empty()	^unit_vir_archive_test$
vir-archive-trailing	vir/src/archive.cpp	require(reader.input.empty(),	require(true,	^unit_vir_archive_test$
vir-archive-decimal	vir/src/archive.cpp	(token.size() == 1 || !token.starts_with('0'))	(token.size() <= 2 || !token.starts_with('0'))	^unit_vir_archive_test$
vir-archive-integer	vir/src/archive.cpp	result.ec == std::errc{} && result.ptr == token.data() + token.size()	result.ec == std::errc{}	^unit_vir_archive_test$
vir-archive-integer-width	vir/src/archive.cpp	result.ec == std::errc{} && result.ptr == token.data() + token.size()	result.ptr == token.data() + token.size()	^unit_vir_archive_test$
vir-archive-string-octet	vir/src/archive.cpp	require(n != std::string_view::npos,	require(true,	^unit_vir_archive_test$
vir-archive-string-limit	vir/src/archive.cpp	require(value.size() <= max_string,	require(value.size() <= max_string + 1,	^unit_vir_archive_test$
vir-archive-collection-limit	vir/src/archive.cpp	count <= max_elements && count <= remaining_ / sizeof(Item)	(true || count <= max_elements) && count <= remaining_ / sizeof(Item)	^unit_vir_archive_test$
vir-archive-collection-truncation	vir/src/archive.cpp	require(count <= stream_.input.size() / 2,	require(true,	^unit_vir_archive_test$
vir-archive-depth	vir/src/archive.cpp	require(depth_ < kMaxArchiveDepth,	require(depth_ <= kMaxArchiveDepth,	^unit_vir_archive_test$
vir-archive-boolean	vir/src/archive.cpp	require(bit <= 1,	require(bit <= 2,	^unit_vir_archive_test$
vir-archive-variant	vir/src/archive.cpp	require(matched,	require(matched || tag == 99,	^unit_vir_archive_test$
vir-archive-index-operation	vir/src/archive.cpp	static_cast<std::uint8_t>(op) != 23	static_cast<std::uint8_t>(op) != 28	^unit_vir_archive_test$
vir-archive-enum	vir/src/archive.cpp	require(known(static_cast<U>(tag)),	require(known(static_cast<U>(tag)) || tag == 23,	^unit_vir_archive_test$
vir-archive-structure	vir/src/archive.cpp	if (const auto error = check_structure(module))	if (const auto error = check_structure(module); error && error->reason.empty())	^unit_vir_archive_test$
vir-archive-scope	tools/cppl-vir/main.cpp	{"scope", "structure-only"}	{"scope", "submitted-vir-only"}	^e2e_vir_interchange$
vir-archive-foreign	tools/cppl-vir/main.cpp	!submission->foreign.empty() || !submission->dependencies.empty()	!submission->dependencies.empty()	^e2e_vir_interchange$
vir-archive-report-digest	tools/cppl-vir/verify.cpp	output.set("virDigest", vir_digest->to_hex())	output.set("virDigest", fingerprint(submission.document))	^e2e_vir_interchange$
vir-loop-capability	tools/cppl-vir/loop.cpp	needs("loops");	needs("contracts");	^e2e_vir_interchange$
vir-loop-descent	tools/cppl-vir/loop.cpp	if (!measure.is_null()) {	if (measure.is_null()) {	^e2e_vir_interchange$
vir-loop-preservation	tools/cppl-vir/loop.cpp	branch.operands.push_back(bind_values(std::move(back), updates, after));	branch.operands.push_back(bind_values(exit, updates, after));	^e2e_vir_interchange$
vir-loop-type	tools/cppl-vir/loop.cpp	value.type == initial[i].type	value.type == value.type	^e2e_vir_interchange$
vir-loop-diagnostic	tools/cppl-vir/loop.cpp	!std::ranges::contains(scope, name, &vir::Parameter::name)	!name.empty()	^e2e_vir_interchange$
vir-sum-residual	tools/cppl-vir/sums.cpp	sum.residual.text == text	!text.empty()	^e2e_vir_interchange$
vir-sum-distinct	tools/cppl-vir/sums.cpp	!used.at(index)	index < used.size()	^e2e_vir_interchange$
vir-sum-payload	tools/cppl-vir/sums.cpp	payload.type == members[i]	!payload.type.is_void()	^e2e_vir_interchange$
vir-jump-kind	tools/cppl-vir/control.cpp	jump(node, *frame, kind == "continue")	jump(node, *frame, false)	^e2e_vir_interchange$
vir-jump-state	tools/cppl-vir/control.cpp	value.type == current.type	!value.type.is_void()	^e2e_vir_interchange$
vir-resource-replay	tools/cppl-vir/resources.cpp	!logical || !artifact::recheck(*logical).passed()	!logical && evidence.empty()	^e2e_vir_interchange$
vir-resource-check	tools/cppl-vir/resources.cpp	verdict.assurance == resource::Assurance::Rejected	verdict.assurance == resource::Assurance::Checked	^e2e_vir_interchange$
vir-resource-assurance	tools/cppl-vir/resources.cpp	conditional ? "CONDITIONAL" : "CHECKED"	conditional ? "CHECKED" : "CHECKED"	^e2e_vir_interchange$
vir-resource-provenance	tools/cppl-vir/resources.cpp	{"name", entry.name}	{"name", entry.function}	^e2e_vir_interchange$
vir-instance-capability	tools/cppl-vir/module.cpp	needs("lawArguments");	needs("laws");	^e2e_vir_interchange$
vir-instance-arity	tools/cppl-vir/module.cpp	terms.size() == prior->parameters.size()	terms.size() <= prior->parameters.size()	^e2e_vir_interchange$
vir-instance-type	tools/cppl-vir/module.cpp	argument.type == prior->parameters.at(step.arguments.size()).type	!argument.type.is_proposition()	^e2e_vir_interchange$
vir-instance-binding	tools/cppl-vir/verify.cpp	candidate = std::move(evidence->proof);	candidate = std::nullopt;	^e2e_vir_interchange$
vir-wire-closed-shape	tools/cppl-vir/wire.cpp	object.as_object().size() == names.size()	object.is_object()	^e2e_vir_interchange$
vir-link-summary	tools/cppl-vir/resource_link.cpp	expected == *match->second.summary	expected.symbol == match->second.summary->symbol	^e2e_vir_interchange$
vir-link-pin	tools/cppl-vir/resource_link.cpp	pending.erase(pin) == 1	!pin.empty()	^e2e_vir_interchange$
vir-link-config	tools/cppl-vir/resource_link.cpp	unit.certificate.binding.configuration == configuration	!configuration.empty()	^e2e_vir_interchange$
vir-link-trust	tools/cppl-vir/resource_link.cpp	conditional ? "CONDITIONAL" : "CHECKED"	conditional ? "CHECKED" : "CONDITIONAL"	^e2e_vir_interchange$
vir-goal-replay	tools/cppl-vir/goals.cpp	!accepted.passed() ||	accepted.refused.has_value() ||	^e2e_vir_interchange$
vir-goal-unused	tools/cppl-vir/goals.cpp	imports.used.size() == imports.proofs.size()	imports.used.size() <= imports.proofs.size()	^e2e_vir_interchange$
vir-binding-evidence	tools/cppl-vir/verify.cpp	!evidence || *evidence != text	!evidence || evidence->empty()	^vir_native_binding$
vir-binding-lowering	tools/cppl-vir/binding.cpp	model->document.dump() == expected.dump()	expected.is_object()	^vir_native_binding$
vir-binding-object	tools/cppl-vir/binding.cpp	input.good() && bytes == expected && input.peek()	input.good() && !expected.empty() && input.peek()	^vir_native_binding$
vir-binding-inline	tools/cppl-vir/native.cpp	clang_Cursor_isFunctionInlined(function) == 0	clang_isCursorDefinition(function) != 0	^vir_native_binding$
ffi-prototypes	tools/cppl-vir/native.cpp	(clang_isCursorDefinition(function) != 0) != prototypes	prototypes || clang_isCursorDefinition(function) != 0	^e2e_ffi_contracts$
ffi-signature	tools/cppl-vir/native.cpp	NativeSymbol{symbol, signature->to_hex()}	NativeSymbol{symbol, std::string(64, '0')}	^e2e_ffi_contracts$
ffi-contract-match	tools/cppl-vir/binding.cpp	request.dump() == actual.dump()	request.is_object()	^e2e_ffi_contracts$
ffi-caller-unverified	tools/cppl-vir/binding.cpp	{"caller", "UNVERIFIED"}	{"caller", "PROVEN"}	^e2e_ffi_contracts$
ffi-request-digest	tools/cppl-vir/binding.cpp	{"digest", fingerprint(*ffi)}	{"digest", evidence_digest}	^e2e_ffi_contracts$
vir-wire-duplicate-key	tools/cppl-vir/wire.cpp	std::ranges::adjacent_find(out, {}, &json::Object::value_type::first) == out.end()	out.size() <= 64	^e2e_vir_interchange$
vir-wire-json-number	tools/cppl-vir/wire.cpp	require(!input.is_number()	require(true	^e2e_vir_interchange$
vir-wire-coordinate	tools/cppl-vir/wire.cpp	parsed.ec == std::errc{} && number != 0 && text == std::to_string(number)	parsed.ptr == text.data() + text.size()	^e2e_vir_interchange$
vir-wire-package-format	tools/cppl-vir/wire.cpp	field(object, "format").as_string() == "cppl-vir-package-1"	field(object, "format").is_string()	^e2e_vir_interchange$
vir-wire-package-kernel	tools/cppl-vir/wire.cpp	field(object, "kernel").as_string() == kernel::kKernelVersion	field(object, "kernel").is_string()	^e2e_vir_interchange$
vir-wire-package-core	tools/cppl-vir/wire.cpp	field(object, "core").as_string() == kernel::kFormalCoreVersion	field(object, "core").is_string()	^e2e_vir_interchange$
vir-wire-package-verifier	tools/cppl-vir/wire.cpp	field(object, "verifier").as_string() == verifier_digest()	field(object, "verifier").is_string()	^e2e_vir_interchange$
vir-wire-package-pin	tools/cppl-vir/wire.cpp	field(object, "digest").as_string() == result.digest	field(object, "digest").is_string()	^e2e_vir_interchange$
vir-wire-unique-import	tools/cppl-vir/wire.cpp	decoder.result.dependencies.emplace(name, std::move(package)).second	decoder.result.dependencies.emplace(name, std::move(package)).first != decoder.result.dependencies.end()	^e2e_vir_interchange$
vir-wire-module-format	tools/cppl-vir/module.cpp	field(document, "format").as_string() == "cppl-vir-1"	field(document, "format").is_string()	^e2e_vir_interchange$
vir-wire-semantics	tools/cppl-vir/module.cpp	field(document, "semantics").dump() == semantics().dump()	field(document, "semantics").is_object()	^e2e_vir_interchange$
vir-wire-requires-capability	tools/cppl-vir/module.cpp	if (!capabilities.contains(feature))	if (feature.empty())	^e2e_vir_interchange$
vir-wire-capability-set	tools/cppl-vir/module.cpp	capabilities.insert(feature).second	capabilities.insert(feature).first != capabilities.end()	^e2e_vir_interchange$
vir-wire-excluded-feature	tools/cppl-vir/module.cpp	!capabilities.contains(feature) && unsupported.size() < 64	unsupported.size() < 64	^e2e_vir_interchange$
vir-wire-namespace	tools/cppl-vir/wire.cpp	!packages_by_name.contains(detail::field(decoder.result.document, "module").as_string())	true	^e2e_vir_interchange$
vir-wire-import-pin	tools/cppl-vir/module.cpp	dependency->second.digest == digest.as_string()	digest.is_string()	^e2e_vir_interchange$
vir-wire-parameter-name	tools/cppl-vir/module.cpp	used.insert(name).second	used.insert(name).first != used.end()	^e2e_vir_interchange$
vir-wire-unique-name	tools/cppl-vir/module.cpp	names.insert(name).second	names.insert(name).first != names.end()	^e2e_vir_interchange$
vir-wire-law-signature	tools/cppl-vir/module.cpp	same_signature(prior->parameters, scope)	same_signature(scope, scope)	^e2e_vir_interchange$
vir-wire-function-return	tools/cppl-vir/module.cpp	function.result == function.returned_value->type	function.returned_value.has_value()	^e2e_vir_interchange$
vir-wire-trust-spelling	tools/cppl-vir/module.cpp	trust == "trusted" || trust == "unverified"	!trust.empty()	^e2e_vir_interchange$
vir-wire-foreign-status	tools/cppl-vir/module.cpp	{"implementation", "UNVERIFIED"}	{"implementation", "PROVEN"}	^e2e_vir_interchange$
vir-wire-decimal	tools/cppl-vir/expressions.cpp	parsed.ec == std::errc{} && std::to_string(result) == text	parsed.ec == std::errc{}	^e2e_vir_interchange$
vir-wire-float-bits	tools/cppl-vir/expressions.cpp	width == 64 || bits <= 0xffffffffULL	width <= 64	^e2e_vir_interchange$
vir-wire-natural	tools/cppl-vir/expressions.cpp	scalar.is_signed || n >= 0	scalar.width <= 64	^e2e_vir_interchange$
vir-wire-signed-width	tools/cppl-vir/expressions.cpp	n >= -bound && n < bound	n >= -bound	^e2e_vir_interchange$
vir-wire-unsigned-width	tools/cppl-vir/expressions.cpp	scalar.width == 64 || n < (std::uint64_t{1} << scalar.width)	scalar.width <= 64	^e2e_vir_interchange$
vir-wire-operand-type	tools/cppl-vir/expressions.cpp	type == right.type && !type.is_proposition()	!type.is_proposition()	^e2e_vir_interchange$
vir-wire-call-type	tools/cppl-vir/expressions.cpp	term.type == found->parameters.at(call.arguments.size()).type	!term.type.is_proposition()	^e2e_vir_interchange$
vir-wire-branch-type	tools/cppl-vir/expressions.cpp	yes.type == no.type	!no.type.is_proposition()	^e2e_vir_interchange$
vir-wire-quantified-body	tools/cppl-vir/expressions.cpp	require(!executable, "quantifier in function body")	require(true, "quantifier in function body")	^e2e_vir_interchange$
vir-wire-source-recheck	tools/cppl-vir/verify.cpp	detail::require(checked.passed(),	detail::require(true,	^e2e_vir_interchange$
vir-wire-proof-subject	tools/cppl-vir/verify.cpp	evidence->subject != source	evidence->subject.empty()	^e2e_vir_interchange$
vir-wire-proof-statement	tools/cppl-vir/verify.cpp	evidence->id != statement(program, obligation)	evidence->id.empty()	^e2e_vir_interchange$
vir-wire-proof-recheck	tools/cppl-vir/verify.cpp	!kernel::check(program.context, obligation.goal, evidence->proof, kernel::CoreLimits{})	false	^e2e_vir_interchange$
vir-wire-claim-premises	tools/cppl-vir/verify.cpp	premises(claim.premises)	Array{}	^e2e_vir_interchange$
vir-wire-origin-label	tools/cppl-vir/verify.cpp	{"sourceCorrespondence", "UNVERIFIED"}	{"sourceCorrespondence", "PROVEN"}	^e2e_vir_interchange$
vir-wire-law-edge	tools/cppl-vir/verify.cpp	dependencies.emplace_back(from->second)	dependencies.emplace_back(claim.subject)	^e2e_vir_interchange$
vir-wire-contract-edge	tools/cppl-vir/verify.cpp	dependencies.emplace_back(use.name)	dependencies.emplace_back(use.name + "/other")	^e2e_vir_interchange$
vir-wire-native-volatile	tools/cppl-vir/native.cpp	clang_isVolatileQualifiedType(type) == 0	true	^e2e_vir_interchange$
vir-wire-native-match	tools/cppl-vir/native.cpp	name == field(spec, "name").as_string()	field(spec, "name").is_string()	^e2e_vir_interchange$
vir-wire-native-default	tools/cppl-vir/native.cpp	require(children_of(child).empty(),	require(true,	^e2e_vir_interchange$
vir-check-width	vir/src/structure.cpp	integer->width <= 64	integer->width <= 128	^unit_vir_test$
vir-check-float-width	vir/src/structure.cpp	real->width == 64	real->width >= 64	^unit_vir_test$
vir-check-unary	vir/src/structure.cpp	return node.operands.size() == 1;	return node.operands.size() <= 1;	^unit_vir_test$
vir-check-effects	vir/src/structure.cpp	effect.argument < node.arguments.size()	effect.argument <= node.arguments.size()	^unit_vir_test$
vir-check-shift	vir/src/structure.cpp	(!node.every_operand || shift)	(!node.every_operand || shift || node.op == BinaryOp::Add)	^unit_vir_test$
vir-check-op	vir/src/structure.cpp	node.op <= BinaryOp::MulOverflows	true	^unit_vir_test$
vir-check-projection	vir/src/structure.cpp	node.index < subject->projections.size()	node.index <= subject->projections.size()	^unit_vir_test$
vir-check-aggregate	vir/src/structure.cpp	node.operands.size() == record->projections.size()	node.operands.size() <= record->projections.size()	^unit_vir_test$
vir-check-binders	vir/src/structure.cpp	!node.binders.empty() &&	true &&	^unit_vir_test$
vir-check-initialized	vir/src/structure.cpp	node.operands.front().type.is_boolean() &&	true &&	^unit_vir_test$
vir-check-continuation	vir/src/structure.cpp	node.operands.size() == 3 &&	node.operands.size() >= 2 &&	^unit_vir_test$
vir-check-loop	vir/src/structure.cpp	node.measures == clauses - node.invariants	node.measures >= clauses - node.invariants	^unit_vir_test$
vir-check-returns	vir/src/structure.cpp	node.operands.size() - 1 == *parameters	node.operands.size() - 1 <= *parameters	^unit_vir_test$
vir-check-split	vir/src/structure.cpp	- 1 == node.discriminators;	- 1 <= node.discriminators;	^unit_vir_test$
vir-check-extent	vir/src/structure.cpp	append(node.extent);	(void)node.extent;	^unit_vir_test$
vir-check-post	vir/src/structure.cpp	claim(stated.postcondition) &&	expression(stated.postcondition) &&	^unit_vir_test$
vir-check-declarations	vir/src/structure.cpp	return contract(stated, function.parameters);	return true || contract(stated, function.parameters);	^unit_vir_test$
vir-check-origin	vir/src/structure.cpp	capability.origin != CapabilityOrigin::Contract	false	^unit_vir_test$
vir-check-relative	vir/src/structure.cpp	!capability.trusted_law.empty()	false	^unit_vir_test$
vir-check-permissions	vir/src/structure.cpp	capability.kind != CapabilityKind::Writable	false	^unit_vir_test$
vir-check-law	vir/src/structure.cpp	!laws.insert(law.id).second	(!laws.insert(law.id).second && false)	^unit_vir_test$
vir-check-proof	vir/src/structure.cpp	!proofs.insert(proof.id).second	(!proofs.insert(proof.id).second && false)	^unit_vir_test$
vir-check-steps	vir/src/structure.cpp	append(arm.steps);	(void)arm.steps;	^unit_vir_test$
vir-check-before-generation	compiler/obligations/src/generate.cpp	if (const auto error = vir::check_structure(module))	if (const auto error = vir::check_structure(module); error && false)	^unit_contracts_test$
vir-check-provenance	vir/src/structure.cpp	location_ = current.provenance.range.begin;	(void)current.provenance.range.begin;	^unit_contracts_test$
capability-const-writable	clang/src/formal.cpp	if (capability.kind == Capability::Kind::Writable && clang_isConstQualifiedType(element) != 0)	if (false && capability.kind == Capability::Kind::Writable && clang_isConstQualifiedType(element) != 0)	^negative_containers$
container-pop-precondition	compiler/obligations/src/library.cpp	summary.preconditions.push_back(SummaryTerms::compare(kernel::PrimOp::NotEqual, *length, pre.length(1),	(void)(SummaryTerms::compare(kernel::PrimOp::NotEqual, *length, pre.length(1),	^negative_containers$
validation-fact-conditional	compiler/obligations/src/contracts_evaluation.cpp	kernel::Proposition::implication(kernel::predicate(result, true), std::move(holds)),	std::move(holds),	^negative_runtime_validation$
validation-fact-polarity	compiler/obligations/src/contracts_evaluation.cpp	kernel::Proposition::implication(kernel::predicate(result, true), std::move(holds)),	kernel::Proposition::implication(kernel::predicate(result, false), std::move(holds)),	^negative_runtime_validation$|^e2e_runtime_validation$
validation-site-seeded	compiler/obligations/src/trust.cpp	for (const ValidationSite& found : contract.validations) {	for (const ValidationSite& found : std::vector<ValidationSite>{}) {	^e2e_runtime_validation$|^unit_trust_closure_test$
validation-undefined-predicate	compiler/obligations/src/contracts_evaluation.cpp	if (stated->unvalidatable.has_value()) {	if (false && stated->unvalidatable.has_value()) {	^negative_runtime_validation$
validation-loop-clause	compiler/frontend/src/recognizer_settle.cpp	if (in_loop_clause(keyword.span.offset)) {	if (false && in_loop_clause(keyword.span.offset)) {	^negative_runtime_validation$
validation-source-alias	clang/src/collect.cpp	denotes(site.type_use, site.alias_declaration, CXCursor_TypeAliasDecl) &&	true &&	^negative_runtime_validation$
validation-validator-binding	clang/src/collect.cpp	denotes(site.function_use, site.function_declaration, CXCursor_FunctionDecl))	true)	^unit_abi_snapshot_test$
validation-argument-type	clang/src/refinements.cpp	if (!clang_equalTypes(type(operand), type(clang_Cursor_getArgument(predicate, 0))))	if (false && !clang_equalTypes(type(operand), type(clang_Cursor_getArgument(predicate, 0))))	^negative_runtime_validation$
validation-scope	compiler/frontend/src/namespaces.cpp	return refinement_candidate(syntax, {}, false, name, offset, false);	return refinement_candidate(syntax, {}, false, name, offset, true);	^e2e_runtime_validation$
validation-contract-identity	compiler/obligations/src/trust.cpp	const auto site_identity = std::pair{site_key(check), index};	const auto site_identity = std::pair{site_key(check), std::size_t{0}};	^unit_trust_closure_test$
validation-erasure-argument	compiler/erasure/src/erase.cpp	return parenthesized({start, site.call_end - start - 1});	return site.call_end > start;	^unit_projection_test$
validation-erasure-identifier	compiler/erasure/src/erase.cpp	!remaining_[2].is_identifier(name)	name.empty()	^unit_projection_test$
trust-proof-uses-reported	compiler/obligations/src/trust.cpp	proofs_used(written_uses(obligation), closure.claims.back().uses);	(void)written_uses(obligation);	^e2e_trust_report_json$|^unit_trust_closure_test$
trust-contract-uses-reported	compiler/obligations/src/trust.cpp	std::ranges::move(called, std::back_inserter(closure.claims.back().uses));	(void)called;	^e2e_trust_report_json$|^unit_trust_closure_test$
proof-uses-recorded	compiler/obligations/src/generate_written_proofs.cpp	written.uses = std::move(uses);	(void)uses;	^e2e_trust_report_json$
runtime-check-closure-through-calls	compiler/obligations/src/trust.cpp	changed = sites[index].emplace(where, std::move(reached)).second || changed;	changed = (false && sites[index].emplace(where, std::move(reached)).second) || changed;	^e2e_runtime_validation$|^unit_trust_closure_test$
runtime-check-imported-closure	compiler/obligations/src/trust.cpp	recorded.runtime};	std::vector<artifact::RuntimeCheck>{}};	^e2e_runtime_validation$
runtime-check-exported	compiler/obligations/src/interface.cpp	entry.runtime.push_back(artifact::RuntimeCheck{	(void)(artifact::RuntimeCheck{	^e2e_runtime_validation$
runtime-check-carried-on	compiler/obligations/src/interface.cpp	entry.runtime.insert(entry.runtime.end(), imported.runtime.begin(), imported.runtime.end());	(void)imported.runtime;	^e2e_runtime_validation$
runtime-check-interface-identity	compiler/artifact/src/interface.cpp	{"runtime", unique(entry.runtime, runtime_identity)},	{"runtime", unique(decltype(entry.runtime){}, runtime_identity)},	^unit_interface_test$|^e2e_runtime_validation$
validation-physical-probe	clang/src/expressions.cpp	call.validation_span = {physical_offset(cursor), spelled.size()};	call.validation_span = {1, spelled.size()};	^e2e_runtime_validation$
validation-elaborated-span	compiler/elaboration/src/elaborate_expressions.cpp	result.provenance.range.span = call->validation_span;	result.provenance.range.span = {};	^e2e_runtime_validation$
validation-repeated-coordinates	compiler/obligations/src/contracts_evaluation.cpp	known.offset == range.span.offset && known.location == range.begin	known.location == range.begin	^e2e_runtime_validation$
validation-transitive-offset	compiler/obligations/src/trust.cpp	check.predicate,     check.offset};	check.predicate,     std::size_t{0}};	^e2e_runtime_validation$
validation-owner-export	compiler/obligations/src/interface.cpp	check.owner, check.offset});	claim.symbol, check.offset});	^e2e_runtime_validation$
validation-probe-display	compiler/driver/src/trust_report_text.cpp	if (count == counts_.end() || count->second < 2)	if (count == counts_.end() || count->second <= 2)	^e2e_runtime_validation$
validation-site-identity	compiler/artifact/src/interface.cpp	return runtime_location(check) + " " + runtime_origin(check);	return runtime_location(check);	^unit_interface_test$
validation-probe-required	compiler/artifact/src/interface.cpp	number_field(check_line, 7, 1);	number_field(check_line, 7, 0);	^unit_interface_test$
validation-origin-nonempty	compiler/artifact/src/interface.cpp	check.owner.empty() || check.offset == 0 ||	check.offset == 0 ||	^unit_interface_test$
validation-origin-offset	compiler/artifact/src/interface.cpp	check.owner.empty() || check.offset == 0 ||	check.owner.empty() ||	^unit_interface_test$
validation-operand-required	clang/src/bridge.cpp	detail::check_validation_positions(unit, request, result);	(void)request;	^negative_runtime_validation_matrix$
validation-local-boolean	clang/src/collect.cpp	if (clang_getCanonicalType(clang_getCursorType(cursor)).kind != CXType_Bool)	if (clang_getCanonicalType(clang_getCursorType(cursor)).kind == CXType_Void)	^negative_runtime_validation_matrix$
validation-if-init	clang/src/collect.cpp	(!head->separator || start.offset > *head->separator)	true	^negative_runtime_validation_matrix$
validation-for-increment	clang/src/collect.cpp	operand(*parts->condition);	operand(parts->increment.value_or(*parts->condition));	^negative_runtime_validation_matrix$
validation-unevaluated	clang/src/collect.cpp	kind == CXCursor_UnaryExpr || kind == CXCursor_CXXTypeidExpr ||	kind == CXCursor_CXXTypeidExpr ||	^negative_runtime_validation_matrix$
container-default-allocator	clang/src/sequences.cpp	if (!is_standard_template(held, "allocator") || !inert_allocator(call.arguments.back(), 0)) {	if (held.kind != CXType_Invalid || true) {	^e2e_containers$
conjoined-capability-detected	compiler/elaboration/src/elaborate_contracts.cpp	return !function.capabilities.empty() && function.returned_value.has_value();	return function.capabilities.empty() && false;	^negative_containers$
conjoined-capability-postcondition	compiler/elaboration/src/elaborate_detail.hpp	if (function != nullptr && !capabilities_read_apart && conjoins_capabilities(*function)) {	if (false && !capabilities_read_apart) {	^negative_containers$
conjoined-capability-trusted-law	compiler/elaboration/src/elaborate.cpp	report_conjoined_capabilities(engine, declaration.keyword_location, "law '" + declaration.name + "'");	elaborate_memory_assumption(request, specification, declaration, *function, next_expression_id, result, engine);	^negative_containers$
ghost-runtime-use	clang/src/ghost.cpp	        if (is_ghost(referenced)) {	        if (false && is_ghost(referenced)) {	^negative_ghost_state$
ghost-hidden-operands	clang/src/ghost.cpp	if (found != scopes_.end() && !resolved_.contains(offset) &&	if (false && found != scopes_.end() && !resolved_.contains(offset) &&	^negative_ghost_state$
ghost-hidden-declaration	clang/src/ghost.cpp	if (name.starts_with(marker) && !markers_.contains(offset)) {	if (false && name.starts_with(marker) && !markers_.contains(offset)) {	^negative_ghost_state$
ghost-enclosing-expression	clang/src/ghost.cpp	if (in_expression) {	if (false && in_expression) {	^negative_ghost_state$
ghost-constant-evaluation	compiler/frontend/src/recognizer_settle.cpp	if (detail::recognizer::written_between(tokens, start, end, "constexpr") ||	if (false ||	^negative_ghost_state$
ghost-initializer-effect	clang/src/ghost.cpp	if (const std::optional<std::string> effect = ghost_effect(initializer, 0)) {	if (const std::optional<std::string> effect = (false ? ghost_effect(initializer, 0) : std::optional<std::string>{})) {	^negative_ghost_state$
ghost-initializer-pure	compiler/elaboration/src/elaborate.cpp	            if (!pure_symbols.contains(call.callee_usr)) {	            if (false && !pure_symbols.contains(call.callee_usr)) {	^negative_ghost_state$
ghost-scalar-type	clang/src/ghost.cpp	if (const std::optional<std::string> refusal = ghost_type_refusal(type)) {	if (const std::optional<std::string> refusal = ghost_type_refusal(type); false && refusal) {	^negative_ghost_state$
ghost-erased-whole	compiler/erasure/src/erase.cpp	        spans.push_back(ghost.erased);	        spans.push_back(ghost.keyword);	^e2e_ghost_state$
generated-prefix-reserved	compiler/driver/src/pipeline.cpp	token.text.starts_with(projection_options.generated_prefix)	false && token.text.starts_with(projection_options.generated_prefix)	^negative_ghost_state$
recursive-call-descent-owed	compiler/obligations/src/contracts_evaluation.cpp	if (std::ranges::find(recursion_, found->second) != recursion_.end() || recursive_dispatch) {	if (false && (std::ranges::find(recursion_, found->second) != recursion_.end() || recursive_dispatch)) {	^negative_termination$
template-measure-own-arguments	compiler/elaboration/src/elaborate_contracts.cpp	"the measure of verified function '" + function.qualified_name + "'", engine, arguments);	"the measure of verified function '" + function.qualified_name + "'", engine);	^(e2e|negative)_termination$
recursion-needs-measure	compiler/obligations/src/contracts.cpp	            if (function.contract->measures.empty()) {	            if (false && function.contract->measures.empty()) {	^negative_termination$
recursion-group-established-whole	compiler/automation/src/composition.cpp	} else if (std::ranges::all_of(group, proven_whole)) {	} else if (proven_whole(condition->second.contract)) {	^negative_termination$
totality-unmeasured-loop	compiler/obligations/src/contracts_termination.cpp	total[index] = contract.unmeasured_loops.empty() && contract.unsafe_regions.empty();	total[index] = true;	^negative_termination$
totality-through-callees	compiler/obligations/src/contracts_termination.cpp	            if (total[index] &&	            if (false && total[index] &&	^negative_termination$
lexicographic-first-stays	compiler/obligations/src/contracts_termination.cpp	compare(kernel::PrimOp::Equal, index)	compare(kernel::PrimOp::GreaterEqual, index)	^negative_refused_declarations$|^negative_termination$
do-loop-exit-decided	clang/src/loops.cpp	    if (!frame.condition_last) {	    if (true) {	^negative_termination$
xtu-statement-compared	compiler/obligations/src/contracts.cpp	if (!(*plan.interface_statement == recorded->entry.statement)) {	if (false && !(*plan.interface_statement == recorded->entry.statement)) {	^negative_cross_tu$|^unit_cross_unit_contracts_test$
xtu-canonical-signature	compiler/obligations/src/interface.cpp	hasher.update_field(function.interface_type->to_hex());	hasher.update_field("one");	^unit_cross_unit_contracts_test$
xtu-canonical-missing	compiler/obligations/src/interface.cpp	if (!function.interface_type)	if (!function.interface_type) { return Statement{}; } else if (false)	^unit_cross_unit_contracts_test$
xtu-canonical-observations	clang/src/abi_snapshot.hpp	hasher.update_field(observed);	hasher.update_field(observed.empty() ? "" : "signature");	^unit_abi_snapshot_test$
xtu-canonical-result	clang/src/abi_snapshot.hpp	!type(clang_getResultType(canonical), depth + 1, depth == 0))	!type(clang_getResultType(canonical), depth + 1, false))	^unit_abi_snapshot_test$
xtu-canonical-parameter	clang/src/abi_snapshot.hpp	!type(clang_getArgType(canonical, static_cast<unsigned>(i)), depth + 1, depth == 0))	!type(clang_getArgType(canonical, static_cast<unsigned>(i)), depth + 1, false))	^unit_abi_snapshot_test$
xtu-canonical-bridge	clang/src/bridge.cpp	function.interface_type = detail::AbiSnapshot{}.interface_type(cursor);	function.interface_type.reset();	^unit_abi_snapshot_test$
xtu-canonical-elaboration	compiler/elaboration/src/elaborate.cpp	converted.interface_type = function->interface_type;	converted.interface_type.reset();	^unit_default_arguments_test$
xtu-canonical-definition	compiler/elaboration/src/elaborate.cpp	!converted.interface_type) {	false && !converted.interface_type) {	^unit_default_arguments_test$
xtu-imported-established	compiler/automation/src/composition.cpp	    if (function.imported.has_value()) {	    if (function.imported.has_value() && false) {	^e2e_cross_tu$|^unit_cross_unit_contracts_test$
xtu-imported-totality	compiler/obligations/src/contracts_termination.cpp	total[index] = contract.total;	total[index] = true;	^negative_cross_tu$|^unit_cross_unit_contracts_test$
xtu-partial-record-refused-with-measure	compiler/obligations/src/contracts.cpp	if (!total && function.contract.has_value() && !function.contract->measures.empty()) {	if (false && !total && function.contract.has_value() && !function.contract->measures.empty()) {	^unit_cross_unit_contracts_test$
xtu-recursion-refused	compiler/obligations/src/contracts.cpp	if (through_record && cyclic) {	if (through_record && cyclic && component.empty()) {	^unit_cross_unit_contracts_test$
xtu-recursion-through-records	compiler/obligations/src/contracts.cpp	const bool through_record =	const bool through_record = false &&	^unit_cross_unit_contracts_test$
xtu-recursion-self-dependency	compiler/obligations/src/contracts.cpp	std::ranges::find(graph[component.front()], component.front()) !=	std::ranges::find(graph[component.front()], graph.size()) !=	^unit_cross_unit_contracts_test$
xtu-recursion-record-edges	compiler/obligations/src/contracts.cpp	graph[node].push_back(target);	graph[node].reserve(target);	^unit_cross_unit_contracts_test$
xtu-cycle-record-withdrawn	compiler/obligations/src/contracts.cpp	withdrawn.insert(usr);	(void)usr;	^unit_cross_unit_contracts_test$
xtu-compiler-version-compared	compiler/driver/src/interface_io.cpp	if (recorded.compiler != current.compiler) {	if (false) {	^negative_cross_tu$
xtu-models-known	compiler/driver/src/interface_io.cpp	unusable = unknown_model(*recorded);	unusable = std::nullopt; (void)&unknown_model;	^negative_cross_tu$
xtu-models-known-by-name	compiler/obligations/src/interface.cpp	known.identity == model.identity && known.name == model.name	known.identity == model.identity	^negative_cross_tu$
xtu-result-identity-dependencies	compiler/artifact/src/interface.cpp	{"depends", unique(entry.depends, dependency_line)}	{"depends", std::vector<std::string>{}}	^unit_interface_test$
xtu-internal-linkage-not-imported	compiler/elaboration/src/elaborate.cpp	converted.defined_elsewhere = candidate.contract != nullptr && function->external_linkage;	converted.defined_elsewhere = candidate.contract != nullptr;	^negative_cross_tu$
xtu-internal-linkage-not-exported	compiler/obligations/src/contracts_build.cpp	    if (function.external_linkage) {	    if (true) {	^e2e_cross_tu$|^unit_cross_unit_contracts_test$
xtu-restatements-agree	compiler/obligations/src/contracts.cpp	if (!restated_later && !restatements_agree(function, pure_definitions, program, engine)) {	if (false && !restated_later && !restatements_agree(function, pure_definitions, program, engine)) {	^negative_cross_tu$|^unit_cross_unit_contracts_test$
xtu-trusted-through-import	compiler/obligations/src/trust.cpp	return !claim.premises.empty() || std::ranges::any_of(claim.imported	return !claim.premises.empty() || std::ranges::any_of(std::vector<ImportedDependency>{}	^e2e_cross_tu$|^e2e_integration_ledger$
xtu-unsafe-through-import	compiler/obligations/src/trust.cpp	return !claim.unsafe.empty() || std::ranges::any_of(claim.imported	return !claim.unsafe.empty() || std::ranges::any_of(std::vector<ImportedDependency>{}	^e2e_cross_tu$|^e2e_integration_ledger$|^e2e_cross_feature$
xtu-imported-closure-through-calls	compiler/obligations/src/trust.cpp	changed = through[index].emplace(imported, false).second || changed;	(void)imported;	^e2e_cross_tu$
xtu-configuration-compared	compiler/driver/src/interface_io.cpp	std::optional<std::string> unusable = configuration_difference(recorded->configuration, configuration);	std::optional<std::string> unusable = false ? configuration_difference(recorded->configuration, configuration) : std::nullopt;	^negative_cross_tu$
xtu-stale-sources	compiler/driver/src/interface_io.cpp	if (std::optional<std::string> stale = stale_source(*recorded, digests)) {	if (std::optional<std::string> stale = (false ? stale_source(*recorded, digests) : std::nullopt)) {	^negative_cross_tu$
xtu-dependencies-imported	compiler/driver/src/interface_io.cpp	return found == accepted.end() || !(found->second.identity == d.entry);	return false && (found == accepted.end() || !(found->second.identity == d.entry));	^negative_cross_tu$
xtu-conflicting-records	compiler/driver/src/interface_io.cpp	if (added || existing->second.identity == imported.identity) {	if (true) {	^negative_cross_tu$
xtu-withdrawn-on-failure	compiler/driver/src/interface_io.cpp	    std::filesystem::remove(path, error);	    (void)path;	^negative_cross_tu$
xtu-withdraw-only-interfaces	compiler/driver/src/interface_io.cpp	if (first != std::string(artifact::kMagic) + " ") {	if (false && first != std::string(artifact::kMagic) + " ") {	^negative_cross_tu$
xtu-status-proven-only	compiler/artifact/src/interface.cpp	if (status->fields[1] != "proven") {	if (false) {	^unit_interface_test$|^negative_cross_tu$
xtu-checksum-verified	compiler/artifact/src/interface.cpp	if (!(source::hash_bytes(text.substr(0, last_start)) == *recorded_checksum)) {	if (false) {	^unit_interface_test$|^negative_cross_tu$|^fuzz_interface_replay$
xtu-canonical-order	compiler/artifact/src/interface_text.cpp	if (!previous.empty() && !(previous < line.text)) {	if (false && !previous.empty() && !(previous < line.text)) {	^unit_interface_test$
xtu-pure-identity-transitive	compiler/obligations/src/interface.cpp	for (std::size_t position = 0; position < order_.size(); ++position) {	for (std::size_t position = 0, reached = order_.size(); position < reached; ++position) {	^negative_cross_tu$
xtu-measure-as-request	compiler/obligations/src/interface.cpp	if (measures == Measures::Requested) {	if (false) {	^negative_cross_tu$|^unit_cross_unit_contracts_test$
xtu-termination-request-identified	compiler/obligations/src/interface.cpp	hasher.update_u8(contract.measures.empty() ? 0 : 1);	hasher.update_u8(0);	^negative_cross_tu$|^unit_cross_unit_contracts_test$
xtu-entry-identity-by-meaning	compiler/artifact/src/interface.cpp	hasher.update_field(entry.symbol);	hasher.update_field(entry.symbol + entry.name);	^negative_cross_tu$|^unit_interface_test$
xtu-semantics-compared	compiler/driver/src/interface_io.cpp	if (recorded.semantics != current.semantics) {	if (false) {	^negative_cross_tu$
xtu-verifier-digest-compared	compiler/driver/src/interface_io.cpp	if (!(recorded.verifier == current.verifier)) {	if (false) {	^negative_cross_tu$
semantics-digest-covers-kernel	cmake/VerifierSemanticsSources.cmake	    kernel	    kernel_left_out	^architecture_verifier_semantics$
semantics-sources-classified	cmake/CheckVerifierSemantics.cmake	if(problems)	if(FALSE)	^architecture_verifier_semantics$
file-length-limit	cmake/ci/CheckFileLength.cmake	if(lines GREATER CPPL_FILELENGTH_LIMIT)	if(lines GREATER 1001)	^ci_filelength
version-reports-verifier-digest	compiler/driver/src/version.cpp	verifier.bytes = kVerifierSemanticsDigest;	verifier.bytes = {};	^integration_release_metadata$
version-reports-semantics	compiler/driver/src/version.cpp	line("Verification semantics:", obligations::kVerificationSemanticsVersion);	line("Verification semantics:", "cppl-verification-0");	^integration_release_metadata$
xtu-report-escapes-recorded-text	compiler/artifact/src/interface.cpp	if (byte >= 0x20U && byte <= 0x7EU && byte != '%') {	if (true) {	^unit_interface_test$|^negative_cross_tu$
xtu-format-version	compiler/artifact/include/cppl/artifact/interface.hpp	inline constexpr std::uint32_t kFormatVersion = 6;	inline constexpr std::uint32_t kFormatVersion = 5;	^unit_interface_test$|^negative_cross_tu$
xtu-refusal-escapes-source	compiler/driver/src/interface_io.cpp	const std::string shown = artifact::displayed(file.path);	const std::string shown = file.path;	^negative_cross_tu$
xtu-refusal-escapes-unit	compiler/driver/src/interface_io.cpp	"rebuild '" + artifact::displayed(recorded->unit) +	"rebuild '" + recorded->unit +	^negative_cross_tu$
xtu-refusal-escapes-conflict	compiler/driver/src/interface_io.cpp	"' record different contracts for '" + artifact::displayed(entry.name) + "'",	"' record different contracts for '" + entry.name + "'",	^negative_cross_tu$
xtu-refusal-escapes-dependency	compiler/driver/src/interface_io.cpp	artifact::displayed(broken->symbol)	broken->symbol	^negative_cross_tu$
lsp-interface-language-mode	compiler/driver/src/buffer_compile.cpp	detail::compared_configuration(clang, request.clang_arguments, input.language)	detail::compared_configuration(clang, std::vector<std::string>{}, input.language)	^lsp_interfaces_test$
language-mode-joined	compiler/driver/src/options.cpp	standard = std::move(*joined);	(void)joined;	^negative_cross_tu$|^lsp_interfaces_test$
language-mode-double-dash	compiler/driver/src/options.cpp	{std::string_view("-std="), std::string_view("--std=")}	{std::string_view("-std=")}	^negative_cross_tu$|^lsp_interfaces_test$
language-mode-separate	compiler/driver/src/options.cpp	if (argument == "--std") {	if (false) {	^negative_cross_tu$|^lsp_interfaces_test$|^unit_driver_options_test$
lsp-imported-contract-recorded	compiler/driver/src/pipeline.cpp	                record.imported.push_back(ImportedRecord{imported.name, imported.origin});	                (void)imported;	^lsp_interfaces_test$
lsp-lens-names-imported-contract	src/lsp/src/verification.cpp	part(rests.imported, "the imported contract of ", "the imported contracts of ");	(void)rests.imported;	^lsp_interfaces_test$
lsp-lens-names-trusted-laws	src/lsp/src/verification.cpp	part(rests.premises, "trusted ", "trusted ");	(void)rests.premises;	^lsp_verification_test$
lsp-lens-names-models	src/lsp/src/verification.cpp	part(models, "", "");	(void)models;	^lsp_verification_test$
lsp-lens-names-unsafe	src/lsp/src/verification.cpp	part(rests.unsafe, "the unsafe block at ", "the unsafe blocks at ");	(void)rests.unsafe;	^lsp_verification_test$
lsp-lens-names-validations	src/lsp/src/verification.cpp	part(rests.validations, "the runtime validation of ", "the runtime validations of ");	(void)rests.validations;	^lsp_verification_test$
lsp-premises-through-uses	compiler/driver/src/pipeline.cpp	for (const obligations::TrustedPremise& premise : claim.premises) {	for (const obligations::TrustedPremise& premise : std::vector<obligations::TrustedPremise>{}) {	^lsp_verification_test$
lsp-models-recorded	compiler/driver/src/pipeline.cpp	add(record.models, std::string(source::describe_model(library.model)));	(void)library;	^lsp_verification_test$
lsp-unsafe-recorded	compiler/driver/src/pipeline.cpp	add(record.unsafe, at(block.location.file, block.location.line));	(void)block;	^lsp_verification_test$
lsp-validations-recorded	compiler/driver/src/pipeline.cpp	add(record.validations, site.refinement + " at " + at(site.location.file, site.location.line));	(void)site;	^lsp_verification_test$
lsp-hover-states-translation	src/lsp/src/verification.cpp	markdown += "\nPROVEN relative to the translation from C++ to the core, which is trusted and not verified.\n";	(void)markdown;	^lsp_verification_test$
xtu-models-written	compiler/artifact/src/interface.cpp	canonical_lines(entry.models, model_line)	canonical_lines(std::vector<Model>{}, model_line)	^unit_interface_test$|^e2e_containers$
xtu-models-exported	compiler/obligations/src/interface.cpp	entry.models.push_back(library_model(dependency.model));	(void)dependency;	^e2e_containers$|^unit_cross_unit_contracts_test$
xtu-models-carried	compiler/obligations/src/interface.cpp	entry.models.insert(entry.models.end(), imported.models.begin(), imported.models.end());	(void)imported.models;	^e2e_containers$|^unit_cross_unit_contracts_test$
xtu-models-imported	compiler/obligations/src/contracts.cpp	recorded->entry.models, recorded->entry.unsafe	std::vector<artifact::Model>{}, recorded->entry.unsafe	^e2e_containers$|^unit_cross_unit_contracts_test$
xtu-models-reported	compiler/obligations/src/trust.cpp	return !claim.library.empty() || std::ranges::any_of(claim.imported	return !claim.library.empty() || std::ranges::any_of(std::vector<ImportedDependency>{}	^e2e_containers$|^unit_cross_unit_contracts_test$
xtu-laws-exported	compiler/obligations/src/interface.cpp	for (const TrustedPremise& premise : claim.premises) {	for (const TrustedPremise& premise : std::vector<TrustedPremise>{}) {	^e2e_cross_tu$
xtu-unsafe-exported	compiler/obligations/src/interface.cpp	for (const UnsafeDependency& dependency : claim.unsafe) {	for (const UnsafeDependency& dependency : std::vector<UnsafeDependency>{}) {	^e2e_cross_tu$
xtu-laws-carried	compiler/obligations/src/interface.cpp	entry.premises.insert(entry.premises.end(), imported.premises.begin(), imported.premises.end());	(void)imported.premises;	^e2e_cross_tu$|^unit_cross_unit_contracts_test$
xtu-unsafe-carried	compiler/obligations/src/interface.cpp	entry.unsafe.insert(entry.unsafe.end(), imported.unsafe.begin(), imported.unsafe.end());	(void)imported.unsafe;	^e2e_cross_tu$|^unit_cross_unit_contracts_test$
xtu-dependency-exported	compiler/obligations/src/interface.cpp	entry.depends.push_back(artifact::Dependency{imported.symbol, imported.entry});	(void)imported.entry;	^e2e_cross_tu$|^unit_cross_unit_contracts_test$
xtu-dependencies-carried	compiler/obligations/src/interface.cpp	entry.depends.insert(entry.depends.end(), imported.depends.begin(), imported.depends.end());	(void)imported.depends;	^unit_cross_unit_contracts_test$
xtu-laws-imported	compiler/obligations/src/contracts.cpp	recorded->identity,     recorded->entry.premises,	recorded->identity,     std::vector<artifact::Premise>{},	^e2e_cross_tu$|^unit_cross_unit_contracts_test$
member-call-writes-object	clang/src/calls.cpp	const bool writes = (callee_receiver.has_value() && callee_receiver->writes() && !reads_receiver_only(callee)) ||	const bool writes = false ||	^negative_verified_methods$
const-receiver-mutable-member	clang/src/signature.hpp	if (constant && !leaf.mutable_member) {	if (constant && (true || !leaf.mutable_member)) {	^negative_verified_methods$
virtual-member-frame-checked	compiler/obligations/src/contracts_overrides.cpp	|| !same_effect) {	|| (false && !same_effect)) {	^unit_contracts_test$
virtual-call-dispatched	clang/src/expressions.cpp	if (clang_CXXMethod_isVirtual(referenced) != 0) {	if (false && clang_CXXMethod_isVirtual(referenced) != 0) {	^negative_virtual_functions$|^negative_verified_methods$
virtual-open-dispatch	clang/src/dispatch.cpp	if (linkage == CXLinkage_Internal || linkage == CXLinkage_UniqueExternal) {	if (true || linkage == CXLinkage_Internal || linkage == CXLinkage_UniqueExternal) {	^negative_virtual_functions$|^negative_verified_methods$
empty-dispatch-live	clang/src/declarations.cpp	if (live && bridge::record_fields	if (!live && bridge::record_fields	^scenario_classes_dynamic_dispatch$
empty-dispatch-anchor	clang/src/declarations.cpp	if (!scheduled && !base_source)	if (!scheduled || !base_source)	^e2e_virtual_functions$
empty-dispatch-constructor	clang/src/declarations.cpp	(bridge::base_decomposition(canonical).has_value() && !effectful_base_construction(canonical))	(bridge::base_decomposition(canonical).has_value())	^negative_virtual_functions$
virtual-templated-override	clang/src/dispatch.cpp	if (auto templated = signature.dispatch->templated_override(callee)) {	if (auto templated = signature.dispatch->templated_override(callee); false) {	^negative_virtual_functions$
virtual-unsafe-override	clang/src/dispatch.cpp	if (writes_unsafely(signature.unsafe_effects, target)) {	if (false && writes_unsafely(signature.unsafe_effects, target)) {	^negative_virtual_functions$
virtual-qualified-abstract	clang/src/dispatch.cpp	if (abstract_member(callee)) {	if (false && abstract_member(callee)) {	^negative_virtual_functions$
virtual-operator-dispatched	clang/src/dispatch.cpp	return !names_its_class;	return !names_its_class && clang_Cursor_isDynamicCall(call) != 0;	^negative_virtual_functions$
virtual-callee-of-the-call	clang/src/dispatch.cpp	clang_equalCursors(clang_getCursorReferenced(named), callee) != 0 &&	true &&	^negative_virtual_functions$
virtual-callee-names-class	clang/src/dispatch.cpp	clang_Cursor_isDynamicCall(named) == 0;	true;	^negative_virtual_functions$
third-party-override	clang/src/dispatch.cpp	const bool program = (templated || destroys) && !implementation_entity(cursor);	const bool program = (templated || destroys) && clang_Location_isInSystemHeader(clang_getCursorLocation(cursor)) == 0;	^negative_third_party_headers$
third-party-tuple-size	clang/src/decompositions.cpp	!implementation_entity(cursor)) {	clang_Location_isInSystemHeader(clang_getCursorLocation(cursor)) == 0) {	^negative_third_party_headers$
third-party-destruction	clang/src/types.cpp	in_std(primary) && library_entity(declaration);	in_std(primary) && clang_Location_isInSystemHeader(clang_getCursorLocation(declaration)) != 0;	^negative_third_party_headers$
third-party-candidates	clang/src/proof_instantiation.cpp	if (clang_isDeclaration(kind) == 0 || implementation_entity(cursor)) {	if (clang_Location_isInSystemHeader(clang_getCursorLocation(cursor)) != 0) {	^negative_third_party_headers$
third-party-partial-specialization	clang/src/proof_instantiation_hazards.cpp	if (!partially_specialized_.contains(key)) {	if (true || !partially_specialized_.contains(key)) {	^negative_third_party_headers$
third-party-effects	clang/src/effect_calls.cpp	if (implementation_entity(callee) || entry_marker(callee)) {	if (clang_Location_isInSystemHeader(clang_getCursorLocation(callee)) != 0 || entry_marker(callee)) {	^negative_third_party_headers$
implementation-any-namespace	clang/src/implementation_entities.cpp	return in_namespace ? implementation_namespace(outermost) : reserved_name(outermost);	return in_namespace || reserved_name(outermost);	^negative_third_party_headers$
implementation-global-scope	clang/src/implementation_entities.cpp	return in_namespace ? implementation_namespace(outermost) : reserved_name(outermost);	return !in_namespace || implementation_namespace(outermost);	^negative_third_party_headers$
implementation-specialized-for	clang/src/implementation_entities.cpp	if (!names_implementation_alone(identity, function && !member)) {	if (false && !names_implementation_alone(identity, function && !member)) {	^negative_third_party_headers$
implementation-parameter-names	clang/src/implementation_entities.cpp	reserved_name(take(clang_getCursorSpelling(child)));	true;	^negative_third_party_headers$
implementation-instantiated-from	clang/src/implementation_entities.cpp	return implementation_entity(definition_of(pattern));	return true;	^negative_third_party_headers$
implementation-friend-of	clang/src/implementation_entities.cpp	scope = declares_class(inside) ? inside : clang_getCursorSemanticParent(scope);	scope = declares_class(inside) && false ? inside : clang_getCursorSemanticParent(scope);	^negative_third_party_headers$
virtual-operator-boundary	clang/src/runtime_domain.cpp	if (detail::dispatched_dynamically(cursor, target))	if (clang_Cursor_isDynamicCall(cursor) != 0)	^e2e_trust_report_json$
override-unverified-refused	compiler/elaboration/src/elaborate.cpp	if (verified_symbols.contains(override.usr)) {	if (true || verified_symbols.contains(override.usr)) {	^negative_virtual_functions$
override-precondition-checked	compiler/obligations/src/contracts_overrides.cpp	owed.push_back(substitution(program, Origin::OverridePrecondition, function, base, range,	if (false) owed.push_back(substitution(program, Origin::OverridePrecondition, function, base, range,	^negative_virtual_functions$|^negative_verified_methods$
override-postcondition-checked	compiler/obligations/src/contracts_overrides.cpp	owed.push_back(substitution(program, Origin::OverridePostcondition, function, base,	if (false) owed.push_back(substitution(program, Origin::OverridePostcondition, function, base,	^negative_virtual_functions$|^negative_verified_methods$
override-measure-stated	compiler/obligations/src/contracts_overrides.cpp	if (overriding.empty())	if (false)	^negative_virtual_functions$
dispatch-relies-on-overrides	compiler/obligations/src/contracts_evaluation.cpp	scope.relied_on.push_back(overriding->second);	(void)overriding;	^negative_virtual_functions$
dispatch-recursion-ranking	compiler/obligations/src/contracts.cpp	if (ranked_path(target.usr, call.callee.usr, candidate.function->contract->measures.size()))	if (true || ranked_path(target.usr, call.callee.usr, candidate.function->contract->measures.size()))	^negative_virtual_functions$
constructor-empty-base-call	clang/src/constructions.cpp	if (call != nullptr && base.begin == base.end) {	if (false) {	^negative_constructors$
constructor-member-ready	clang/src/constructions.cpp	const bool ready = target_plan->initialized[i];	const bool ready = member || target_plan->initialized[i];	^negative_constructors$
constructor-summary-owed	clang/src/lowering.cpp	uninitialized.push_back(*local);	(void)local;	^negative_constructors$
constructor-caller-flags	clang/src/constructed_objects.cpp	        if (initialized[leaf]) {	        if (true) {	^negative_constructors$
constructor-precondition-member	compiler/elaboration/src/elaborate_contracts.cpp	reads_parameter(*expected, a_constructed_member); member != nullptr	reads_parameter(*expected, a_constructed_member); false && member != nullptr	^negative_constructors$
constructor-measure-entry	compiler/elaboration/src/elaborate_contracts.cpp	if (const auto* member = reads_parameter(*component, a_constructed_member))	if (const auto* member = reads_parameter(*component, a_constructed_member); false && member)	^negative_constructors$
constructor-postcondition-indeterminate	compiler/elaboration/src/elaborate_contracts.cpp	return parameter < initialized.size() && !initialized[parameter];	return false && !initialized[parameter];	^negative_constructors$
constructor-entry-member	compiler/elaboration/src/elaborate_contracts.cpp	where = Read::Anywhere;	(void)where;	^negative_constructors$
constructor-entry-unrefined	compiler/obligations/src/contracts_build.cpp	for (std::size_t index = function.constructed.value_or(0); index < function.parameters.size(); ++index) {	for (std::size_t index = 0; index < function.parameters.size(); ++index) {	^e2e_constructors$|^negative_constructors$
constructor-exception-destroys	clang/src/construction_unwinding.cpp	run_destruction(destroyed.subobjects, 0, object, locals, at,	run_destruction({}, 0, object, locals, at,	^negative_constructors$
constructor-initializer-unwinds	clang/src/construction_unwinding.cpp	return part.after <= step;	return false && part.after <= step;	^negative_constructors$
constructor-noexcept-initializer	clang/src/throwing_sites.cpp	if (ends_the_program(function, signature.cxx17_or_later)) {	if (false) {	^negative_constructors$
constructor-abstract-call	clang/src/constructors.cpp	if (!object.has_value() || (object->receiver && object->path.empty())) {	if (false) {	^negative_constructors$
constructor-abstract-this	clang/src/constructors.cpp	    if (kind == CXCursor_CXXThisExpr) {	    if (false) {	^negative_virtual_functions$
constructor-self-reference	clang/src/constructed_objects.cpp	        if (names(argument, declaration)) {	        if (false && names(argument, declaration)) {	^negative_constructors$
destructor-run-at-scope-exit	clang/src/destructions.cpp	        if (std::ranges::contains(open, scheduled.scope)) {	        if (true) {	^negative_destructors$
destructor-run-at-return	clang/src/destructions.cpp	    if (!alive_destroyed(locals).has_value()) {	    if (true) {	^negative_destructors$
destructor-scope-after-branch	clang/src/destructions.cpp	        known->scope = next.statements;	        static_cast<void>(next);	^scenario_classes_destructors_after_branches$
destructor-handed-members-site	clang/src/destructions.cpp	            checked->site = InitializedRead::Site::Destroyed;	            (void)checked;	^negative_destructors$
destructor-throw-unwinds	clang/src/exceptions.cpp	if (excepting(next, state) || unwinding.refusal.has_value()) {	if (false && (excepting(next, state) || unwinding.refusal.has_value())) {	^(negative_destructors|negative_exceptional_flow|negative_exception_handlers)$
destructor-exposed-call-recorded	clang/src/throwing_sites.cpp	    if ((named && declared_non_throwing(callee)) || (!prefix.empty() && spelling.starts_with(prefix))) {	    if ((named || declared_non_throwing(callee)) || (!prefix.empty() && spelling.starts_with(prefix))) {	^negative_destructors$
destructor-exposed-call-throwing	compiler/elaboration/src/throwing.cpp	    return !usr.empty() && !throwing.contains(usr) && std::ranges::any_of(functions, [&](const auto& candidate) {	    return !usr.empty() && (throwing.empty() || true) && std::ranges::any_of(functions, [&](const auto& candidate) {	^negative_destructors$
unsafe-binding-named	clang/src/unsafe.cpp	const CXCursor declaration = clang_getCursorReferenced(cursor);	const CXCursor declaration = clang_getCursorReferenced(cursor); if (decomposition_of(declaration).has_value()) return CXChildVisit_Continue;	^negative_unsafe_exits_adversarial$
unsafe-integer-copy	clang/src/unsafe.cpp	if (!integer_copy(statement)) {	if (!integer_copy(statement) || clang_getCursorKind(statement) == CXCursor_DeclStmt) {	^scenario_unsafe_effects_block_exits$
unsafe-local-references	clang/src/unsafe.cpp	if (!integer_copy(statement)) {	if (!integer_copy(statement) && clang_getCursorKind(statement) != CXCursor_DeclStmt) {	^scenario_unsafe_effects_block_exits$
unsafe-throw-while-alive	clang/src/unwinding.cpp	        return unsafe_throwing({statement}, false);	        return {};	^(negative_unsafe_exits_adversarial|negative_exception_handlers)$
unsafe-throwing-recorded	clang/src/body_entry.cpp	lowering.unsafe_throwing(uncaught_unsafe_blocks(cursor, members[body_index], invariant_prefix), true);	std::vector<Function::ExposedCall>{};	^negative_unsafe_exits_adversarial$
unsafe-throwing-fixpoint	compiler/elaboration/src/throwing.cpp	                first_unshown_unsafe(function, functions, throwing) != nullptr) {	                false) {	^negative_unsafe_exits_adversarial$
unsafe-throwing-constructor	clang/src/throwing_sites.cpp	    if (!alive.has_value() && tried == nullptr && !object) {	    if (!alive.has_value() && tried == nullptr) {	^negative_unsafe_exits_adversarial$
unsafe-throwing-terminates	clang/src/throwing_sites.cpp	    if (leaving && terminates) {	    if (leaving && terminates && false) {	^e2e_unsafe_exits_adversarial$
exposed-new	clang/src/throwing_sites.cpp	    if (kind == CXCursor_CXXNewExpr) {	    if (kind == CXCursor_CXXNewExpr && false) {	^negative_unsafe_exits_adversarial$
throwing-dynamic-cast	clang/src/throwing_sites.cpp	    if (kind == CXCursor_CXXDynamicCastExpr &&	    if (false && kind == CXCursor_CXXDynamicCastExpr &&	^negative_unsafe_exits_adversarial$
library-throwing-recorded	clang/src/body_entry.cpp	    function.throwing_sites = lowering.body_throwing_sites(scanned);	    function.throwing_sites = {};	^negative_exceptional_flow$
library-throwing-fixpoint	compiler/elaboration/src/throwing.cpp	                first_unshown_site(function, functions, throwing) != nullptr ||	                false ||	^negative_exceptional_flow$
library-throwing-constructor	clang/src/construction_steps.cpp	sites = initializer_sites(initialization);	sites.clear();	^negative_exceptional_flow$
unwinding-statement-edge	clang/src/control.cpp	        sites = statement_throwing_sites(statement);	        sites = {};	^(e2e|negative)_exceptional_flow$
unwinding-condition-edge	clang/src/unwinding.cpp	sites = declarator_throwing_sites(condition);	sites = {};	^(negative_exceptional_flow|negative_exception_handlers)$
unwinding-switch-edge	clang/src/switches.cpp	sites = declarator_throwing_sites(header.condition);	sites = {};	^negative_refused_twins$
unwinding-written-unknown	clang/src/unwinding.cpp	            (!every && !watch.written[index])) {	            (every || true)) {	^negative_exceptional_flow$
unwinding-covered-sites	clang/src/unwinding.cpp	        return std::ranges::any_of(covered_sites,	        return true || std::ranges::any_of(covered_sites,	^negative_exceptional_flow$
unwinding-later-declarator	clang/src/declarations.cpp	    if (index > 0 && clang_equalCursors(excepting_declarator, declaration) == 0 && excepting(next, locals)) {	    if (false && index > 0 && clang_equalCursors(excepting_declarator, declaration) == 0 && excepting(next, locals)) {	^(negative_exceptional_flow|negative_exception_handlers)$
unwinding-prune-shown	compiler/elaboration/src/elaborate_expressions.cpp	        if (shown_ && !order && std::ranges::all_of(edge->sites, [&](const clangbridge::ThrowingSite& site) {	        if ((shown_ && !order) || std::ranges::all_of(edge->sites, [&](const clangbridge::ThrowingSite& site) {	^(negative_destructors|negative_exceptional_flow)$
unwinding-collect-calls	compiler/obligations/src/walks.cpp	const auto* edge = std::get_if<vir::ExceptionalEdge>(&expression.node))	const auto* edge = std::get_if<vir::ExceptionalEdge>(&expression.node); edge && false)	^negative_objects_adversarial$
unwinding-walk-exceptional	compiler/obligations/src/contracts_conditions.cpp	        return walk(edge->operands[1], std::move(scope), loops);	        return {};	^(negative_destructors|negative_exceptional_flow)$
handlers-dispatch	clang/src/handlers.cpp	    if (frame != nullptr) {	    if (false) {	^negative_exception_handlers$
handlers-leave-block	clang/src/handlers.cpp	        return leave_scopes(frame->next, locals, at,	        return leave_scopes(from, locals, at,	^negative_exception_handlers$
handlers-match-same-type	clang/src/handlers.cpp	    if (clang_equalTypes(handler, object) != 0) {	    if (false) {	^negative_exception_handlers$
handlers-match-other-scalar	clang/src/handlers.cpp	        return Match::No;	        return Match::Maybe;	^e2e_exception_handlers$
handlers-parameter-bound	clang/src/handlers.cpp	if (!thrown.value.empty() && matches(parts->parameter, thrown) == Match::Yes) {	if (false) {	^e2e_exception_handlers$
handlers-parameter-by-value	clang/src/handlers.cpp	    if (clang_getCanonicalType(written).kind == CXType_Record) {	    if (false) {	^negative_exception_handlers$
handlers-parameter-read	clang/src/handlers.cpp	    if (!modeled) {	    if (!modeled && false) {	^negative_exception_handlers$
handlers-floating-read	clang/src/handlers.cpp	(type.kind == TypeKind::Int || type.kind == TypeKind::Bool)	(type.kind == TypeKind::Int || type.kind == TypeKind::Bool || type.kind == TypeKind::Float)	^negative_floating_forms$
handlers-exposed-in-try	clang/src/throwing_sites.cpp	    const TryFrame* tried = catching(&next);	    const TryFrame* tried = (static_cast<void>(next), nullptr);	^negative_exception_handlers$
handlers-edge-in-try	clang/src/handlers.cpp	    return (!destructions.empty() && alive_destroyed(locals).has_value()) || catching(&next) != nullptr;	    return static_cast<void>(next), !destructions.empty() && alive_destroyed(locals).has_value();	^e2e_exception_handlers$
handlers-frames-outside	clang/src/handlers.cpp	    frames.resize(std::min(frames.size(), frame.loops));	    frames.resize(frames.size());	^e2e_exception_handlers$
handlers-pause-watches	clang/src/handlers.cpp	        if (watch->active) {	        if (false) {	^e2e_exception_handlers$
handlers-rethrow	clang/src/exceptions.cpp	const std::expected<Thrown, std::string> again = rethrown(&next, locals);	const std::expected<Thrown, std::string> again = std::unexpected(std::string("no exception is handled here"));	^e2e_exception_handlers$
handlers-route-bound	clang/src/handlers.cpp	    if (++frame.entered > kMaxHandlerRoutes) {	    if (++frame.entered > kMaxHandlerRoutes * 4) {	^negative_exception_handlers$
function-try-special-member	compiler/frontend/src/recognizer_state.hpp	const bool block = verified.function_try && (constructor || destructor);	const bool block = false;	^(negative_constructors|negative_destructors)$
function-try-body-written	compiler/frontend/src/projection_declarations.cpp	if (verified.function_try && !verified.constructor && !verified.destructor) {	if (false) {	^(e2e_exception_handlers|unit_projection_test)$
function-try-handlers-delimited	compiler/frontend/src/recognizer_functions.cpp	        close = block_end(matching_parenthesis(tokens, close + 2) + 1);	        return block_end(matching_parenthesis(tokens, close + 2) + 1);	^(e2e_exception_handlers|unit_projection_test)$
throw-arm-taken	clang/src/throw_expressions.cpp	return lower_statement(raised->expression, next, locals, depth + 1);	static_cast<void>(raised); return normal(locals);	^e2e_exceptions$
throw-order-sibling	clang/src/throw_expressions.cpp	return ReadBefore{parts[sibling]};	return next_route(parts[1 - sibling], chosen, depth + 1);	^negative_exceptions$
throw-sequence-write	clang/src/exceptions.cpp	return unwind(after, thrown, &next, object, depth);	static_cast<void>(after); return unwind(locals, thrown, &next, object, depth);	^e2e_exceptions$
throw-type-matches	clang/src/handlers.cpp	return matches(parameter, thrown) == Match::Yes;	return !clang_Cursor_isNull(parameter);	^negative_exceptions$
throw-handler-scope	clang/src/handlers.cpp	search.parameters.resize(outer);	static_cast<void>(outer);	^negative_exceptions$
throw-computed-spec	clang/src/noexcept_bodies.cpp	return !exception_in_type || canonical_specification(function) != CXCursor_ExceptionSpecificationKind_None;	return !exception_in_type;	^negative_exceptions$
throw-computed-call	clang/src/noexcept_bodies.cpp	non_throwing_specification(canonical_specification(function)));	true);	^negative_exceptions$
throw-exception-object	clang/src/passed_objects.cpp	unstated_object(children.front(), &routing->refinements).has_value()) {	false) {	^e2e_exceptions$
throw-temporary-destruction	clang/src/throw_expressions.cpp	if (!temporaries_destroy_silently(value, &signature)) {	if (false) {	^negative_exceptions$
noexcept-verified-callee-shown	clang/src/throwing_sites.cpp	return ends_the_program(function, signature.cxx17_or_later) ? body_throwing_sites(root)	return false ? body_throwing_sites(root)	^negative_noexcept_bodies$
noexcept-catch-all-only	clang/src/noexcept_bodies.cpp	    const std::vector<CXCursor> last = children_of(parts.back());	    const std::vector<CXCursor> last{children_of(parts.back()).back()};	^negative_noexcept_bodies$
noexcept-handlers-scanned	clang/src/noexcept_bodies.cpp	        clang_visitChildren(parts[index], visitor, data);	        static_cast<void>(parts[index]);	^negative_noexcept_bodies$
throwing-caught-call	compiler/elaboration/src/throwing.cpp	                return site.callee_usr == call->callee_usr && site.location == node.location;	                return false && site.location == node.location;	^negative_noexcept_bodies$
throwing-typeid	clang/src/throwing_sites.cpp	    if (kind == CXCursor_CXXTypeidExpr) {	    if (false) {	^negative_unsafe_exits_adversarial$
throwing-dispatch-overrides	clang/src/throwing_sites.cpp	                sites.push_back(Function::ExposedCall{target, site->callee, std::string(), at});	                static_cast<void>(target);	^negative_unsafe_exits_adversarial$
throwing-default-arguments	clang/src/throwing_sites.cpp	                    throwing_sites(part, throws, closed, sites, depth + 1);	                    static_cast<void>(part);	^negative_unsafe_exits_adversarial$
throwing-member-initializers	clang/src/throwing_sites.cpp	            throwing_sites(initializer, throws, closed, sites, depth + 1);	            static_cast<void>(initializer);	^negative_unsafe_exits_adversarial$
throwing-destruction	clang/src/throwing_sites.cpp	    if (destruction_may_throw(type, 0)) {	    if (false && destruction_may_throw(type, 0)) {	^negative_unsafe_exits_adversarial$
unread-closed-allowlist	clang/src/throwing_sites.cpp	    if (closed && !read_construct(kind) && !deletes_scalar(cursor)) {	    if (false && closed && !read_construct(kind) && !deletes_scalar(cursor)) {	^negative_unsafe_exits_adversarial$
unread-scalar-delete	clang/src/throwing_sites.cpp	    return clang_getCursorKind(cursor) == CXCursor_CXXDeleteExpr && operand.size() == 1 &&	    return false && clang_getCursorKind(cursor) == CXCursor_CXXDeleteExpr && operand.size() == 1 &&	^e2e_unsafe_exits_adversarial$
unread-plain-initialization	clang/src/throwing_sites.cpp	    if (initializes && closed && !plain_object(type, 0)) {	    if (initializes && closed && false) {	^negative_unsafe_exits_adversarial$
unread-constructor-template	clang/src/throwing_sites.cpp	               clang_getTemplateCursorKind(part) == CXCursor_Constructor;	               false;	^negative_unsafe_exits_adversarial$
unread-closed-at-marker	clang/src/throwing_sites.cpp	    if (!closed && unsafe_marker_of(cursor, invariant_prefix).has_value()) {	    if (false && !closed && unsafe_marker_of(cursor, invariant_prefix).has_value()) {	^negative_unsafe_exits_adversarial$
unread-instantiated-fields	clang/src/object_parts.cpp	    clang_Type_visitFields(record, collect, &parts);	    static_cast<void>(collect);	^negative_unsafe_exits_adversarial$
unread-instantiated-bases	clang/src/object_parts.cpp	    clang_visitCXXBaseClasses(record, collect, &parts);	    static_cast<void>(record);	^negative_unsafe_exits_adversarial$
unread-provided-member	clang/src/throwing_sites.cpp	    return std::ranges::none_of(special_members(*record), provided) &&	    return (std::ranges::none_of(special_members(*record), provided) || true) &&	^negative_unsafe_exits_adversarial$
unread-destructor-specification	clang/src/throwing_sites.cpp	        if (!unresolved || clang_CXXMethod_isDefaulted(member) == 0) {	        if ((!unresolved || clang_CXXMethod_isDefaulted(member) == 0) && false) {	^negative_unsafe_exits_adversarial$
unread-converts	clang/src/throwing_sites.cpp	        closed && clang_isExpression(kind) != 0 && converting.has_value() &&	        false && closed && clang_isExpression(kind) != 0 && converting.has_value() &&	^negative_unsafe_exits_adversarial$
unread-converts-template	clang/src/throwing_sites.cpp	    found = found || std::ranges::any_of(children_of(*definition), templated) ||	    found = found || false ||	^negative_unsafe_exits_adversarial$
unread-converts-base	clang/src/throwing_sites.cpp	               return clang_getCursorKind(part) == CXCursor_CXXBaseSpecifier &&	               return false && clang_getCursorKind(part) == CXCursor_CXXBaseSpecifier &&	^negative_unsafe_exits_adversarial$
unread-thread-local	clang/src/throwing_sites.cpp	    if (closed && (kind == CXCursor_DeclRefExpr || kind == CXCursor_MemberRefExpr) && initialized_on_use(cursor)) {	    if (false && closed && (kind == CXCursor_DeclRefExpr || kind == CXCursor_MemberRefExpr) && initialized_on_use(cursor)) {	^negative_unsafe_exits_adversarial$
braced-value-rejection	clang/src/aggregate_values.cpp	    if (!type.representation.rejection.empty()) {	    if (false) {	^negative_destructor_casts_adversarial$
braced-value-structural	clang/src/aggregate_values.cpp	        return list + "forms an object of a type that is not modeled";	        return list;	^negative_member_forms_adversarial$
literal-whole-array	clang/src/value_initialization.cpp	            (whole || (!record && member_type.kind != TypeKind::Value)) &&	            false &&	^negative_brace_elision_adversarial$
literal-scalar-element	clang/src/value_initialization.cpp	            (whole || (!record && member_type.kind != TypeKind::Value)) &&	            (whole || !record) &&	^negative_brace_elision_adversarial$
literal-array-member	clang/src/value_initialization.cpp	member_type.kind == TypeKind::Value && member_type.representation.kind == source::RepresentationKind::Array;	member_type.kind == TypeKind::Value;	^negative_brace_elision_adversarial$
literal-not-list	clang/src/value_initialization.cpp	            clang_getCursorKind(element) != CXCursor_InitListExpr &&	            true &&	^e2e_struct_values$
flush-before-child	compiler/driver/src/process.cpp	    std::cout.flush();	    return;	^integration_report_streams$
flush-every-stream	compiler/driver/src/process.cpp	    static_cast<void>(std::fflush(stdout));	    static_cast<void>(std::fflush(nullptr));	^integration_installed_package$
constant-initializer-checked	clang/src/expressions.cpp	                if (!initializer_is_checked(referenced)) {	                if (false) {	^negative_global_constants$
constant-constexpr-read	clang/src/domains.cpp	        constant_expression = constant_expression || spelled == "constexpr";	        static_cast<void>(spelled);	^(negative_global_constants|negative_static_storage)$
constant-literal-only	clang/src/domains.cpp	    return kind == CXCursor_IntegerLiteral || kind == CXCursor_CharacterLiteral ||	    return true || kind == CXCursor_CharacterLiteral ||	^negative_global_constants$
constant-sign-unwrapped	clang/src/domains.cpp	        const bool sign =	        const bool sign = false &&	^(negative_global_constants|negative_static_storage)$
constant-enumerator-initializer	clang/src/domains.cpp	           (kind == CXCursor_DeclRefExpr &&	           (false &&	^negative_global_constants$
unread-thread-local-literal	clang/src/throwing_sites.cpp	    return kind != CXCursor_IntegerLiteral && kind != CXCursor_FloatingLiteral	    return kind != CXCursor_StringLiteral && kind != CXCursor_FloatingLiteral	^e2e_unsafe_exits_adversarial$
unread-thread-local-member	clang/src/throwing_sites.cpp	    if (closed && (kind == CXCursor_DeclRefExpr || kind == CXCursor_MemberRefExpr) && initialized_on_use(cursor)) {	    if (closed && (kind == CXCursor_DeclRefExpr) && initialized_on_use(cursor)) {	^negative_unsafe_exits_adversarial$
unread-thread-local-definition	clang/src/throwing_sites.cpp	    const CXCursor definition = clang_getCursorDefinition(variable);	    const CXCursor definition = variable;	^negative_unsafe_exits_adversarial$
destructor-postcondition-old-only	compiler/elaboration/src/elaborate_contracts.cpp	reads_parameter(part, a_destroyed_member, Read::OutsideEntryState);	reads_parameter(part, a_destroyed_member, Read::InEntryState);	^negative_verified_methods$
destructor-override-checked	clang/src/bridge.cpp	        if ((clang_getCursorKind(cursor) == CXCursor_CXXMethod || clang_getCursorKind(cursor) == CXCursor_Destructor) &&	        if (clang_getCursorKind(cursor) == CXCursor_CXXMethod &&	^negative_virtual_functions$
destructor-override-past-generated	clang/src/dispatch.cpp	        collect_overridden_destructors(base, depth + 1, found);	        (void)depth;	^negative_virtual_functions$
destructor-generated-widens	clang/src/dispatch.cpp	!overridden_destructors(cursor).empty() && generated_destructor_widens(cursor)) {	!overridden_destructors(cursor).empty() && generated_destructor_widens(cursor) && false) {	^negative_virtual_functions$
destructor-abstract-call	clang/src/signature.cpp	if (std::optional<std::string> refused = destructor_refusal(cursor)) {	if (std::optional<std::string> refused; refused) {	^negative_virtual_functions$
virtual-settled-receiver	clang/src/dispatch.cpp	if (!signature.own_dynamic_type || !signature.receiver.has_value() ||	if (!signature.receiver.has_value() ||	^negative_verified_methods$
virtual-settled-object	clang/src/dispatch.cpp	if (!bridge::most_derived_object(origin) && !provided_construction(origin).has_value()) {	if (false) {	^negative_virtual_functions$
destructor-member-destruction-owed	clang/src/destructions.cpp	if (!requires_program_destruction(type))	if (true || !requires_program_destruction(type))	^negative_destructors$
destructor-if-initializer-scope	clang/src/control.cpp	prefix.empty() ? &next : &end, head->constant};	prefix.empty() ? &end : &next, head->constant};	^(e2e_destructors|negative_destructors)$
destructor-for-initializer-scope	clang/src/control.cpp	header.exit = &end;	(void)end; header.exit = &next;	^(e2e_destructors|negative_destructors)$
destructor-loop-decision-outer	clang/src/loops.cpp	deciding.outer = header.exit;	deciding.outer = nullptr;	^negative_destructors$
base-decomposed-fields	clang/src/base_subobjects.cpp	    if (!decomposed_bases(record).empty()) {	    if (false) {	^e2e_base_conversion$|^e2e_multiple_inheritance$
base-branch-path	clang/src/access.cpp	return static_cast<std::uint32_t>((*outer)[(*inner)[*own]]);	return *own;	^negative_multiple_inheritance$
base-branch-embedding	clang/src/base_subobjects.cpp	branch * layout->width + i	i	^e2e_multiple_inheritance$
base-branch-shared	clang/src/base_subobjects.cpp	bases.size() != 1 || clang_isVirtualBase(bases.front())	bases.size() != 1	^negative_multiple_inheritance$
base-branch-projection	clang/src/expressions.cpp	while (const auto base = upcast_operand(object))	if (const auto base = upcast_operand(object))	^e2e_multiple_inheritance$
base-branch-diagnostic	clang/src/base_subobjects.cpp	layout->branches[index / layout->width]	layout->branches.front()	^negative_multiple_inheritance$
base-decomposed-names	clang/src/base_subobjects.cpp	return take(clang_getTypeSpelling(clang_getCursorType(owner))) + "::" + name;	return name;	^negative_base_conversion$
base-field-selected	clang/src/expressions.cpp	record ? position == i : components[i].name == name	record ? position == 0 && i == 0 : components[i].name == name	^e2e_base_conversion$
base-field-gap	clang/src/types.cpp	if (model.components.size() == before)	if (model.components.size() < before)	^negative_verified_storage$
base-field-ordinal	clang/src/types.cpp	model.omitted_fields.push_back(ordinal);	model.omitted_fields.push_back(ordinal + 1);	^negative_verified_storage$
reference-converted-copy	clang/src/declarations.cpp	original.kind != clang_getCanonicalType(value_type).kind	original.kind == clang_getCanonicalType(value_type).kind	^e2e_verified_locals$
reference-converted-width	clang/src/declarations.cpp	original.kind != clang_getCanonicalType(value_type).kind	convert_type(original).width != type.width	^e2e_verified_locals$
reference-direct-alias	clang/src/declarations.cpp	original.kind != clang_getCanonicalType(value_type).kind	true	^negative_verified_locals$
binding-record-identity	clang/src/access.cpp	member(bound->member, *position);	member(bound->member, 0);	^negative_structured_bindings$
binding-record-copy	clang/src/decompositions.cpp	if (!shape || !shape->reference)	if (!shape)	^negative_structured_bindings$
binding-record-reference	clang/src/decompositions.cpp	if (!shape || !shape->reference)	if (!shape || shape->reference)	^e2e_structured_bindings$
binding-record-overlap	clang/src/write_scan.cpp	mark_access(*bound, scan);	(void)bound;	^e2e_structured_bindings$
throw-unreachable-tail	clang/src/control.cpp	kind == CXCursor_BreakStmt || kind == CXCursor_ContinueStmt) {	kind == CXCursor_BreakStmt || kind == CXCursor_ContinueStmt || kind == CXCursor_CXXThrowExpr) {	^e2e_exceptional_flow$
throw-ordinary-successor	clang/src/control.cpp	return lower_throw(strip_parens(statement), next, locals, depth);	return lower_statements(next, locals, depth + 1);	^negative_exceptional_flow$
base-reference-prefix	clang/src/access.cpp	if ((*positions)[index] != index)	if (false)	^negative_base_conversion$
base-reference-const	clang/src/access.cpp	if (!positions || positions->empty())	if (true)	^scenario_classes_inheritance$
using-declaration-lookup	clang/src/declarations.cpp	if (clang_getCursorKind(declaration) == CXCursor_UsingDeclaration) {	if (false) {	^scenario_templates_lookup$
base-decomposed-data-only	clang/src/base_subobjects.cpp	    if (!plain) {	    if (false) {	^negative_base_conversion$
base-decomposed-shared	clang/src/base_subobjects.cpp	        if (shared && among(walk.shared, identity)) {	        if (false) {	^e2e_multiple_inheritance$
base-decomposed-repeated	clang/src/base_subobjects.cpp	        if (among(walk.subobjects, identity) || (!shared && among(walk.shared, identity))) {	        if (false) {	^negative_base_conversion$|^negative_multiple_inheritance$
base-decomposed-refused-otherwise	clang/src/types.cpp	bridge::base_decomposition(canonical);	bridge::base_decomposition(canonical); false &&	^negative_base_conversion$
base-decomposed-upcast-members	clang/src/base_upcasts.cpp	            base.operands.push_back(assembled->operands[position]);	            base.operands.push_back(assembled->operands[member]);	^e2e_multiple_inheritance$
base-prefix-member-access	clang/src/expressions.cpp	while (const auto base = upcast_operand(object))	while (const auto base = std::optional<CXCursor>{})	^e2e_base_conversion$
base-prefix-reference-cast	clang/src/expressions.cpp	            if (kind != CXCursor_CXXFunctionalCastExpr && upcast_operand(*operand).has_value()) {	            if (kind != CXCursor_CXXFunctionalCastExpr && false) {	^e2e_base_conversion$
base-prefix-initializer-offset	clang/src/declarations.cpp	            positional_leaves(type, clang_getCursorType(list), elements, next, offset, written, prefix, leaves)) {	            positional_leaves(type, clang_getCursorType(list), elements, next, (static_cast<void>(offset), 0), written, prefix, leaves)) {	^e2e_base_conversion$|^e2e_multiple_inheritance$
base-decomposed-initializer-braces	clang/src/declarations.cpp	            if (given && !whole && clang_getCursorKind(strip_parens(elements[first])) != CXCursor_InitListExpr) {	            if (false) {	^negative_base_conversion$
base-prefix-handed-written	clang/src/calls.cpp	        if (derived.has_value()) {	        if (false) {	^negative_base_conversion$
base-handed-to-unsafe-code	clang/src/calls.cpp	if (derived.has_value() && unsafe_callee) {	if (false) {	^negative_base_conversion$
base-group-member-positions	clang/src/aggregate_effects.cpp	reached.front().index = static_cast<std::uint32_t>(member - group.base->begin());	(void)member;	^e2e_base_objects$|^negative_base_objects$
base-group-own-members-apart	clang/src/aggregate_effects.cpp	if (!inside(group, entry.path).has_value()) {	if (false) {	^e2e_base_objects$
base-assigned-from-derived	clang/src/aggregate_effects.cpp	: body.evaluate(bridge::handed_upcast(given).has_value() ? given : designated_object(given), state,	: body.evaluate(designated_object(given), state,	^e2e_base_objects$|^negative_base_objects$
base-copied-from-derived	clang/src/aggregate_values.cpp	depth < kMaxExpressionDepth && !bridge::handed_upcast(current).has_value(); ++depth) {	depth < kMaxExpressionDepth; ++depth) {	^e2e_base_objects$|^negative_base_objects$
base-call-write-scanned	clang/src/write_scan.cpp	bridge::handed_object(call_argument(cursor, callee, static_cast<unsigned>(index)));	strip_parens(call_argument(cursor, callee, static_cast<unsigned>(index)));	^e2e_base_objects$|^negative_base_objects$
base-assignment-scanned	clang/src/write_scan.cpp	const CXCursor assigned = bridge::handed_object(clang_Cursor_getArgument(cursor, 0));	const CXCursor assigned = clang_Cursor_getArgument(cursor, 0);	^negative_base_objects$
object-reference-cast	clang/src/access.cpp	return *source;	return value;	^negative_destructors$
object-reference-resolved	clang/src/access.cpp	std::optional<BoundObject> bound = bound_through(clang_getCursorReferenced(cursor), followed);	std::optional<BoundObject> bound = false ? bound_through(clang_getCursorReferenced(cursor), followed) : std::nullopt;	^e2e_object_references$
object-reference-fixed	clang/src/selected_references.cpp	fixed.fixes_indices = true;	fixed.fixes_indices = false;	^(e2e|negative)_object_references$
object-reference-own-type	clang/src/access.cpp	if (!names_one(named)) {	if (false) {	^negative_object_references$
object-reference-inside-extent	clang/src/declarations.cpp	if (!bound->selected() && outside_extent(bound->named)) {	if (false && !bound->selected() && outside_extent(bound->named)) {	^negative_object_references$
object-reference-refinement	clang/src/declarations.cpp	if (!stated->empty() && *stated != *held) {	if (false) {	^negative_object_references$
object-reference-unsequenced	clang/src/nested_effects.cpp	if (const std::optional<BoundObject> bound = bound_object(declaration)) {	if (const std::optional<BoundObject> bound = std::nullopt) {	^negative_object_references$
object-reference-unsafe	clang/src/unsafe.cpp	found.insert(clang_hashCursor(bound->access.declaration));	(void)bound;	^negative_object_references$
object-reference-read-whole	clang/src/expressions.cpp	return build_expression(bound->named, signature, locals, depth + 1);	(void)bound;	^e2e_object_references$
object-reference-member-written	clang/src/write_scan.cpp	return find_local(locals, access->declaration, access->path);	return std::nullopt;	^e2e_object_references$
base-prefix-handed-reached	clang/src/calls.cpp	        if (reached || !tracked) {	        if (!tracked) {	^negative_base_conversion$
member-refinement-kept	clang/src/signature.cpp	converted.refinements = std::move(*declared);	(void)declared;	^negative_verified_methods$
container-element-refinement-kept	clang/src/refinements.cpp	auto refinements = named_refinements(element, *known, {.argument = true});	auto refinements = decltype(named_refinements(element, *known, {.argument = true})){};	^negative_containers$|^negative_integration_ledger$
reference-aggregate-witness	clang/src/body_entry.cpp	if (parameter.type.kind == TypeKind::Value && source::aliases_storage(parameter.passing) &&	if (false && parameter.type.kind == TypeKind::Value && source::aliases_storage(parameter.passing) &&	^negative_verified_storage$|^negative_member_storage$
unsafe-member-write-rooted	clang/src/unsafe.cpp	return !access->dereferenced && clang_equalCursors(access->declaration, declaration) != 0;	return access->path.empty() && !access->dereferenced && clang_equalCursors(access->declaration, declaration) != 0;	^negative_unsafe_boundary$
alias-write-charged	clang/src/writes.cpp	        require(locals[index].type);	        (void)index;	^negative_verified_methods$
alias-write-validity-from-prior	clang/src/writes.cpp	const bool valid = valid_versions.contains(locals[index].version);	const bool valid = true;	^negative_verified_methods$
return-charges-unestablished	clang/src/lowering.cpp	if (!valid_versions.contains(locals[local].version) && carries_refinement(locals[local].type)) {	if (false) {	^negative_verified_methods$|^negative_cross_feature$
call-effect-refinement-charged	compiler/obligations/src/contracts_evaluation.cpp	const auto required = membership(program_, effect.declared, arguments[effect.argument]);	const auto required = membership(program_, effect.declared.erased(), arguments[effect.argument]);	^negative_verified_methods$|^negative_cross_feature$
unsafe-reach-counted-valid	clang/src/unsafe_calls.cpp	new_generation(place, run.what);	new_generation(place, run.what); valid_versions.insert(place.version);	^negative_verified_methods$|^negative_cross_feature$
loop-head-counted-valid	clang/src/loops.cpp	"the loop at " + describe_location(header.statement) + ", which may change it");	"the loop at " + describe_location(header.statement) + ", which may change it"); valid_versions.insert(frame.head[index].version);	^negative_cross_feature$
read-only-position-kept-apart	clang/src/calls.cpp	if (!position.writable && !reached_by_a_write(position.storage)) {	if (!position.writable && (true || !reached_by_a_write(position.storage))) {	^negative_verified_methods$|^e2e_verified_methods$
call-effect-common-alias-model	clang/src/calls.cpp	[&](std::size_t written) { return may_alias(state[written], state[other]); })) {	[&](std::size_t written) { return false && may_alias(state[written], state[other]); })) {	^negative_verified_methods$
pointer-receiver-capability	clang/src/formed_places.cpp	auto checked = reach_pointee(state, object->access, kind, terms);	std::optional<PointeeBounds> checked = reach_pointee(state, object->access, kind, terms).value_or(PointeeBounds{});	^negative_verified_methods$
rvalue-receiver-is-the-object	clang/src/call_objects.cpp	return strip_parens(clang_Cursor_getArgument(expression, 0));	return (void)clang_Cursor_getArgument(expression, 0), expression;	^e2e_verified_methods$
volatile-member-function-refused	clang/src/signature.cpp	if (volatile_member_function(cursor)) {	if (false && volatile_member_function(cursor)) {	^negative_verified_methods$
signed-overflow-owed	compiler/obligations/src/definedness.cpp	return type.is_integer() && type.integer_type().is_signed && !type.is_domain();	return false && type.is_integer();	^negative_signed_arithmetic$|^negative_integration_ledger$|^negative_cross_feature$
zero-divisor-owed	compiler/obligations/src/definedness.cpp	site(Definedness::ZeroDivisor);	(void)0;	^negative_signed_arithmetic$
quotient-zero-case	compiler/automation/src/operand_cases.cpp	offer(quotients, term);	static_cast<void>(term);	^(unit_arithmetic_test|e2e_unsigned_quotients)$
quotient-zero-product	compiler/automation/src/quotients.cpp	if (zeros.zero_product(q)) {	if (false && zeros.zero_product(q)) {	^(unit_arithmetic_test|e2e_unsigned_quotients)$
quotient-overflow-owed	compiler/obligations/src/definedness.cpp	site(Definedness::QuotientOverflow);	(void)0;	^negative_signed_arithmetic$
shift-count-owed	compiler/obligations/src/definedness.cpp	site(Definedness::ShiftCount);	(void)0;	^(negative_bit_operations|negative_bit_operations_adversarial)$
negative-shift-owed	compiler/obligations/src/definedness.cpp	site(Definedness::NegativeShift);	(void)0;	^(negative_bit_operations|negative_bit_operations_adversarial)$
shift-overflow-owed	compiler/obligations/src/definedness.cpp	site(Definedness::ShiftOverflow);	(void)0;	^(negative_bit_operations|negative_bit_operations_adversarial)$
shift-count-lower-bound	compiler/obligations/src/definedness.cpp	if (count.type.integer_type().is_signed) {	if (false && count.type.integer_type().is_signed) {	^(negative_bit_operations|negative_bit_operations_adversarial)$
shift-count-below-width	compiler/obligations/src/definedness.cpp	kernel::Term::literal(stated, integer.width));	kernel::Term::literal(stated, integer.width + 1));	^(negative_bit_operations|negative_bit_operations_adversarial)$
negative-shift-operand-bound	compiler/obligations/src/definedness.cpp	holds(kernel::PrimOp::LessEqual, integer, kernel::Term::literal(integer, 0), std::move(*shifted));	holds(kernel::PrimOp::LessEqual, integer, kernel::Term::literal(integer, -1), std::move(*shifted));	^(negative_bit_operations|negative_bit_operations_adversarial)$
shift-overflow-bound	compiler/obligations/src/bits.cpp	return kernel::maximum_value(type) >> count;	return (kernel::maximum_value(type) >> count) + 1;	^(unit_bit_operations_test|negative_bit_operations|negative_bit_operations_adversarial)$
shift-count-selection	compiler/obligations/src/bits.cpp	Term below = apply(PrimOp::Less, count_type, count, Term::literal(count_type, middle));	Term below = apply(PrimOp::LessEqual, count_type, count, Term::literal(count_type, middle));	^(unit_bit_operations_test|e2e_bit_operations|e2e_bit_operations_adversarial|negative_bit_operations|negative_bit_operations_adversarial)$
shift-scale-power	compiler/obligations/src/bits.cpp	                              [&](std::uint16_t position) { return literal(type, power(position)); });	                              [&](std::uint16_t position) { return literal(type, power(position) * 2); });	^(unit_bit_operations_test|e2e_bit_operations|e2e_bit_operations_adversarial|negative_bit_operations|negative_bit_operations_adversarial)$
bit-mask-run-lower-bits	compiler/obligations/src/bits.cpp	runs.push_back(first == 0 ? std::move(upper)	runs.push_back(first != 65535 ? std::move(upper)	^(unit_bit_operations_test|e2e_bit_operations|e2e_bit_operations_adversarial|negative_bit_operations|negative_bit_operations_adversarial)$
bit-and-both-operands	compiler/obligations/src/bits.cpp	Term both = apply(PrimOp::MulWrap, bits, bit(bits, lhs, position), bit(bits, rhs, position));	Term both = apply(PrimOp::MulWrap, bits, bit(bits, lhs, position), bit(bits, rhs, 0));	^(unit_bit_operations_test|e2e_bit_operations|e2e_bit_operations_adversarial|negative_bit_operations|negative_bit_operations_adversarial)$
bit-or-from-and	compiler/obligations/src/bits.cpp	return apply(PrimOp::SubWrap, bits, std::move(total), std::move(both));	return apply(PrimOp::AddWrap, bits, std::move(total), std::move(both));	^(unit_bit_operations_test|e2e_bit_operations|e2e_bit_operations_adversarial|negative_bit_operations|negative_bit_operations_adversarial)$
bit-xor-from-and	compiler/obligations/src/bits.cpp	apply(PrimOp::MulWrap, bits, literal(bits, 2), std::move(both)));	apply(PrimOp::MulWrap, bits, literal(bits, 1), std::move(both)));	^(unit_bit_operations_test|e2e_bit_operations|e2e_bit_operations_adversarial|negative_bit_operations|negative_bit_operations_adversarial)$
bit-complement-greatest	compiler/obligations/src/bits.cpp	result = apply(PrimOp::SubWrap, bits, Term::literal(bits, mask), value);	result = apply(PrimOp::SubWrap, bits, Term::literal(bits, mask - 1), value);	^(unit_bit_operations_test|e2e_bit_operations|e2e_bit_operations_adversarial|negative_bit_operations|negative_bit_operations_adversarial)$
bit-constant-fold	compiler/obligations/src/bits.cpp	return static_cast<kernel::Wide>(a | b);	return static_cast<kernel::Wide>(a ^ b);	^(unit_bit_operations_test|e2e_bit_operations|e2e_bit_operations_adversarial|negative_bit_operations|negative_bit_operations_adversarial)$
bit-term-bound-refused	compiler/obligations/src/bits.cpp	if (stated <= kMaxBitTermNodes) {	if (stated <= kMaxBitTermNodes * 65536) {	^negative_bit_term_bound$
bit-term-bound-cumulative	compiler/obligations/src/generate_terms.cpp	bit_nodes_ += detail::bitwise_nodes(	bit_nodes_ = detail::bitwise_nodes(	^negative_bit_term_bound$
bit-xor-verify-tree	compiler/obligations/src/bits.cpp	pair != combined(BitOperation::Xor, bits, a, b, conjoined(bits, a, b))	pair == combined(BitOperation::Xor, bits, a, b, conjoined(bits, a, b))	^unit_bit_operations_test$
bit-xor-cancel-other	compiler/obligations/src/bits.cpp	a == other ? &b : b == other ? &a : nullptr	a == other ? &a : b == other ? &b : nullptr	^scenario_arithmetic_exclusive_or$
bit-disjoint-divisor	compiler/obligations/src/bits.cpp	limit->value % divisor->value == 0	limit->value % divisor->value != 0	^unit_bit_operations_test$
bit-disjoint-source	compiler/obligations/src/bits.cpp	reduced->arguments[0] != removed->arguments[0]	reduced->arguments[0] == removed->arguments[0]	^unit_bit_operations_test$
bit-coverage-xor-product	compiler/obligations/src/coverage_bit_values.hpp	factor->back() != and_terms(t, sum->front(), sum->back())	factor->back() == and_terms(t, sum->front(), sum->back())	^unit_bit_operations_test$
bit-term-bound-shift-charged	compiler/obligations/src/generate_terms.cpp	bit_nodes_ += detail::shift_nodes(	bit_nodes_ += 0 * detail::shift_nodes(	^negative_bit_term_bound$
bit-term-bound-shift-condition	compiler/obligations/src/definedness.cpp	oversized_bit_term(shift_nodes(true, binary->every_operand, integer, *shifted, *count), true)) {	oversized_bit_term(0, true)) {	^negative_bit_term_bound$
throw-value-evaluated	compiler/obligations/src/contracts_conditions.cpp	for (const vir::Expr& operand : thrown->operands) {	for (const vir::Expr& operand : thrown->operands) { continue;	^negative_exceptions$
throw-nothing-proven	compiler/obligations/src/contracts_build.cpp	if (generated.obligations.empty()) {	if (false && generated.obligations.empty()) {	^negative_exceptions$
shift-mode-cxx20-threshold	compiler/elaboration/src/elaborate_expressions.cpp	constexpr std::uint32_t kCxx20 = 202002;	constexpr std::uint32_t kCxx20 = 201703;	^(negative_bit_operations_adversarial|negative_feature_interactions)$
shift-cxx20-floored	compiler/obligations/src/bits.cpp	if (left || !every_operand || type.signedness != kernel::Signedness::Signed) {	if (left || every_operand || type.signedness != kernel::Signedness::Signed) {	^(unit_bit_operations_test|e2e_shift_modes|negative_bit_operations_adversarial)$
existential-equality-definedness	compiler/obligations/src/generate_propositions.cpp	return Specification{detail::requiring(*required, *truth), std::move(*required), std::move(*truth)};	return Specification{*truth, std::move(*required), std::move(*truth)};	^negative_feature_interactions$
existential-condition-definedness	compiler/obligations/src/specification_connectives.cpp	return Specification{requiring(*required, truth), std::move(*required), std::move(truth)};	return Specification{truth, std::move(*required), std::move(truth)};	^negative_feature_interactions$
disjunct-left-definedness	compiler/obligations/src/specification_connectives.cpp	auto required = conjoined(left.required, selected(kernel::Proposition::disjunction));	auto required = conjoined(left.required, selected(kernel::Proposition::disjunction)); left.required.reset();	^negative_specification_disjunct_definedness$
premise-definedness	compiler/obligations/src/specification_connectives.cpp	case Combination::Implication: {	case Combination::Implication: { left.required.reset();	^negative_specification_disjunct_definedness$
specification-node-bound	compiler/obligations/src/specification_connectives.cpp	if (largest > kMaxSpecificationNodes) {	if (largest > kMaxSpecificationNodes * 65536) {	^negative_specification_chains$
connective-selected-definedness	compiler/obligations/src/specification_connectives.cpp	return form(left.truth, *right.required);	static_cast<void>(form); return std::nullopt;	^negative_specification_chains$
disjunct-stated-right-definedness	compiler/obligations/src/specification_connectives.cpp	kernel::Proposition::disjunction(left.truth, std::move(right.stated)));	kernel::Proposition::disjunction(left.truth, std::move(right.truth)));	^negative_specification_chains$
recheck-assumption-without-premises	compiler/artifact/src/evidence_recheck.cpp	if (obligation.premises.empty()) {	if (true) {	^unit_evidence_test$
recheck-assumption-named	compiler/artifact/src/evidence_recheck.cpp	if (obligation.subject.empty()) {	if (false) {	^unit_evidence_test$
recheck-assumption-typed	compiler/artifact/src/evidence_recheck.cpp	kernel::CoreLimits{}); typed)	kernel::CoreLimits{}); typed || !typed)	^unit_evidence_test$
recheck-assumption-stays-trusted	compiler/artifact/src/evidence_recheck.cpp	checked.status = RecheckStatus::Trusted;	checked.status = RecheckStatus::Proven;	^unit_evidence_test$
recheck-bounded-list	compiler/artifact/src/evidence_recheck.cpp	if (obligation.premises.size() >= kMaxEvidenceDepth) {	if (obligation.premises.size() > kMaxEvidenceDepth) {	^unit_evidence_test$
typed-law-dependency	compiler/artifact/src/evidence_schema.cpp	shape(edge.parts[0], "d" + earlier.identity, 0)	!edge.parts.empty()	^unit_evidence_test$
law-proof-lemma-identity	compiler/artifact/src/evidence_schema.cpp	shape(step.parts[0], "d" + earlier.identity, 0)	!step.parts.empty()	^unit_evidence_test$
law-proof-lemma-context	compiler/artifact/src/evidence_schema.cpp	prior[0].parts == ctx && prior[1].parts == given	prior[1].parts == given	^unit_evidence_test$
law-proof-lemma-premises	compiler/artifact/src/evidence_schema.cpp	== ctx && prior[1].parts == given	== ctx	^unit_evidence_test$
law-proof-assumption	compiler/artifact/src/evidence_schema.cpp	std::ranges::find(given.parts, law.parts[2]) != given.parts.end()	!given.parts.empty()	^unit_evidence_test$
law-proof-binder-rebase	compiler/artifact/src/evidence_schema.cpp	premise = detail::rebase(premise, scope, scope + 1);	premise = detail::rebase(premise, scope, scope);	^unit_evidence_test$
law-proof-antecedent	compiler/artifact/src/evidence_schema.cpp	require(shape(goal, "imp", 2) && given.size() < kDepth	require(goal.parts.size() == 2 && given.size() < kDepth	^unit_evidence_test$
law-proof-evidence-goal	compiler/driver/src/math_proofs.cpp	while (conclusion != reading.statement.parts.at(2)) {	while (false) {	^(e2e_typed_laws|e2e_math_proof_bindings)$
law-proof-fresh-name	compiler/driver/src/math_proofs.cpp	check(!name.empty() && !bound, law,	static_cast<void>(bound); check(!name.empty(), law,	^e2e_typed_laws$
typed-law-result	compiler/artifact/src/evidence_schema.cpp	apply(prior[2]) == law.parts[2]	apply(prior[2]).tag == law.parts[2].tag	^unit_evidence_test$
typed-law-level	compiler/artifact/src/evidence_schema.cpp	universe(lookup(formal, index)) == level	universe(lookup(formal, index)).tag == level.tag	^unit_evidence_test$
typed-law-base	compiler/artifact/src/evidence_schema_types.cpp	context[base.slot].tag == "level"	context[base.slot].tag != "level"	^unit_evidence_test$
typed-law-successor	compiler/artifact/src/evidence_schema.cpp	++level.slot;	++level.slot; ++level.slot;	^unit_evidence_test$
typed-law-offset	compiler/artifact/src/evidence_schema.cpp	level.slot += sort.slot;	level.slot = sort.slot;	^unit_evidence_test$
typed-law-depth	compiler/artifact/src/evidence_schema.cpp	out.slot = frame.target + (n.slot - frame.source);	out.slot = n.slot;	^unit_evidence_test$
typed-law-beta	compiler/artifact/src/evidence_schema.cpp	arguments.emplace(here + i, std::move(out.parts[i]));	arguments.emplace(here + i, std::move(out.parts[out.parts.size() - 1 - i]));	^unit_evidence_test$
typed-law-capture	compiler/artifact/src/evidence_schema.cpp	n.slot < frame.keep	n.slot <= frame.keep	^unit_evidence_test$
typed-law-field	compiler/artifact/src/evidence_schema.cpp	a.parts.front() == b.parts.front()	a.parts.size() == b.parts.size()	^e2e_typed_laws$
typed-law-dictionary	compiler/artifact/src/evidence_schema.cpp	same_structure(formals[i], other)	other.tag == "dict"	^e2e_typed_laws$
typed-law-field-type	compiler/artifact/src/evidence_telescopes.cpp	fields.insert(field.parts[0].tag).second	!fields.insert(field.parts[0].tag).first->empty()	^unit_evidence_test$
typed-law-guard	compiler/artifact/src/evidence_schema.cpp	result = N{"and", 0, {std::move(result), std::move(fact)}};	(void)fact;	^e2e_typed_laws$
typed-law-reflection-use	compiler/artifact/src/evidence_schema.cpp	conversions.reflection(fact, context);	(void)context;	^e2e_typed_laws$
typed-law-reflection-discharge	compiler/artifact/src/evidence_schema.cpp	result = N{"and", 0, {std::move(result), std::move(fact)}};	if (fact.tag != "all") result = N{"and", 0, {std::move(result), std::move(fact)}};	^e2e_typed_laws$
typed-law-head	compiler/artifact/src/evidence_schema.cpp	a.tag == b.tag && a.slot == b.slot &&	a.tag == b.tag &&	^e2e_typed_laws$
typed-law-returned-head	compiler/artifact/src/evidence_schema.cpp	first = a.tag == "invoke" ? 1 : 0	first = a.tag == "call" ? 0 : 1	^e2e_typed_laws$
typed-law-returned-argument	compiler/artifact/src/evidence_schema.cpp	i = first + 1; i < a.parts.size()	i = first + (a.tag == "result_call" ? 2 : 1); i < a.parts.size()	^e2e_typed_laws$
typed-law-returned-wire	compiler/artifact/src/evidence_schema_io.cpp	node.tag != "result_call"	node.tag != "disabled_internal_check"	^unit_evidence_test$
typed-law-returned-domain	compiler/artifact/src/evidence_definitions.cpp	if (infer_type(term.parts[i], context) != type.parts[i - offset])	if (offset && infer_type(term.parts[i], context) != type.parts[i - offset])	^unit_evidence_test$
typed-law-argument	compiler/artifact/src/evidence_schema.cpp	if (a.parts[i] != b.parts[i])	if (a.parts[i] == b.parts[i])	^e2e_typed_laws$
typed-law-index	compiler/artifact/src/evidence_schema.cpp	apply(from) == to	apply(from).tag == to.tag	^e2e_typed_laws$
typed-law-transport	compiler/artifact/src/evidence_schema_types.cpp	args[2] == N{"eq", 0, {t.parts[1], args[1]}}	args[2].tag == "eq"	^unit_evidence_test$
typed-law-lift	compiler/artifact/src/evidence_schema_types.cpp	t.slot == args[2].slot	t.slot != 0	^unit_evidence_test$
typed-law-local-domain	compiler/artifact/src/evidence_schema_types.cpp	n.slot < scope	n.slot <= scope	^unit_evidence_test$
typed-law-witness	compiler/artifact/src/evidence_definitions.cpp	witness.tag == "witness" && index < kDepth	index < kDepth	^unit_evidence_test$
typed-law-sequence	compiler/artifact/src/evidence_schema_types.cpp	args[2] == N{"lt", 0, {args[1], N{"size", 0, {args[0]}}}}	args[2].tag == "lt"	^unit_evidence_test$
typed-law-map	compiler/artifact/src/evidence_schema_types.cpp	args[2] == N{"contains", 0, {args[0], args[1]}}	args[2].tag == "contains"	^e2e_typed_laws$
typed-law-finite	compiler/artifact/src/evidence_schema.cpp	shape(n.parts[1], "nat_lit", 0)	n.parts.size() == 2	^e2e_typed_laws$
typed-law-iff	compiler/artifact/src/evidence_schema.cpp	std::move(ab), std::move(ba)	std::move(ab), truth()	^e2e_typed_laws$
typed-law-pi-call	compiler/artifact/src/evidence_schema_types.cpp	infer(arg, context) == expected	infer(arg, context).tag == expected.tag	^unit_evidence_test$
typed-law-pi-lambda	compiler/artifact/src/evidence_schema.cpp	part == domain, "dependent lambda type mismatch"	part.tag == domain.tag, "dependent lambda type mismatch"	^e2e_typed_laws$
typed-law-pi-ref	compiler/artifact/src/evidence_schema.cpp	expected == actual[arg.slot]	expected.tag == actual[arg.slot].tag	^e2e_typed_laws$
typed-law-fiber	compiler/artifact/src/evidence_telescopes.cpp	if (domain != level)	if (domain.tag != level.tag)	^e2e_typed_laws$
typed-law-family-index	compiler/artifact/src/evidence_telescopes.cpp	if (infer_type(index, context) != domain)	if (infer_type(index, context).tag.empty())	^e2e_typed_laws$
typed-law-family-body	compiler/artifact/src/evidence_schema.cpp	require(ordinary(body), "expected a family of value types")	require(!body.tag.empty(), "expected a family of value types")	^e2e_typed_laws$
typed-law-family-closure	compiler/artifact/src/evidence_schema.cpp	"rigid" : "ref", actual.size()}}, 0);	"rigid" : "ref", actual.size()}}, actual.size());	^e2e_typed_laws$
typed-law-witness-domain	compiler/artifact/src/evidence_quantifiers.cpp	context[i] == n.parts[0]	!context[i].tag.empty()	^unit_evidence_test$
typed-law-witness-fresh	compiler/artifact/src/evidence_quantifiers.cpp	scopes[i] = context.size();	scopes[i] = context.size() - 1;	^e2e_typed_laws$
typed-law-quantifier-side	compiler/artifact/src/evidence_quantifiers.cpp	n.tag != (positive ? "some" : "all")	n.tag != (positive ? "all" : "some")	^e2e_typed_laws$
typed-law-intro-kind	compiler/artifact/src/evidence_quantifiers.cpp	goal.tag == "all" || goal.tag == "imp"	goal.tag == "some" || goal.tag == "imp"	^e2e_typed_laws$
typed-law-quantifier-or	compiler/artifact/src/evidence_quantifiers.cpp	N pair{positive ? "or" : "and"};	N pair{positive ? "and" : "or"};	^unit_evidence_test$
typed-law-helper-arm	compiler/artifact/src/evidence_definitions.cpp	result != infer_type(parts[2], context)	result.tag.empty()	^unit_evidence_test$
typed-law-helper-result	compiler/artifact/src/evidence_definitions.cpp	infer_type(d.parts[3], context) != d.parts[2]	infer_type(d.parts[3], context).tag.empty()	^unit_evidence_test$
typed-law-helper-guard	compiler/artifact/src/evidence_definitions.cpp	!decidable(parts[0], context, true)	(false && !decidable(parts[0], context, true))	^e2e_typed_laws$
typed-law-helper-order	compiler/artifact/src/evidence_definitions.cpp	n.slot >= checked_.size()	n.slot >= checked_.size() || n.slot != 0	^e2e_typed_laws$
typed-law-helper-closure	compiler/artifact/src/evidence_definitions.cpp	checked_.size() != used_.size()	checked_.size() < used_.size()	^unit_evidence_test$
typed-law-helper-branch	compiler/artifact/src/evidence_definitions.cpp	n.parts[0].tag == "top" ? 1 : 2	n.parts[0].tag == "top" ? 2 : 1	^e2e_typed_laws$
typed-law-nominal	compiler/artifact/src/evidence_inductive.cpp	*it->second != n	it->second == nullptr	^unit_evidence_test$
typed-law-ctor-name	compiler/artifact/src/evidence_inductive.cpp	!reserved.insert(n.parts[i].parts.front().tag).second	reserved.contains("")	^unit_evidence_test$
typed-law-chain-arity	compiler/artifact/src/evidence_inductive.cpp	v.slot == 1 && i == 2	v.slot > 0 && i == 2	^unit_evidence_test$
typed-law-ctor-arity	compiler/artifact/src/evidence_inductive.cpp	n.parts.size() != t.parts[n.slot + 1].slot + 1	n.parts.size() > 2	^unit_evidence_test$
typed-law-ctor-field	compiler/artifact/src/evidence_inductive.cpp	infer_type(n.parts.back(), context) != t	infer_type(n.parts.back(), context).tag.empty()	^unit_evidence_test$
typed-law-step	compiler/artifact/src/evidence_inductive.cpp	arm.tag != (variant.slot ? "step" : "arm")	arm.tag.empty()	^unit_evidence_test$
typed-law-arm	compiler/artifact/src/evidence_inductive.cpp	variant.parts.front() != arm.parts.front()	variant.parts.front().tag.empty()	^unit_evidence_test$
typed-law-arm-unique	compiler/artifact/src/evidence_inductive.cpp	!seen.insert(arm.slot).second	seen.insert(arm.slot).first == seen.end()	^unit_evidence_test$
typed-law-arm-all	compiler/artifact/src/evidence_inductive.cpp	type.parts.size() != n.parts.size()	type.parts.size() < n.parts.size()	^unit_evidence_test$
typed-law-arm-type	compiler/artifact/src/evidence_inductive.cpp	i > 1 && result != branch	i > 1 && branch.tag.empty()	^unit_evidence_test$
typed-law-arm-id	compiler/artifact/src/evidence_inductive.cpp	identity &= body == rebuilt;	identity |= body == rebuilt;	^e2e_typed_laws$
typed-law-arm-position	compiler/artifact/src/evidence_inductive.cpp	if (arm.slot == subject.slot)	if (i == subject.slot + 1)	^e2e_typed_laws$
typed-law-quotient-order	compiler/artifact/src/evidence_scalar.cpp	!r || (r->tag != "symmetric" && r->tag != "transitive")	!r || r->tag != "transitive"	^unit_evidence_test$
typed-law-quotient-group	compiler/artifact/src/evidence_scalar.cpp	before->parts == r->parts	before->parts.size() == r->parts.size()	^unit_evidence_test$
typed-law-quotient-role	compiler/artifact/src/evidence_scalar.cpp	law.parts.front().tag == d[0].tag + std::string(suffix)	!suffix.empty()	^unit_evidence_test$
typed-law-quotient-id	compiler/artifact/src/evidence_scalar.cpp	shape(digest, "d" + claim.identity)	digest.tag.starts_with("d")	^unit_evidence_test$
typed-law-quotient-slot	compiler/artifact/src/evidence_scalar.cpp	n.slot < scope.size()	n.slot == 0 && n.slot < scope.size()	^unit_evidence_test$
typed-law-quotient-arity	compiler/artifact/src/evidence_scalar.cpp	q.parts.size() == 3	q.parts.size() >= 3	^unit_evidence_test$
typed-law-quotient-lift	compiler/artifact/src/evidence_scalar.cpp	out.type == decl.parts[2]	scalar(out.type)	^unit_evidence_test$
typed-law-quotient-instance	compiler/artifact/src/evidence_scalar.cpp	decl.parts[1] == arg.type	arg.type.tag == "quot"	^e2e_typed_laws$
typed-law-quotient-goal	compiler/artifact/src/evidence_scalar.cpp	substitute(prior[2], edge) == d[2]	substitute(prior[2], edge).tag == d[2].tag	^e2e_typed_laws$
typed-law-quotient-premise	compiler/artifact/src/evidence_scalar.cpp	goal = P::conjunction(std::move(goal), formula(substitute(premise, edge), scope));	(void)formula(substitute(premise, edge), scope);	^e2e_typed_laws$
typed-law-quotient-independence	compiler/artifact/src/evidence_scalar.cpp	replay.equal(left, right)	replay.equal(left, left)	^e2e_typed_laws$
typed-law-quotient-export	compiler/obligations/src/law_exchange.cpp	? artifact::scalar_theorem(law.schema)	? true	^e2e_typed_laws$
typed-law-model-kind	compiler/artifact/src/evidence_scalar.cpp	a.type.tag == domain	scalar(a.type)	^unit_evidence_test$
typed-law-model-coercion	compiler/artifact/src/evidence_scalar.cpp	input.type.tag == "natural"	scalar(input.type)	^unit_evidence_test$
typed-law-model-choice	compiler/artifact/src/evidence_scalar.cpp	yes.type == no.type && scalar(yes.type)	scalar(no.type) && scalar(yes.type)	^unit_evidence_test$
typed-law-model-decision	compiler/artifact/src/evidence_scalar.cpp	scalar(x.type) && x.type == y.type	scalar(x.type) && scalar(y.type)	^unit_evidence_test$
typed-law-model-zero	compiler/artifact/src/evidence_scalar.cpp	div ? z : x	div ? x : z	^e2e_typed_laws$
typed-law-model-sign	compiler/artifact/src/evidence_scalar.cpp	select(numeric(Op::Less, z, y), amount	select(numeric(Op::Less, y, z), amount	^e2e_typed_laws$
typed-law-model-exact	compiler/artifact/src/evidence_scalar.cpp	numeric(Op::Less, numeric(Op::Remainder, x, y), z)	numeric(Op::LessEqual, numeric(Op::Remainder, x, y), z)	^e2e_typed_laws$
typed-law-model-adjustment	compiler/artifact/src/evidence_scalar.cpp	div ? Op::SubWrap : Op::AddWrap	div ? Op::AddWrap : Op::SubWrap	^e2e_typed_laws$
typed-law-branch-direction	compiler/artifact/src/evidence_definitions.cpp	path.back() = N{"imp", 0, {n.parts[0], N{"bottom"}}};	path.back() = n.parts[0];	^unit_evidence_test$
typed-law-branch-pop	compiler/artifact/src/evidence_definitions.cpp	path.pop_back();	(void)path.back();	^unit_evidence_test$
typed-law-branch-scope	compiler/artifact/src/evidence_definitions.cpp	witness.tag == "case_witness" && index < path.size()	index < path.size()	^unit_evidence_test$
typed-law-branch-shape	compiler/artifact/src/evidence_definitions.cpp	n.slot || n.parts.size() != 3 || path.size() >= kDepth	n.parts.size() != 3 || path.size() >= kDepth	^unit_evidence_test$
typed-law-branch-decision	compiler/artifact/src/evidence_definitions.cpp	!decidable(condition, context, false)	!decidable(condition, context, true)	^e2e_typed_laws$
typed-law-branch-holds	compiler/artifact/src/evidence_schema_types.cpp	infer(p.parts[0], context).tag == "boolean"	!infer(p.parts[0], context).tag.empty()	^e2e_typed_laws$
typed-law-observe-head	compiler/artifact/src/evidence_scalar.cpp	prior.function != point.function	prior.function > point.function	^e2e_typed_laws$
typed-law-observe-coordinate	compiler/artifact/src/evidence_scalar.cpp	j < point.arguments.size()	j + 1 < point.arguments.size()	^unit_evidence_test$
typed-law-observe-guard	compiler/artifact/src/evidence_scalar.cpp	{prior.result, point.result}	{prior.result, prior.result}	^unit_evidence_test$
typed-law-observe-key	compiler/artifact/src/evidence_scalar.cpp	const auto key = encode_schema(n);	const auto key = n.tag;	^unit_evidence_test$
typed-law-observe-limit	compiler/artifact/src/evidence_scalar.cpp	given.parts.size() < kSlots, "observation pair limit"	given.parts.size() < kNodes, "observation pair limit"	^unit_evidence_test$
typed-law-observe-args	compiler/artifact/src/evidence_scalar.cpp	if (scalar(signature.at(j)))	if (!signature.at(j).tag.empty())	^e2e_typed_laws$
typed-law-observe-premise	compiler/artifact/src/evidence_scalar.cpp	for (const auto& guard : guards)	for (const auto& guard : (guards.empty() ? guards : hypotheses))	^e2e_typed_laws$
typed-law-observe-domain	compiler/artifact/src/evidence_schema_types.cpp	operand.tag == "natural" && term.tag != "sub"	operand.tag == "natural" && !term.tag.empty()	^e2e_typed_laws$
typed-law-observe-export	compiler/obligations/src/law_exchange.cpp	law.schema.empty() && result.strategy	!law.local_schema && result.strategy	^e2e_typed_laws$
typed-law-relation-chain	compiler/artifact/src/evidence_relations.cpp	result = both(*queue[j].premise, std::move(result));	result = both(N{"top"}, std::move(result));	^unit_evidence_test$
typed-law-relation-direction	compiler/artifact/src/evidence_relations.cpp	edges_[b].push_back({a, &premise});	edges_[b].push_back({b, &premise});	^unit_evidence_test$
typed-law-relation-limit	compiler/artifact/src/evidence_relations.cpp	++depth > kDepth	++depth > kDepth + 1	^unit_evidence_test$
typed-law-relation-end	compiler/artifact/src/evidence_relations.cpp	step.to == end	step.to != end	^unit_evidence_test$
typed-law-relation-key	compiler/artifact/src/evidence_relations.cpp	path(fact->parts[1], target.parts[1])	path(fact->parts[1], fact->parts[1])	^e2e_typed_laws$
typed-law-relation-collection	compiler/artifact/src/evidence_relations.cpp	path(fact->parts[0], target.parts[0])	path(fact->parts[0], fact->parts[0])	^e2e_typed_laws$
typed-law-relation-lookup	compiler/artifact/src/evidence_schema.cpp	equality(a.parts[1], b.parts[1], true));	equality(a.parts[1], a.parts[1], true));	^e2e_typed_laws$
typed-law-relation-size	compiler/artifact/src/evidence_schema.cpp	positive && (a.tag == "size" || a.tag == "at")	(a.tag == "size" || (positive && a.tag == "at"))	^e2e_typed_laws$
typed-law-predicate-slot	compiler/artifact/src/evidence_relations.cpp	fact->slot != target.slot ||	fact->tag.empty() ||	^e2e_typed_laws$
typed-law-predicate-field	compiler/artifact/src/evidence_relations.cpp	projection && fact->parts.front() != target.parts.front()	projection && fact->parts.front() == target.parts.front()	^e2e_typed_laws$
typed-law-predicate-argument	compiler/artifact/src/evidence_relations.cpp	matches = false;	matches = true;	^e2e_typed_laws$
typed-law-predicate-bind	compiler/artifact/src/evidence_quantifiers.cpp	return n.slot < context.size();	return n.slot <= context.size();	^unit_evidence_test$
typed-law-predicate-type	compiler/artifact/src/evidence_quantifiers.cpp	if (type == n.parts[0])	if (type.tag == n.parts[0].tag)	^unit_evidence_test$
typed-law-predicate-nested	compiler/artifact/src/evidence_quantifiers.cpp	closed = false;	closed = true;	^unit_evidence_test$
typed-law-predicate-actual	compiler/artifact/src/evidence_quantifiers.cpp	add(term);	add(N{term.tag,term.slot});	^unit_evidence_test$
typed-law-cases-evidence	compiler/artifact/src/evidence_schema_io.cpp	structural(*cases->evidence, depth + 1)	true	^unit_evidence_test$
typed-law-cases-left-case	compiler/artifact/src/evidence_schema_io.cpp	structural(*cases->left_case, depth + 1)	true	^unit_evidence_test$
typed-law-cases-right-case	compiler/artifact/src/evidence_schema_io.cpp	structural(*cases->right_case, depth + 1)	true	^unit_evidence_test$
typed-law-cases-split	compiler/driver/src/math_typed.cpp	introduce(*disjunction->right, goal, depth + 1)	introduce(*disjunction->left, goal, depth + 1)	^e2e_typed_laws$
typed-law-cases-premise	compiler/driver/src/math_typed.cpp	std::move(*premise)	E::hypothesis({0})	^e2e_typed_laws$
typed-law-split-no-subject	compiler/artifact/src/evidence_inductive.cpp	if (!cases.split)	if (!cases.split && cases.remaining == 0)	^unit_evidence_test$
typed-law-split-base	compiler/artifact/src/evidence_inductive.cpp	branches(sequent, slot, first, middle)	branches(sequent, slot, middle, end)	^unit_evidence_test$
typed-law-split-step	compiler/artifact/src/evidence_inductive.cpp	branches(sequent, slot, middle, end)	branches(sequent, slot, first, middle)	^unit_evidence_test$
typed-law-split-bound	compiler/artifact/src/evidence_inductive.cpp	std::size_t remaining{kNodes * 4};	std::size_t remaining{kNodes * 128};	^unit_evidence_test$
typed-law-split-premises	compiler/artifact/src/evidence_inductive.cpp	hypotheses.clear();	(void)hypotheses;	^unit_evidence_test$
typed-law-split-slot	compiler/artifact/src/evidence_inductive.cpp	n.tag == "ref" && n.slot == slot) {	n.tag == "ref" && n.slot != slot) {	^unit_evidence_test$
typed-law-split-free	compiler/artifact/src/evidence_inductive.cpp	!numeric && edge.slot == 0	(static_cast<void>(numeric), edge.slot == 0)	^unit_evidence_test$
typed-law-split-arity	compiler/artifact/src/evidence_inductive.cpp	edge.slot == 0 && edge.parts.empty()	edge.slot == 0	^unit_evidence_test$
typed-law-split-field	compiler/artifact/src/evidence_inductive.cpp	if (type.parts[first + 1].slot == 1)	if (type.parts[first + 1].slot == 0)	^unit_evidence_test$
typed-law-split-outer	compiler/artifact/src/evidence_inductive.cpp	constructor.parts.push_back({"ref", slot});	constructor.parts.push_back({"ref", 0});	^unit_evidence_test$
typed-law-component-scope	compiler/artifact/src/evidence_schema.cpp	bind_sort(from.slot, open_domain(to, {}, actual.size()));	bind_sort(from.slot, to);	^unit_evidence_test$
typed-law-component-arity	compiler/artifact/src/evidence_schema.cpp	signature.parts.size() == from.parts.size()	signature.parts.size() >= from.parts.size()	^unit_evidence_test$
typed-law-component-kind	compiler/artifact/src/evidence_schema.cpp	actual[arg.slot].tag == "pi"	actual[arg.slot].tag != "integer"	^unit_evidence_test$
typed-law-component-pair	compiler/artifact/src/evidence_schema.cpp	from.tag == "sigma" && to.tag == "sigma"	from.tag == "sigma" && to.tag == "pi"	^unit_evidence_test$
typed-law-component-result	compiler/artifact/src/evidence_schema.cpp	infer_component(from.parts[i], signature.parts[i]);	if (i + 1 < from.parts.size()) infer_component(from.parts[i], signature.parts[i]);	^unit_evidence_test$
typed-law-component-pi	compiler/artifact/src/evidence_schema.cpp	infer_components(from, actual[arg.slot]);	if (from.parts.empty()) infer_components(from, actual[arg.slot]);	^unit_evidence_test$
typed-law-component-lambda	compiler/artifact/src/evidence_schema.cpp	infer_components(from, signature);	if (signature.parts.empty()) infer_components(from, signature);	^e2e_typed_laws$
typed-law-component-fiber	compiler/artifact/src/evidence_schema.cpp	infer_component(from.parts[i], to.parts[i]);	infer_component(from.parts[i], to);	^e2e_typed_laws$
typed-law-infer-family	compiler/artifact/src/evidence_schema.cpp	infer_component(from.parts[i], to.parts[i]);	if (from.parts[i].tag == "rigid") infer_component(from.parts[i], to.parts[i]);	^unit_evidence_test$
typed-law-mixed-variant	compiler/artifact/src/evidence_schema.cpp	numeric && law.slot == 1	numeric && law.slot >= 1	^unit_evidence_test$
typed-law-mixed-model-tag	compiler/artifact/src/evidence_schema_types.cpp	!term.slot && term.parts.size() == 2, "model operation	term.parts.size() == 2, "model operation	^unit_evidence_test$
typed-law-mixed-model-arity	compiler/artifact/src/evidence_schema_types.cpp	term.parts.size() == 2, "model operation	term.parts.size() >= 2, "model operation	^unit_evidence_test$
typed-law-mixed-model-domain	compiler/artifact/src/evidence_schema_types.cpp	operand.tag == domain && operand == infer	!operand.tag.empty() && operand == infer	^unit_evidence_test$
typed-law-mixed-model-rhs	compiler/artifact/src/evidence_schema_types.cpp	operand.tag == domain && operand == infer(term.parts[1], context)	operand.tag == domain && operand == infer(term.parts[0], context)	^unit_evidence_test$
typed-law-mixed-path	compiler/artifact/src/evidence_scalar.cpp	if (!facts.path(left, right))	if (left.tag.empty() && !facts.path(left, right))	^unit_evidence_test$
typed-law-mixed-proof	compiler/artifact/src/evidence_scalar.cpp	facts.path(n.parts[0], n.parts[1]).has_value()	facts.path(n.parts[0], n.parts[0]).has_value()	^unit_evidence_test$
typed-law-mixed-condition	compiler/artifact/src/evidence_scalar.cpp	replay.facts.collect(premise);	if (premise.tag.empty()) replay.facts.collect(premise);	^unit_evidence_test$
typed-law-mixed-old	compiler/artifact/src/evidence_scalar.cpp	if (mixed)	if (mixed || !context.empty())	^unit_evidence_test$
typed-law-mixed-predicate	compiler/artifact/src/evidence_scalar.cpp	n.tag == "invoke") && facts.predicate(n)	n.tag == "invoke") && !n.tag.empty()	^e2e_typed_laws$
typed-law-mixed-model-value	compiler/artifact/src/evidence_scalar.cpp	n.tag == "mul" || !model_domain(n.tag).empty())	n.tag == "mul" || model_domain(n.tag) == "unknown")	^e2e_typed_laws$
typed-law-bool-scope	compiler/driver/src/math_mode.cpp	if (!calls.available(stream, syntax, decl.range.span.offset, it->text))	if (it->text.empty() && !calls.available(stream, syntax, decl.range.span.offset, it->text))	^e2e_typed_laws$
typed-law-bool-exact	compiler/driver/src/math_mode.cpp	if (application)	if (application && !booleans)	^e2e_typed_laws$
typed-law-bool-binder	compiler/driver/src/math_scalar.cpp	!names.contains(n.text), n, "ambiguous intrinsic"	true, n, "ambiguous intrinsic"	^e2e_typed_laws$
typed-law-bool-truth	compiler/driver/src/math_scalar.cpp	proposition && (tag == "ref" ||	proposition && (tag == "rigid" ||	^e2e_typed_laws$
typed-law-bool-value	compiler/driver/src/math_scalar.cpp	!proposition && (tag == "top" ||	!proposition && (tag == "prop" ||	^e2e_typed_laws$
typed-law-local-premise	compiler/driver/src/math_typed.cpp	local ? lookup(*arrow->premise, depth + 1, false) : prove(	local ? std::optional<E>{} : prove(	^e2e_typed_laws$
typed-law-finite-zero	compiler/artifact/src/evidence_quantifiers.cpp	domain.parts.front() == N{"nat_lit"}	domain.parts.front().tag == "nat_lit"	^unit_evidence_test$
typed-law-finite-kind	compiler/artifact/src/evidence_schema_types.cpp	if (shape(t, "fin", 1))	if (t.tag == "fin" && t.parts.size() == 1)	^unit_evidence_test$
typed-law-finite-input	compiler/artifact/src/evidence_quantifiers.cpp	formula.tag == "all" ? "top" : "bottom"	formula.tag == "all" ? "bottom" : "top"	^unit_evidence_test$
typed-law-finite-type	compiler/artifact/src/evidence_schema_types.cpp	infer(t.parts.front(), context).tag == "natural", "expected natural finite bound"	true, "expected natural finite bound"	^unit_evidence_test$
typed-law-finite-quantified	compiler/artifact/src/evidence_schema_types.cpp	require(ordinary(t), "a quantifier binds	require(ordinary(t) && t.tag != "fin", "a quantifier binds	^unit_evidence_test$
typed-law-finite-pair	compiler/artifact/src/evidence_schema_types.cpp	ordinary(t.parts.front()) && ordinary(body)	ordinary(t.parts.front()) && ordinary(body) && body.tag != "fin"	^unit_evidence_test$
typed-law-finite-pi	compiler/artifact/src/evidence_schema_types.cpp	ordinary(opened) ||	(ordinary(opened) && opened.tag != "fin") ||	^unit_evidence_test$
typed-law-index-lower	compiler/artifact/src/evidence_scalar.cpp	const auto low = Concrete::numeric(Op::LessEqual,	const auto low = Concrete::numeric(Op::Less,	^unit_evidence_test$
typed-law-index-upper	compiler/artifact/src/evidence_scalar.cpp	N out{n.tag == "heq" ? "eq" : n.tag};	N out{n.tag == "lt" ? "le" : n.tag};	^unit_evidence_test$
typed-law-index-shift	compiler/artifact/src/evidence_scalar.cpp	n.tag == "ref" && n.slot == context.size()	n.tag == "ref" && n.slot <= context.size()	^unit_evidence_test$
typed-law-index-outer	compiler/artifact/src/evidence_scalar.cpp	k::shift(entry.term, 1)	entry.term	^unit_evidence_test$
typed-law-index-local	compiler/artifact/src/evidence_scalar.cpp	return {"ref", outer.slot + 1};	return {"ref", outer.slot};	^unit_evidence_test$
typed-law-index-property	compiler/artifact/src/evidence_scalar.cpp	scalar_goal.formula(property, inner)	scalar_goal.formula(property, outer)	^unit_evidence_test$
typed-law-index-existential	compiler/artifact/src/evidence_scalar.cpp	P::exists(k::Type{k::kMathInteger}	P::for_all(k::Type{k::kMathInteger}	^unit_evidence_test$
typed-law-index-quantify	compiler/artifact/src/evidence_quantifiers.cpp	if (!(numeric && goal.tag == "some"))	if (!numeric || goal.tag == "some")	^unit_evidence_test$
typed-law-index-candidate	compiler/automation/src/witnesses.cpp	if (auto candidate = avoiding_witness(*goal.body))	if (auto candidate = avoiding_witness(*goal.body); candidate && stated.empty())	^e2e_typed_laws$
typed-law-index-select	compiler/automation/src/witnesses.cpp	Op::Select, k::kMathInteger, {taken, result, choice}	Op::Select, k::kMathInteger, {taken, choice, result}	^e2e_typed_laws$
typed-law-index-source	compiler/driver/src/math_mode.cpp	&& next.is_identifier("Fin"))	&& next.is_identifier("Other"))	^e2e_typed_laws$
typed-law-whole-universal	compiler/artifact/src/evidence_relations.cpp	premise.tag == "all"	premise.tag == "some"	^unit_evidence_test$
typed-law-whole-index	compiler/artifact/src/evidence_relations.cpp	index{"ref", context.size()}	index{"ref", context.size() - 1}	^unit_evidence_test$
typed-law-whole-domain	compiler/artifact/src/evidence_relations.cpp	fact->parts[0] != domain	fact->parts[0] == domain	^unit_evidence_test$
typed-law-whole-premise	compiler/artifact/src/evidence_relations.cpp	point.tag == "and"	point.tag == "or"	^unit_evidence_test$
typed-law-whole-forward	compiler/artifact/src/evidence_relations.cpp	ba && point.tag == "iff"	ba && point.tag == "imp"	^unit_evidence_test$
typed-law-whole-reverse	compiler/artifact/src/evidence_relations.cpp	ab && point.tag == "iff"	ab && point.tag == "imp"	^unit_evidence_test$
typed-law-whole-key	compiler/artifact/src/evidence_relations.cpp	point.parts[1] == right	point.parts[1] == left	^unit_evidence_test$
typed-law-whole-read	compiler/artifact/src/evidence_relations.cpp	term.parts[0] == condition	term.parts[0] != condition	^unit_evidence_test$
typed-law-whole-arm	compiler/artifact/src/evidence_relations.cpp	term.parts[1] == N{"at", 0, {collection, index, condition}}	collection.parts.empty()	^unit_evidence_test$
typed-law-whole-second	compiler/artifact/src/evidence_relations.cpp	read(y, b, right)	read(y, a, left)	^unit_evidence_test$
typed-law-whole-map	compiler/artifact/src/evidence_relations.cpp	type.tag == "map" && !values	type.tag == "set" && !values	^unit_evidence_test$
typed-law-whole-common-keys	compiler/artifact/src/evidence_relations.cpp	(sequence || type.tag == "map") && point.tag == "imp"	sequence && point.tag == "imp"	^e2e_math_map_algebra$
typed-law-whole-key-subset	compiler/artifact/src/evidence_relations.cpp	if (!below(point.parts[0]) ||	if ((sequence && !below(point.parts[0])) ||	^e2e_math_map_algebra$
typed-law-branch-project-right	compiler/driver/src/math_typed.cpp	if (auto right = lookup(*either->right, depth + 1, false))	if (auto right = lookup(*either->left, depth + 1, false))	^e2e_math_map_algebra$
typed-law-decision-guarded-conclusion	compiler/artifact/src/evidence_relations.cpp	return both(*fact, N{"imp", 0, {opposite, arm.parts[1]}});	return *fact;	^e2e_math_map_algebra$
typed-law-decision-local-negation	compiler/driver/src/math_typed.cpp	.local_negations = true	.local_negations = false	^e2e_math_map_algebra$
typed-law-focus-goal-binder	compiler/driver/src/math_instances.cpp	base + instance.parts.size()	base + instance.parts.size() + 1	^e2e_math_map_algebra$
typed-law-whole-proof	compiler/artifact/src/evidence_relations.cpp	result = both(std::move(result), *values)	result = *values	^unit_evidence_test$
typed-law-whole-length	compiler/artifact/src/evidence_relations.cpp	if (type.tag == "sized")	if (type.tag == "sized" || type.tag == "seq")	^e2e_typed_laws$
typed-law-whole-bounds	compiler/artifact/src/evidence_relations.cpp	auto length = path(N{"size", 0, {a}}, N{"size", 0, {b}})	auto length = path(N{"size", 0, {a}}, N{"size", 0, {a}})	^e2e_typed_laws$
typed-law-empty-first	compiler/artifact/src/evidence_relations.cpp	auto first = path(N{"size", 0, {a}}, zero);	auto first = path(N{"size", 0, {b}}, zero);	^e2e_math_sequence_equality$
typed-law-empty-second	compiler/artifact/src/evidence_relations.cpp	auto second = path(N{"size", 0, {b}}, zero);	auto second = path(N{"size", 0, {a}}, zero);	^e2e_math_sequence_equality$
typed-law-empty-literal	compiler/artifact/src/evidence_relations.cpp	const N zero{"nat_lit"};	const N zero{"nat_lit", 1};	^e2e_math_sequence_equality$
typed-law-whole-guard	compiler/artifact/src/evidence_relations.cpp	return {"lt", 0, {index, N{"size", 0, {collection}}}}	return {"le", 0, {index, N{"size", 0, {collection}}}}	^e2e_typed_laws$
typed-law-whole-below-condition	compiler/artifact/src/evidence_relations.cpp	if (!below(point.parts[0]) ||	if ((!below(point.parts[0]) && false) ||	^unit_evidence_test$
typed-law-whole-below-order	compiler/artifact/src/evidence_relations.cpp	condition == N{"and", 0, {right, left}}	condition == N{"or", 0, {right, left}}	^unit_evidence_test$
typed-law-whole-below-relation	compiler/artifact/src/evidence_relations.cpp	(same.tag != "eq" && same.tag != "heq")	(same.tag != "eq" && same.tag != "heq" && same.tag != "le")	^unit_evidence_test$
typed-law-whole-below-read	compiler/artifact/src/evidence_relations.cpp	return term == N{"at", 0, {collection, index, condition}};	return term.tag == "at" && term.parts[0] != N{"at", 0, {collection, condition}};	^unit_evidence_test$
typed-law-whole-below-first	compiler/artifact/src/evidence_relations.cpp	if ((inside(x, a, left) && inside(y, b, right))	if ((inside(y, b, right))	^unit_evidence_test$
typed-law-whole-below-second	compiler/artifact/src/evidence_relations.cpp	if ((inside(x, a, left) && inside(y, b, right))	if ((inside(x, a, left))	^unit_evidence_test$
typed-law-whole-below-turned	compiler/artifact/src/evidence_relations.cpp	(inside(y, a, left) && inside(x, b, right))	(inside(y, a, left) && inside(y, b, right))	^unit_evidence_test$
typed-law-fiber-strict	compiler/artifact/src/evidence_scalar.cpp	const auto high = Concrete::numeric(Op::Less,	const auto high = Concrete::numeric(Op::LessEqual,	^unit_evidence_test$
typed-law-fiber-binder	compiler/artifact/src/evidence_scalar.cpp	k::shift(upper.term, 1)	upper.term	^unit_evidence_test$
typed-law-fiber-conjunction	compiler/artifact/src/evidence_scalar.cpp	range = P::conjunction(std::move(range),	range = P::disjunction(std::move(range),	^unit_evidence_test$
typed-law-fiber-fresh	compiler/artifact/src/evidence_scalar.cpp	finite && n.tag == "value" && n.parts.front().slot == context.size()	finite && n.tag == "value" && n.parts.front().slot != context.size()	^unit_evidence_test$
typed-law-fiber-observation	compiler/artifact/src/evidence_scalar.cpp	if (domain.tag == "fin")	if (domain.tag == "sized")	^e2e_typed_laws$
typed-law-fiber-empty-body	compiler/artifact/src/evidence_schema_types.cpp	proposition(p.parts[1], context);	if (p.parts[0].tag != "fin") proposition(p.parts[1], context);	^unit_evidence_test$
typed-law-fiber-equality	compiler/artifact/src/evidence_schema_types.cpp	ordinary(left) && left.tag != "fin"	ordinary(left)	^e2e_typed_laws$
typed-law-fiber-result	compiler/artifact/src/evidence_definitions.cpp	type.parts.front() == condition.parts[1]	condition.parts.size() == 2	^e2e_typed_laws$
typed-law-fiber-parameter	compiler/artifact/src/evidence_definitions.cpp	t.tag == "data" || t.tag == "fin"	t.tag == "data"	^unit_evidence_test$
typed-law-fiber-dictionary	compiler/artifact/src/evidence_telescopes.cpp	carrier.tag == "boolean" || carrier.tag == "fin"	carrier.tag == "boolean"	^e2e_typed_laws$
typed-law-fiber-compound	compiler/driver/src/math_typed.cpp	if (arithmetic && calculated(statement) && !finite && !conditional(statement))	if (arithmetic && calculated(statement) && !conditional(statement))	^e2e_typed_laws$
typed-law-fiber-telescope	compiler/driver/src/math_typed.cpp	goal.tag == "all" || goal.tag == "imp"	goal.tag == "imp"	^e2e_typed_laws$
typed-law-selector-kind	compiler/artifact/src/evidence_quantifiers.cpp	premise.tag == "all" && premise.parts[0] == goal.parts[0]	premise.tag == "all"	^unit_evidence_test$
typed-law-selector-fact	compiler/artifact/src/evidence_quantifiers.cpp	if (property == fact) {	if (property.tag == fact.tag) {	^unit_evidence_test$
typed-law-selector-scope	compiler/artifact/src/evidence_quantifiers.cpp	if (premise.tag == "and") {	if (premise.tag == "and" || premise.tag == "or") {	^unit_evidence_test$
typed-law-selector-replay	compiler/artifact/src/evidence_quantifiers.cpp	discharge_conjunct(goal.parts[1], premise.parts[1])	discharge_conjunct(goal.parts[1], premise.parts[0])	^unit_evidence_test$
typed-law-selector-values	compiler/automation/src/witnesses.cpp	if (!std::ranges::contains(excluded, value))	if (excluded.size() < 3 && !std::ranges::contains(excluded, value))	^unit_arithmetic_test$
typed-law-selector-shift	compiler/automation/src/witnesses.cpp	auto value = k::instantiate(other, index);	auto value = other;	^unit_arithmetic_test$
typed-law-selector-side	compiler/automation/src/arithmetic_premises.cpp	return self(self, full ? middle : start, keep);	return self(self, full ? start : middle, keep);	^unit_arithmetic_test$
typed-law-selector-leaf	compiler/automation/src/arithmetic_premises.cpp	auto witness = k::Term::literal(z, start);	auto witness = k::Term::literal(z, start+1);	^unit_arithmetic_test$
typed-law-selector-branch	compiler/automation/src/arithmetic_premises.cpp	return branches(goal, test, [&] { return follow(low); }, [&] { return follow(high); });	return branches(goal, test, [&] { return follow(high); }, [&] { return follow(low); });	^unit_arithmetic_test$
typed-law-count-decision	compiler/artifact/src/evidence_collections.cpp	!form(inner.parts[1], "iff", 2)	!form(inner.parts[1], "imp", 2)	^unit_evidence_test$
typed-law-count-pair	compiler/artifact/src/evidence_collections.cpp	d.parts == args && sides[1] == N{"eq", 0, args}	d.parts.size() == args.size() && sides[1] == N{"eq", 0, args}	^unit_evidence_test$
typed-law-count-equality	compiler/artifact/src/evidence_collections.cpp	sides[1] == N{"eq", 0, args}	sides[1].tag == "eq"	^unit_evidence_test$
typed-law-count-key	compiler/artifact/src/evidence_collections.cpp	key.tag == "rigid" && !decisions_.contains(key.slot)	key.tag == "rigid" && decisions_.contains(key.slot)	^unit_evidence_test$
typed-law-count-base	compiler/artifact/src/evidence_collections.cpp	t.parts[2] != N{"nat_lit"}	t.parts[2].tag != "nat_lit"	^unit_evidence_test$
typed-law-count-type	compiler/artifact/src/evidence_collections.cpp	if (infer_type(c.amount, context).tag != "natural")	if (infer_type(c.amount, context).tag == "boolean")	^unit_evidence_test$
typed-law-count-positive	compiler/artifact/src/evidence_collections.cpp	return c.amount.slot ? c.condition : N{"bottom"};	return c.amount.slot ? N{"top"} : N{"bottom"};	^e2e_typed_laws$
typed-law-count-order	compiler/artifact/src/evidence_collections.cpp	N{"le", 0, {left.amount, right.amount}}	N{"le", 0, {right.amount, left.amount}}	^e2e_typed_laws$
typed-law-vector-domain	compiler/artifact/src/evidence_collections.cpp	return Image{seq, read, pick[1].slot};	return Image{seq, read, {}};	^e2e_typed_laws$
typed-law-vector-position	compiler/artifact/src/evidence_collections.cpp	const N index{"ref", outer + 1};	const N index{"ref", outer};	^e2e_typed_laws$
typed-law-vector-transport	compiler/artifact/src/evidence_collections.cpp	n = N{"eq", 0, {a, b}};	n = N{"eq", 0, {a, n.parts[1]}};	^e2e_typed_laws$
typed-law-vector-empty	compiler/artifact/src/evidence_collections.cpp	N{"eq", 0, {length, N{"nat_lit"}}}	N{"eq", 0, {length, N{"nat_lit",1}}}	^e2e_typed_laws$
typed-law-vector-level	compiler/artifact/src/evidence_telescopes.cpp	return value_level(t.parts.front(), context);	return {"sort"};	^e2e_typed_laws$
typed-law-vector-interleave	compiler/artifact/src/evidence_schema.cpp	!value || !fixed || binder.tag == "sort"	!value || !fixed	^e2e_typed_laws$
typed-law-count-branches	compiler/artifact/src/evidence_definitions.cpp	|| n.parts[1] == n.parts[2]) {	|| n.parts[1] != n.parts[2]) {	^e2e_typed_laws$
typed-law-ordered-kind	compiler/artifact/src/evidence_telescopes.cpp	if (!literal && !variable)	if (!literal && !variable && actual.tag.empty())	^unit_evidence_test$
typed-law-ordered-universe	compiler/artifact/src/evidence_telescopes.cpp	if (level != expected)	if (level.tag != expected.tag)	^unit_evidence_test$
typed-law-ordered-value	compiler/artifact/src/evidence_telescopes.cpp	infer_type(actual, context) != expected	infer_type(actual, context).tag != expected.tag	^unit_evidence_test$
typed-law-ordered-successor	compiler/artifact/src/evidence_telescopes.cpp	n.slot > 255 - actual.slot	n.slot > 255	^unit_evidence_test$
typed-law-ordered-arity	compiler/artifact/src/evidence_telescopes.cpp	if (signature.parts.size() != args.size())	if (signature.parts.size() < args.size())	^unit_evidence_test$
typed-law-ordered-full	compiler/artifact/src/evidence_telescopes.cpp	check_type(formal, prefix, true);	check_type(formal, signature.parts, true);	^unit_evidence_test$
typed-law-ordered-dict	compiler/artifact/src/evidence_telescopes.cpp	!named || context[actual.slot] != expected	!named || context[actual.slot].tag != expected.tag	^e2e_typed_laws$
typed-law-ordered-index	compiler/artifact/src/evidence_schema.cpp	substitution.apply(inputs) == outputs	substitution.apply(inputs).parts.size() == outputs.parts.size()	^e2e_typed_laws$
typed-law-ordered-result	compiler/artifact/src/evidence_schema.cpp	value_level(body, index.parts) == from.parts.back()	value_level(body, index.parts).tag == from.parts.back().tag	^e2e_typed_laws$
typed-law-product-premise	compiler/artifact/src/evidence_products.cpp	require(std::ranges::find(premises, fact) != premises.end());	require(!premises.empty());	^unit_evidence_test$
typed-law-product-base	compiler/artifact/src/evidence_products.cpp	auto base = required(all(type, equal(apply(N{"nat_lit"}, x), unit)));	auto base = all(type, equal(apply(N{"nat_lit"}, x), unit));	^unit_evidence_test$
typed-law-product-step	compiler/artifact/src/evidence_products.cpp	auto step = required(all(N{"natural"}, all(type, equal(apply(successor, y), op(apply(x, y), y)))));	auto step = all(N{"natural"}, all(type, equal(apply(successor, y), op(apply(x, y), y))));	^unit_evidence_test$
typed-law-product-count	compiler/artifact/src/evidence_products.cpp	require(a == b);	require(a.size() == b.size());	^unit_evidence_test$
typed-law-product-binder	compiler/artifact/src/evidence_products.cpp	term.parts[1] == N{"ref", n} && independent(term.parts[2], n)	!term.parts[1].tag.empty() && independent(term.parts[2], n)	^unit_evidence_test$
typed-law-product-operand	compiler/artifact/src/evidence_products.cpp	&& independent(term.parts[2], n)	&& !term.parts[2].tag.empty()	^unit_evidence_test$
typed-law-product-scope	compiler/artifact/src/evidence_products.cpp	require(independent(p, context.size() - 1));	require(!p.tag.empty());	^unit_evidence_test$
typed-law-product-move	compiler/artifact/src/evidence_products.cpp	auto first = insert(action.parts[0], a);	auto first = insert(action.parts[0], b);	^unit_evidence_test$
typed-law-product-shape	compiler/artifact/src/evidence_products.cpp	edge.parts.size() == 3	edge.parts.size() >= 3	^unit_evidence_test$
typed-law-product-iteration	compiler/artifact/src/evidence_products.cpp	const N field{"field_at", action.slot};	const N field{"field_at", 2};	^unit_evidence_test$
typed-law-residue-divisor	compiler/artifact/src/evidence_scalar.cpp	require(a.parts[1] == b.parts[1], "different divisors");	require(true, "different divisors");	^unit_evidence_test$
typed-law-residue-pair	compiler/artifact/src/evidence_scalar.cpp	!lhs || (*lhs == a && *rhs == b)	!lhs || *lhs == a	^unit_evidence_test$
typed-law-residue-context	compiler/artifact/src/evidence_scalar.cpp	a.tag == b.tag && a.slot == b.slot && a.parts.size() == b.parts.size()	a.slot == b.slot && a.parts.size() == b.parts.size()	^unit_evidence_test$
typed-law-residue-nested	compiler/artifact/src/evidence_scalar.cpp	shape(n, "euclidMod", 2) && n.parts[1] == d	shape(n, "euclidMod", 2)	^unit_evidence_test$
typed-law-residue-choice	compiler/artifact/src/evidence_scalar.cpp	if (yes == representative(n.parts[2], d))	if (true)	^unit_evidence_test$
typed-law-residue-mul	compiler/artifact/src/evidence_scalar.cpp	n.tag != "mul" && shape(y, "int_lit")	n.tag == "mul" || shape(y, "int_lit")	^unit_evidence_test$
typed-law-residue-operation	compiler/artifact/src/evidence_scalar.cpp	if (a.tag != b.tag || !ring_operation(a) || !ring_operation(b))	if (!ring_operation(a) || !ring_operation(b))	^unit_evidence_test$
typed-law-residue-premise	compiler/artifact/src/evidence_scalar.cpp	if ((a == x && b == y) || (a == y && b == x))	if (a == x || a == y)	^unit_evidence_test$
typed-law-residue-arity	compiler/artifact/src/evidence_scalar.cpp	if (shape(edge, "residue"))	if (edge.tag == "residue")	^unit_evidence_test$
typed-law-residue-factor	compiler/artifact/src/evidence_scalar.cpp	if (a.parts[i] == b.parts[i])	if (i == 0)	^unit_evidence_test$
typed-law-actual-selection	compiler/artifact/src/evidence_quantifiers.cpp	if (!dependent(p))	if (dependent(p))	^unit_evidence_test$
typed-law-actual-eq	compiler/artifact/src/evidence_quantifiers.cpp	if (p.tag != "eq")	if (p.tag != "heq")	^unit_evidence_test$
typed-law-actual-tuple	compiler/artifact/src/evidence_quantifiers.cpp	p.parts[i] == local && infer_type(actual, context) == domain	p.parts[i] != local && infer_type(actual, context) == domain	^unit_evidence_test$
typed-law-actual-body	compiler/artifact/src/evidence_quantifiers.cpp	auto body = rebase(p, context.size(), context.size(), actual);	auto body = N{"top"};	^unit_evidence_test$
typed-law-actual-guard	compiler/artifact/src/evidence_quantifiers.cpp	N guard{"eq", 0, {index, finite ? N{"value", 0, {*actual}} : *actual}};	N guard{"eq", 0, {index,index}};	^unit_evidence_test$
typed-law-actual-connect	compiler/artifact/src/evidence_quantifiers.cpp	p = N{"and", 0, {std::move(guard), std::move(body)}};	p = N{"or", 0, {std::move(guard), std::move(body)}};	^unit_evidence_test$
typed-law-actual-predicate	compiler/artifact/src/evidence_scalar.cpp	if (type.tag == "prop" && facts.predicate(n))	if (type.tag == "prop")	^unit_evidence_test$
typed-law-decision-iff	compiler/artifact/src/evidence_relations.cpp	premise.tag == "iff" && premise.parts[0].tag == "holds"	(premise.tag == "iff" || premise.tag == "imp") && premise.parts[0].tag == "holds"	^e2e_typed_laws$
typed-law-decision-negation	compiler/artifact/src/evidence_relations.cpp	opposite.parts[0] != p	opposite.parts[0].tag != p.tag	^e2e_typed_laws$
typed-law-decision-predicate	compiler/artifact/src/evidence_relations.cpp	if (fact->parts[1] == p)	if (fact->parts[1].tag == p.tag)	^e2e_typed_laws$
typed-law-decision-function	compiler/artifact/src/evidence_relations.cpp	if (fact->parts[0] == guard)	if (fact->parts[0].tag == guard.tag)	^e2e_typed_laws$
typed-law-decision-yes	compiler/artifact/src/evidence_schema.cpp	equality(a.parts[1], b, true)	equality(a.parts[2], b, true)	^e2e_typed_laws$
typed-law-decision-no	compiler/artifact/src/evidence_schema.cpp	equality(a.parts[2], b, true)	equality(a.parts[1], b, true)	^e2e_typed_laws$
typed-law-decision-guard	compiler/artifact/src/evidence_schema.cpp	P::implication(std::move(guard), P::falsity())	std::move(guard)	^e2e_typed_laws$
typed-law-decision-intro	compiler/driver/src/math_typed.cpp	Search{.introduce_first = true}.prove(result.goal)	Search{.introduce_first = false}.prove(result.goal)	^e2e_typed_laws$
typed-law-decision-holds	compiler/artifact/src/evidence_relations.cpp	premise.tag == "iff" && premise.parts[0].tag == "holds"	premise.tag == "iff"	^unit_evidence_test$
typed-law-decision-bottom	compiler/artifact/src/evidence_relations.cpp	 || opposite.parts[1].tag != "bottom"	 || opposite.parts[1].tag.empty()	^unit_evidence_test$
typed-law-decision-version	compiler/artifact/src/evidence_schema.cpp	law.tag == "law" && law.slot == 1	law.tag == "law" && law.slot >= 1	^unit_evidence_test$
typed-law-symbolic-ordinal	compiler/artifact/src/evidence_quantifiers.cpp	!structural || edge.slot || edge.parts.size() != 1	!structural || edge.parts.size() != 1	^unit_evidence_test$
typed-law-symbolic-shape	compiler/artifact/src/evidence_quantifiers.cpp	!structural || edge.slot || edge.parts.size() != 1	!structural || edge.slot || edge.parts.empty()	^unit_evidence_test$
typed-law-symbolic-mode	compiler/artifact/src/evidence_schema.cpp	!numeric && !decisions	!numeric	^unit_evidence_test$
typed-law-symbolic-nested	compiler/artifact/src/evidence_quantifiers.cpp	edge = take_edge();	if (edge.parts[0].tag == "finite") { auto inner = std::move(edge.parts[0]); return unwrap_projection(edge = std::move(inner), structural); } edge = take_edge();	^unit_evidence_test$
typed-law-keyword	compiler/driver/src/math_parser.cpp	if (keyword(at().text))	if (keyword(at().text) && !is("as"))	^unit_math_schema_test$
typed-law-ambiguous-observation	compiler/driver/src/math_expressions.cpp	check(!intrinsic_name(node.text), node, "ambiguous intrinsic");	check(node.text == "at" || !intrinsic_name(node.text), node, "ambiguous intrinsic");	^unit_math_schema_test$
typed-law-tuple-alternate	compiler/driver/src/math_witness.cpp	alternatives ? kProposals : 1	alternatives ? 1 : 1	^e2e_typed_laws$
typed-law-tuple-select	compiler/driver/src/math_witness.cpp	matches[ordinal % count]	matches[0]	^e2e_typed_laws$
typed-law-tuple-carry	compiler/driver/src/math_witness.cpp	ordinal /= count;	ordinal = 0;	^e2e_typed_laws$
typed-law-tuple-gap	compiler/driver/src/math_witness.cpp	progress |= before != next[i];	progress |= before > next[i];	^e2e_typed_laws$
typed-law-tuple-bound	compiler/driver/src/math_witness.cpp	constexpr std::size_t kProposals = 8;	constexpr std::size_t kProposals = 7;	^e2e_typed_laws$
typed-law-indexed-op-input	compiler/artifact/src/evidence_schema_types.cpp	ordinary(opened) || opened.tag == "fn"	ordinary(opened) || (opened.tag == "fn" && &part == &t.parts.back())	^unit_evidence_test$
typed-law-indexed-op-output	compiler/artifact/src/evidence_schema_types.cpp	ordinary(opened) || opened.tag == "fn"	ordinary(opened) || (opened.tag == "fn" && &part != &t.parts.back())	^unit_evidence_test$
typed-law-indexed-op-kind	compiler/artifact/src/evidence_schema_types.cpp	(&part == &t.parts.back() && opened.tag == "prop")	opened.tag == "prop"	^unit_evidence_test$
typed-law-infer-sequence	compiler/artifact/src/evidence_schema.cpp	shape(from, "seq", 1)	shape(from, "seq", 0)	^unit_evidence_test$
typed-law-infer-length	compiler/artifact/src/evidence_schema.cpp	shape(from, "sized", 2)	shape(from, "sized", 1)	^unit_evidence_test$
typed-law-infer-key	compiler/artifact/src/evidence_schema.cpp	shape(from, "map", 2)	shape(from, "map", 1)	^unit_evidence_test$
typed-law-indexed-op-infer	compiler/artifact/src/evidence_schema.cpp	from.tag == "fn" && to.tag == "fn"	from.tag == "fn" && to.tag == "pi"	^e2e_typed_laws$
typed-law-indexed-op-result	compiler/driver/src/math_witness.cpp	result->tag == "fn" && !result->parts.empty()	result->tag == "never" && !result->parts.empty()	^e2e_typed_laws$
typed-law-indexed-op-actual	compiler/driver/src/math_witness.cpp	from_input(fn->parts[i]);	from_input(fn->parts.back());	^e2e_typed_laws$
typed-law-reapply-arity	compiler/artifact/src/evidence_quantifiers.cpp	n.slot != n.parts.size() - 1	n.slot > n.parts.size() - 1	^unit_evidence_test$
typed-law-reapply-empty	compiler/artifact/src/evidence_quantifiers.cpp	n.parts.size() < 2 || n.slot != n.parts.size() - 1	n.parts.empty() || n.slot != n.parts.size() - 1	^unit_evidence_test$
typed-law-reapply-head	compiler/artifact/src/evidence_quantifiers.cpp	head == "call" || head == "invoke" || head == "reapply"	head == "ref" || head == "call" || head == "invoke" || head == "reapply"	^unit_evidence_test$
typed-law-reapply-input	compiler/artifact/src/evidence_quantifiers.cpp	std::ranges::all_of(n.parts.begin(), n.parts.end(), total_argument)	true	^unit_evidence_test$
typed-law-reapply-lower	compiler/artifact/src/evidence_quantifiers.cpp	n.tag = "result_call";	n.tag = "call";	^unit_evidence_test$
typed-law-reapply-nested	compiler/artifact/src/evidence_quantifiers.cpp	open_applications(child);	if (child.tag != "reapply") open_applications(child);	^e2e_typed_laws$
typed-law-reapply-return	compiler/driver/src/math_witness.cpp	result->term.slot = result->term.parts.size();	result->term.slot = 1;	^e2e_typed_laws$
typed-law-reapply-origin	compiler/driver/src/math_witness.cpp	term.tag == "call" || term.tag == "invoke" || term.tag == "reapply"	term.tag == "invoke" || term.tag == "reapply"	^e2e_typed_laws$
typed-law-dictionary-witness-label	compiler/artifact/src/evidence_quantifiers.cpp	n.parts.front().tag != "field_at" || !n.parts.front().parts.empty()	!n.parts.front().parts.empty()	^unit_evidence_test$
typed-law-dictionary-witness-member	compiler/artifact/src/evidence_quantifiers.cpp	return n.parts.size() == 1;	return !n.parts.empty();	^unit_evidence_test$
typed-law-dictionary-witness-call	compiler/artifact/src/evidence_quantifiers.cpp	return n.parts.size() > 1 && std::ranges::all_of(n.parts.begin() + 1	return !n.parts.empty() && std::ranges::all_of(n.parts.begin() + 1	^unit_evidence_test$
typed-law-dictionary-witness-argument	compiler/artifact/src/evidence_quantifiers.cpp	std::ranges::all_of(n.parts.begin() + 1, n.parts.end(), total_argument)	true	^unit_evidence_test$
typed-law-dictionary-witness-slot	compiler/driver/src/math_witness.cpp	N{"field_at", j - 2}	N{"field_at", j - 1}	^e2e_typed_laws$
typed-law-dictionary-witness-specialize	compiler/driver/src/math_witness.cpp	actuals, 0, true);	actuals, 0, false);	^e2e_typed_laws$
typed-law-dictionary-witness-operation	compiler/driver/src/math_witness.cpp	result->term.tag = "invoke";	result->term.tag = "member";	^e2e_typed_laws$
typed-law-projected-receiver	compiler/artifact/src/evidence_quantifiers.cpp	n.parts.front().tag == "ref" && n.parts.front().parts.empty()	!n.parts.empty()	^unit_evidence_test$
typed-law-projected-ordinal	compiler/artifact/src/evidence_quantifiers.cpp	return !n.slot && n.parts.size() == 1	return n.parts.size() == 1	^unit_evidence_test$
typed-law-projected-arity	compiler/artifact/src/evidence_quantifiers.cpp	!n.slot && n.parts.size() == 1	!n.slot && !n.parts.empty()	^unit_evidence_test$
typed-law-projected-first	compiler/artifact/src/evidence_quantifiers.cpp	n.tag == "fst" || n.tag == "snd"	n.tag == "snd"	^unit_evidence_test$
typed-law-projected-second	compiler/artifact/src/evidence_quantifiers.cpp	n.tag == "fst" || n.tag == "snd"	n.tag == "fst"	^unit_evidence_test$
typed-law-projected-value	compiler/artifact/src/evidence_quantifiers.cpp	n.tag == "value" || n.tag == "size"	n.tag == "size"	^unit_evidence_test$
typed-law-projected-length	compiler/artifact/src/evidence_quantifiers.cpp	n.tag == "value" || n.tag == "size"	n.tag == "value"	^unit_evidence_test$
typed-law-projected-fiber	compiler/driver/src/math_witness.cpp	copy(type.parts.back(), {first}, 0)	copy(type.parts.back(), {receiver}, 0)	^e2e_typed_laws$
typed-law-projected-subtype	compiler/driver/src/math_witness.cpp	type.tag == "subtype" && !type.parts.empty()	type.tag == "subtype" && type.parts.empty()	^e2e_typed_laws$
typed-law-combined-mode	compiler/artifact/src/evidence_quantifiers.cpp	!structural || edge.slot > 1	edge.slot > 1	^unit_evidence_test$
typed-law-combined-ordinal	compiler/artifact/src/evidence_quantifiers.cpp	edge.slot > 1 || edge.parts.empty()	edge.slot > 2 || edge.parts.empty()	^unit_evidence_test$
typed-law-combined-tag	compiler/artifact/src/evidence_quantifiers.cpp	record.tag != "witness" || record.parts.size()	record.parts.size()	^unit_evidence_test$
typed-law-combined-arity	compiler/artifact/src/evidence_quantifiers.cpp	record.parts.size() != 1	record.parts.empty()	^unit_evidence_test$
typed-law-combined-order	compiler/artifact/src/evidence_quantifiers.cpp	if (record.slot != leaf)	if (record.slot < leaf)	^unit_evidence_test$
typed-law-combined-extra	compiler/artifact/src/evidence_quantifiers.cpp	if (consumed != records.parts.size())	if (consumed > records.parts.size())	^unit_evidence_test$
typed-law-combined-used	compiler/artifact/src/evidence_quantifiers.cpp	if (local && !instances.used_supply)	if (local && !instances.fuel)	^unit_evidence_test$
typed-law-combined-steps	compiler/artifact/src/evidence_quantifiers.cpp	(consumed != 0) < 2	(consumed != 0) < 1	^unit_evidence_test$
typed-law-combined-finite	compiler/artifact/src/evidence_quantifiers.cpp	if (plan.supplied.slot)	if (plan.supplied.slot > 1)	^unit_evidence_test$
typed-law-combined-opened	compiler/artifact/src/evidence_quantifiers.cpp	composition->opened |= opened;	composition->opened = false;	^e2e_typed_laws$
typed-law-combined-projected	compiler/artifact/src/evidence_quantifiers.cpp	composition->projected |= instances.used_component;	composition->projected = false;	^e2e_typed_laws$
typed-law-separate-iff	compiler/artifact/src/evidence_quantifiers.cpp	std::swap(right.parts[0], right.parts[1]);	std::swap(right.parts[0], right.parts[0]);	^unit_evidence_test$
typed-law-separate-and	compiler/artifact/src/evidence_quantifiers.cpp	auto b = std::move(right.parts[1]);	auto b = std::move(right.parts[0]);	^unit_evidence_test$
typed-law-separate-case	compiler/artifact/src/evidence_quantifiers.cpp	auto b = std::move(right.parts[0].parts[1]);	auto b = std::move(right.parts[0].parts[0]);	^unit_evidence_test$
typed-law-separate-max	compiler/artifact/src/evidence_quantifiers.cpp	std::max(a.atoms, b.atoms)	std::min(a.atoms, b.atoms)	^unit_evidence_test$
typed-law-separate-both	compiler/artifact/src/evidence_quantifiers.cpp	kernel::Proposition::conjunction(std::move(a.formula), std::move(b.formula))	kernel::Proposition::disjunction(std::move(a.formula), std::move(b.formula))	^unit_evidence_test$
typed-law-separate-limit	compiler/artifact/src/evidence_quantifiers.cpp	if (splits == 7)	if (splits == 8)	^unit_evidence_test$
typed-law-separate-used	compiler/artifact/src/evidence_quantifiers.cpp	if (!splits)	if (splits > 7)	^unit_evidence_test$
typed-law-separate-polarity	compiler/artifact/src/evidence_quantifiers.cpp	while (p->tag == "all" || p->tag == "imp")	while (p->tag == "all" || p->tag == "some" || p->tag == "imp")	^unit_evidence_test$
typed-law-guide-result	compiler/driver/src/math_witness.cpp	if (match(*result, target, trial))	if (match(*result, target, trial) && trial.empty())	^e2e_typed_laws$
typed-law-guide-later	compiler/driver/src/math_witness.cpp	i > 1 && fuel; --i	i > hints.size() && fuel; --i	^e2e_typed_laws$
typed-law-guide-repeat	compiler/driver/src/math_witness.cpp	return values[*hint].term == actual;	return true;	^e2e_typed_laws$
typed-law-guide-slot	compiler/driver/src/math_witness.cpp	hint = i;	hint = 0;	^e2e_typed_laws$
typed-law-focus-mode	compiler/artifact/src/evidence_quantifiers.cpp	!structural || edge.slot || edge.parts.empty()	edge.slot || edge.parts.empty()	^unit_evidence_test$
typed-law-focus-leaf-shape	compiler/artifact/src/evidence_quantifiers.cpp	leaves[next].tag != "leaf" || leaves[next].slot != next	leaves[next].slot != next	^unit_evidence_test$
typed-law-focus-leaf-index	compiler/artifact/src/evidence_quantifiers.cpp	leaves[next].tag != "leaf" || leaves[next].slot != next	leaves[next].tag != "leaf"	^unit_evidence_test$
typed-law-focus-leaf-short	compiler/artifact/src/evidence_quantifiers.cpp	if (next >= leaves.size() ||	if (next == leaves.size()) return {Projection::Focus}; if (next >= leaves.size() ||	^unit_evidence_test$
typed-law-focus-leaf-extra	compiler/artifact/src/evidence_quantifiers.cpp	if (selections.next != selections.leaves.size())	if (selections.next > selections.leaves.size())	^unit_evidence_test$
typed-law-focus-leaf-payload	compiler/artifact/src/evidence_quantifiers.cpp	return {Projection::Focus, leaves[next++]};	++next; return {Projection::Focus};	^unit_evidence_test$
typed-law-focus-ordinal	compiler/artifact/src/evidence_quantifiers.cpp	!structural || edge.slot || edge.parts.empty()	!structural || edge.parts.empty()	^unit_evidence_test$
typed-law-focus-prefix	compiler/artifact/src/evidence_quantifiers.cpp	else if (premise.tag == "and")	else if (premise.tag == "and" || premise.tag == "or")	^unit_evidence_test$
typed-law-focus-total	compiler/artifact/src/evidence_quantifiers.cpp	if (!total_argument(term))	if (false && !total_argument(term))	^unit_evidence_test$
typed-law-focus-domain	compiler/artifact/src/evidence_quantifiers.cpp	if (infer_type(term, context) != domain)	if (false && infer_type(term, context) != domain)	^unit_evidence_test$
typed-law-focus-tag	compiler/artifact/src/evidence_quantifiers.cpp	record.tag != "instance" || record.slot >= universals.size()	record.slot >= universals.size()	^unit_evidence_test$
typed-law-focus-arity	compiler/artifact/src/evidence_quantifiers.cpp	if (fact.tag == "all")	if (false && fact.tag == "all")	^unit_evidence_test$
typed-law-focus-extra	compiler/artifact/src/evidence_quantifiers.cpp	throw Invalid{"extra universal argument"};	break;	^unit_evidence_test$
typed-law-focus-scope	compiler/artifact/src/evidence_quantifiers.cpp	if (universals.empty())	if (false && universals.empty())	^unit_evidence_test$
typed-law-focus-budget	compiler/artifact/src/evidence_quantifiers.cpp	if (!remaining || depth > kDepth)	if (depth > kDepth)	^unit_evidence_test$
typed-law-focus-via	compiler/artifact/src/evidence_quantifiers.cpp	via.slot || via.parts.empty()	via.parts.empty()	^unit_evidence_test$
typed-law-focus-positive	compiler/artifact/src/evidence_quantifiers.cpp	(goal.tag != "eq" && goal.tag != "heq")	false	^unit_evidence_test$
typed-law-focus-link	compiler/artifact/src/evidence_quantifiers.cpp	std::move(links), equation(std::move(next), value)	std::move(links), equation(value, value)	^unit_evidence_test$
typed-law-focus-end	compiler/artifact/src/evidence_quantifiers.cpp	equation(std::move(next), std::move(last))	equation(last, last)	^unit_evidence_test$
typed-law-focus-retain	compiler/artifact/src/evidence_quantifiers.cpp	premises.push_back(std::move(fact));	(void)fact;	^unit_evidence_test$
typed-law-focus-open	compiler/artifact/src/evidence_quantifiers.cpp	fact = rebase(fact.parts[1], context.size(), context.size(), &term);	fact = rebase(fact.parts[1], context.size(), context.size(), &record.parts.front());	^unit_evidence_test$
typed-law-supply-mode	compiler/artifact/src/evidence_quantifiers.cpp	!structural || edge.slot || edge.parts.size() != 2	edge.slot || edge.parts.size() != 2	^unit_evidence_test$
typed-law-supply-ordinal	compiler/artifact/src/evidence_quantifiers.cpp	!structural || edge.slot || edge.parts.size() != 2	!structural || edge.parts.size() != 2	^unit_evidence_test$
typed-law-supply-arity	compiler/artifact/src/evidence_quantifiers.cpp	!structural || edge.slot || edge.parts.size() != 2	!structural || edge.slot || edge.parts.size() < 2	^unit_evidence_test$
typed-law-supply-root	compiler/artifact/src/evidence_quantifiers.cpp	(term.tag != "call" && term.tag != "invoke" && term.tag != "reapply" && term.tag != "member") ||	false ||	^unit_evidence_test$
typed-law-supply-path	compiler/artifact/src/evidence_quantifiers.cpp	return n.tag == "call" && !n.parts.empty()	return (n.tag == "call" || n.tag == "add") && !n.parts.empty()	^unit_evidence_test$
typed-law-supply-zero	compiler/artifact/src/evidence_quantifiers.cpp	n.tag == "ref" || n == N{"nat_lit"}	n.tag == "ref" || n.tag == "nat_lit"	^unit_evidence_test$
typed-law-supply-fiber	compiler/artifact/src/evidence_quantifiers.cpp	supplied && supplied->first == n.parts[0]	supplied && supplied->first.tag == n.parts[0].tag	^unit_evidence_test$
typed-law-supply-used	compiler/artifact/src/evidence_quantifiers.cpp	plan.mode == Projection::Supply && !instances.used_supply	plan.mode == Projection::Supply && !instances.fuel	^unit_evidence_test$
typed-law-supply-limit	compiler/artifact/src/evidence_quantifiers.cpp	!ordinary(type) || terms.size() >= kSlots	!ordinary(type) || terms.size() > kSlots	^unit_evidence_test$
typed-law-supply-ordinary	compiler/artifact/src/evidence_quantifiers.cpp	!ordinary(type) || terms.size() >= kSlots	terms.size() >= kSlots	^unit_evidence_test$
typed-law-supply-duplicate	compiler/artifact/src/evidence_quantifiers.cpp	entry.second == term;	entry.second.tag.empty();	^unit_evidence_test$
typed-law-pack-right	compiler/artifact/src/evidence_quantifiers.cpp	weaken(right, before, middle);	weaken(right, before, before);	^unit_evidence_test$
typed-law-pack-left	compiler/artifact/src/evidence_quantifiers.cpp	weaken(left, middle, context.size());	weaken(left, middle, middle);	^unit_evidence_test$
typed-law-pack-used	compiler/artifact/src/evidence_quantifiers.cpp	if (unpack && !opened)	if (unpack && !opened && premises.empty())	^unit_evidence_test$
typed-law-pack-or	compiler/artifact/src/evidence_quantifiers.cpp	if (premise.tag != "and")	if (premise.tag != "and" && premise.tag != "or")	^unit_evidence_test$
typed-law-pack-imp	compiler/artifact/src/evidence_quantifiers.cpp	if (premise.tag != "and")	if (premise.tag != "and" && premise.tag != "imp")	^unit_evidence_test$
typed-law-pack-iff	compiler/artifact/src/evidence_quantifiers.cpp	if (premise.tag != "and")	if (premise.tag != "and" && premise.tag != "iff")	^unit_evidence_test$
typed-law-pack-traverse	compiler/artifact/src/evidence_quantifiers.cpp	return opened_left || opened_right;	return opened_left && opened_right;	^unit_evidence_test$
typed-law-pack-slot	compiler/artifact/src/evidence_quantifiers.cpp	introduce(premise, context);	if (depth > 1) return false; introduce(premise, context);	^unit_evidence_test$
typed-law-pair-first	compiler/artifact/src/evidence_quantifiers.cpp	{"fst", "snd"}	{"snd"}	^unit_evidence_test$
typed-law-pair-second	compiler/artifact/src/evidence_quantifiers.cpp	{"fst", "snd"}	{"fst"}	^unit_evidence_test$
typed-law-pair-slot	compiler/artifact/src/evidence_quantifiers.cpp	N projection{tag, 0, {N{"ref", i}}};	N projection{tag, 0, {N{"ref", 0}}};	^unit_evidence_test$
typed-law-pair-used	compiler/artifact/src/evidence_quantifiers.cpp	if (components && !instances.used_component)	if (components && !instances.fuel)	^unit_evidence_test$
typed-law-pair-limit	compiler/artifact/src/evidence_quantifiers.cpp	if (terms.size() == kSlots)	if (terms.size() > kSlots)	^unit_evidence_test$
typed-law-pair-fallback	compiler/artifact/src/evidence_quantifiers.cpp	if (components)	if (!components)	^unit_evidence_test$
typed-law-unit-unused	compiler/artifact/src/evidence_quantifiers.cpp	if (unit_bounds && !projection.used_unit)	if (unit_bounds && !projection.fuel)	^unit_evidence_test$
typed-law-unit-upper	compiler/artifact/src/evidence_quantifiers.cpp	n = zero(bound);	n = negate(zero(bound));	^unit_evidence_test$
typed-law-unit-lower	compiler/artifact/src/evidence_quantifiers.cpp	n = negate(zero(bound));	n = zero(bound);	^unit_evidence_test$
typed-law-unit-strict	compiler/artifact/src/evidence_quantifiers.cpp	unit_bounds && n.tag == "lt" && n.parts[1] == N{"nat_lit", 1}	unit_bounds && n.tag == "lt"	^unit_evidence_test$
typed-law-unit-inclusive	compiler/artifact/src/evidence_quantifiers.cpp	unit_bounds && n.tag == "le" && n.parts[0] == N{"nat_lit", 1}	unit_bounds && n.tag == "le"	^unit_evidence_test$
typed-law-symbolic-used	compiler/artifact/src/evidence_quantifiers.cpp	if (!projection.used)	if (!projection.fuel)	^unit_evidence_test$
typed-law-symbolic-lower	compiler/artifact/src/evidence_quantifiers.cpp	n = negate(zero(n.parts[1]));	n = zero(n.parts[1]);	^unit_evidence_test$
typed-law-symbolic-upper	compiler/artifact/src/evidence_quantifiers.cpp	n = zero(n.parts[0]);	n = negate(zero(n.parts[0]));	^unit_evidence_test$
typed-law-symbolic-literal	compiler/artifact/src/evidence_quantifiers.cpp	bound.slot ? "bottom" : "top"	bound.slot ? "top" : "bottom"	^unit_evidence_test$
typed-law-symbolic-quantifier	compiler/artifact/src/evidence_quantifiers.cpp	const bool universal = n.tag == "all";	const bool universal = n.tag == "some";	^unit_evidence_test$
typed-law-symbolic-existence	compiler/artifact/src/evidence_quantifiers.cpp	negate(std::move(guard)), std::move(body)	std::move(guard), std::move(body)	^unit_evidence_test$
typed-law-symbolic-constant	compiler/artifact/src/evidence_quantifiers.cpp	remove_unused_binder(property, scope)	N{"top"}	^unit_evidence_test$
typed-law-symbolic-dependent	compiler/artifact/src/evidence_quantifiers.cpp	mentions(property, scope) ?	mentions(property, scope + 1) ?	^unit_evidence_test$
typed-law-symbolic-scope	compiler/artifact/src/evidence_schema.cpp	{slot, slot + 1, slot, nullptr}	{slot, slot + 1, slot + 1, nullptr}	^unit_evidence_test$
typed-law-symbolic-depth	compiler/artifact/src/evidence_quantifiers.cpp	depth > kDepth || !fuel	depth > 2 * kDepth || !fuel	^unit_evidence_test$
typed-law-symbolic-edge	compiler/driver/src/math_typed.cpp	statement.parts[3] = N{"finite", 0, {edge}};	statement.parts[3] = N{"finite", 0, {N{"direct"}}};	^e2e_typed_laws$
typed-law-symbolic-callee	compiler/driver/src/math_typed.cpp	quantifies_finite(claims.at(edge.slot).statement.parts.at(1))	quantifies_finite(claims.at(edge.slot).statement.parts.at(2))	^e2e_typed_laws$
typed-law-symbolic-specialize	compiler/driver/src/math_typed.cpp	edge.tag == "forall_elim" || quantifies_finite(claim->statement)	quantifies_finite(claim->statement)	^e2e_typed_laws$
typed-law-symbolic-diagnostic	compiler/driver/src/math_typed.cpp	reason == "expected a scalar observation"	reason == "invalid scalar observation"	^e2e_typed_laws$
typed-law-decision-original	compiler/artifact/src/evidence_schema.cpp	reduction.decisions = mode.decisions;	reduction.decisions = true;	^unit_evidence_test$
typed-law-decision-ordinal	compiler/driver/src/math_typed.cpp	statement.slot = 1;	statement.slot = 0;	^e2e_typed_laws$
typed-law-polarity	compiler/artifact/src/evidence_schema.cpp	if (positive && a.tag == b.tag && a.slot == b.slot &&	if ((positive || a.tag == "call") && a.tag == b.tag && a.slot == b.slot &&	^e2e_typed_laws$
typed-law-stated-premise	compiler/artifact/src/evidence_schema.cpp	reduction.state(hypothesis);	static_cast<void>(hypothesis);	^unit_evidence_test$
typed-law-stated-type	compiler/artifact/src/evidence_schema.cpp	reduction.state(guard);	static_cast<void>(guard);	^unit_evidence_test$
typed-law-stated-conclusion	compiler/artifact/src/evidence_schema.cpp	if (assumption.tag == "imp")	if (assumption.tag == "imp" && assumption.parts.empty())	^unit_evidence_test$
typed-law-stated-antecedent	compiler/artifact/src/evidence_schema.cpp	if (assumption.tag == "imp")	if (assumption.tag == "imp" && (state(assumption.parts[0]), true))	^unit_evidence_test$
typed-law-stated-conjunct	compiler/artifact/src/evidence_schema.cpp	assumption.tag == "and" || assumption.tag == "or" || assumption.tag == "iff"	assumption.tag == "or" || assumption.tag == "iff"	^e2e_math_stated_equations$
typed-law-stated-case	compiler/artifact/src/evidence_schema.cpp	assumption.tag == "and" || assumption.tag == "or" || assumption.tag == "iff"	assumption.tag == "and" || assumption.tag == "iff"	^unit_evidence_test$
typed-law-stated-side	compiler/artifact/src/evidence_schema.cpp	assumption.tag == "and" || assumption.tag == "or" || assumption.tag == "iff"	assumption.tag == "and" || assumption.tag == "or"	^unit_evidence_test$
typed-law-stated-index	compiler/artifact/src/evidence_schema.cpp	if (carriers(*a, *b)) {	if (carriers(*a, *b) && open == false) {	^e2e_math_stated_equations$
typed-law-stated-constructor	compiler/artifact/src/evidence_schema.cpp	a->tag == "ctor" && b->tag == "ctor" && a->slot == b->slot	a->tag == "ctor" && b->tag == "ctor" && a->slot != b->slot	^e2e_math_stated_equations$
typed-law-stated-lifted	compiler/artifact/src/evidence_schema.cpp	} else if (a->tag == "down")	} else if (a->tag == "down" && open == false)	^e2e_math_stated_equations$
typed-law-stated-lifted-turned	compiler/artifact/src/evidence_schema.cpp	else if (b->tag == "down")	else if (b->tag == "down" && open == false)	^e2e_math_stated_equations$
typed-law-stated-direction	compiler/artifact/src/evidence_schema.cpp	stated.push_back(encode_schema(directed(*a, *b)));	stated.push_back(encode_schema(N{"eq", 0, {*a, *b}}));	^unit_evidence_test$
typed-law-stated-by-none	compiler/artifact/src/evidence_schema.cpp	std::ranges::find(stated, encode_schema(equation)) == stated.end()	stated.empty()	^unit_evidence_test$
typed-law-stated-itself	compiler/artifact/src/evidence_schema.cpp	return P::disjunction(atom(equation), std::move(condition));	return condition;	^unit_evidence_test$
typed-law-stated-congruence	compiler/artifact/src/evidence_schema.cpp	return P::disjunction(atom(equation), std::move(condition));	return atom(equation);	^unit_evidence_test$
typed-law-stated-force	compiler/artifact/src/evidence_schema.cpp	state(antecedent);	static_cast<void>(antecedent);	^unit_evidence_test$
typed-law-stated-scope	compiler/artifact/src/evidence_schema.cpp	stated.resize(scope);	static_cast<void>(scope);	^unit_evidence_test$
typed-law-stated-arms	compiler/artifact/src/evidence_schema.cpp	return sufficient(a, b, std::move(arms));	return arms;	^unit_evidence_test$
typed-law-stated-read	compiler/artifact/src/evidence_schema.cpp	return sufficient(a, b, std::move(carrier));	return carrier;	^unit_evidence_test$
typed-law-stated-call	compiler/artifact/src/evidence_schema.cpp	return sufficient(a, b, std::move(out));	return out;	^unit_evidence_test$
typed-law-structural	compiler/artifact/src/evidence_schema_io.cpp	return structural(*p, 0);	return structural(*p, 0) || std::holds_alternative<kernel::Reflexivity>(p->node);	^unit_evidence_test$
typed-law-identity	compiler/artifact/src/evidence_schema_io.cpp	entry.id != "typed:" + claim->identity	entry.id.empty()	^unit_evidence_test$
typed-law-missing	compiler/artifact/src/evidence_schema_io.cpp	if (entry.id.starts_with("typed:"))	if (entry.id == "typed:")	^unit_evidence_test$
typed-law-scope	compiler/artifact/src/evidence_schema_types.hpp	require(index < context.size(), "out of scope typed slot");	require(index + 1 < context.size(), "out of scope typed slot");	^unit_evidence_test$
typed-law-interface	compiler/driver/src/math_typed.cpp	entry.schema != law.schema || entry.id	entry.schema.empty() || entry.id	^e2e_typed_laws$
typed-law-local	compiler/driver/src/math_typed.cpp	!result.local_schema && candidate	candidate	^e2e_typed_laws$
typed-law-portable	compiler/artifact/src/portable.cpp	digest.update_field(entry.schema);	digest.update_field(entry.origin);	^unit_evidence_test$
recheck-bound-goal	compiler/artifact/src/evidence_read.cpp	if (recorded.premises.size() >= remaining) {	if (recorded.premises.size() > remaining) {	^unit_evidence_test$
recheck-bound-premise	compiler/artifact/src/evidence_read.cpp	kMaxEvidenceDepth - implications) {	kMaxEvidenceDepth - implications + 1) {	^unit_evidence_test$
recheck-bound-peak	compiler/artifact/src/evidence_read.cpp	deepest_ = std::max(deepest_, depth_);	deepest_ = depth_;	^unit_evidence_test$
complement-all-ones	clang/src/expressions.cpp	static_cast<std::int64_t>((std::uint64_t{1} << type.width) - 1u)};	static_cast<std::int64_t>((std::uint64_t{1} << type.width) - 2u)};	^(e2e_bit_operations|e2e_bit_operations_adversarial|negative_bit_operations|negative_bit_operations_adversarial|e2e_safety_subset)$
signed-conversion-owed	compiler/obligations/src/definedness.cpp	if (!to.is_integer() || !from.is_integer() || !to.integer_type().is_signed || to.is_domain() ||	if (true ||	^negative_signed_arithmetic$
definedness-then-arm	compiler/obligations/src/definedness.cpp	guards.emplace_back(&choice->operands[0], true);	guards.emplace_back(&choice->operands[0], false);	^e2e_signed_arithmetic$|^negative_signed_arithmetic$
definedness-else-arm	compiler/obligations/src/definedness.cpp	guards.back().second = false;	guards.back().second = true;	^e2e_signed_arithmetic$|^negative_signed_arithmetic$
term-short-circuit-guard-sense	compiler/obligations/src/definedness.cpp	guards.emplace_back(&binary->operands[0], binary->op == vir::BinaryOp::And);	guards.emplace_back(&binary->operands[0], binary->op != vir::BinaryOp::And);	^(e2e_term_short_circuits|negative_term_short_circuits)$
term-short-circuit-unguarded	compiler/obligations/src/definedness.cpp	binary != nullptr && (binary->op == vir::BinaryOp::And || binary->op == vir::BinaryOp::Or) &&	binary != nullptr && false && (binary->op == vir::BinaryOp::And || binary->op == vir::BinaryOp::Or) &&	^(e2e_term_short_circuits|negative_term_short_circuits)$
term-short-circuit-second-unowed	compiler/obligations/src/definedness.cpp	collect(binary->operands[1], guards, sites, guarded);	static_cast<void>(sites);	^(e2e_term_short_circuits|negative_term_short_circuits)$
specification-definedness	compiler/obligations/src/specification_connectives.cpp	return kernel::Proposition::conjunction(std::move(*requirement), std::move(stated));	return stated;	^(negative_signed_arithmetic|negative_term_short_circuits)$
specification-discarded-value	compiler/obligations/src/definedness.cpp	std::is_same_v<Node, vir::Floating> || std::is_same_v<Node, vir::PlaceVersion>;	std::is_same_v<Node, vir::Floating>;	^negative_term_short_circuits$
term-logical-value-arms	compiler/obligations/src/generate_terms.cpp	{*lhs, both ? *rhs : fixed, both ? fixed : *rhs});	{*lhs, both ? fixed : *rhs, both ? *rhs : fixed});	^(e2e_conditions|negative_conditions)$
invariant-connective-kind	compiler/obligations/src/generate_propositions.cpp	const bool conjunction = binary->op == vir::BinaryOp::And;	const bool conjunction = binary->op != vir::BinaryOp::And;	^(e2e_conditions|negative_conditions|e2e_disjunction|unit_quantified_propositions_test)$
premise-disjunction-in-conjunction	compiler/automation/src/arithmetic_premises.cpp	} else if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {	} else if (const auto* conjunction = static_cast<const k::And*>(nullptr)) {	^e2e_conditions$
quantified-boolean-equivalence	compiler/automation/src/arithmetic_premises.cpp	const auto left = k::predicate(eq->lhs, true);	const auto left = k::predicate(eq->lhs, false);	^e2e_collection_member_calls$
distinct-lookup-indices	compiler/automation/src/arithmetic.cpp	if (auto distinct = by_distinct_indices(goal))	if (auto distinct = std::optional<k::ProofTerm>{})	^e2e_collection_member_calls$
lookup-point-remainder	compiler/automation/src/arithmetic.cpp	return by_known_point(goal);	return std::nullopt;	^e2e_collection_member_calls$
finite-support-successor	compiler/automation/src/finite_support.cpp	return choose(successor(entry));	return choose(entry);	^e2e_finite_support$
finite-support-coverage	compiler/automation/src/finite_support.cpp	auto hit = instance_of(rule, std::move(*proof), {i});	auto hit = instance_of(rule, std::move(*proof), {k::Term::literal(z, 0)});	^e2e_finite_support$
finite-support-natural-witness	compiler/automation/src/finite_support.cpp	auto nonnegative = discharged(natural(value));	auto nonnegative = discharged(natural(zero));	^e2e_finite_support$
finite-support-natural-coverage	compiler/automation/src/finite_support.cpp	located(P::conjunction(natural(entry), equal))	located(equal)	^e2e_finite_support$
finite-support-listing-type	compiler/obligations/src/math_collections.hpp	!elements || !same_verification_type((*elements)[1], key)	!elements || !same_verification_type(key, key)	^unit_collection_membership_test$
finite-support-finite-keys	compiler/obligations/src/contracts_membership.cpp	sequence || !math_collections::finite_key_domain((*signature)[0])	!math_collections::finite_key_domain((*signature)[0])	^e2e_finite_support$
finite-support-open-sequence	compiler/automation/src/arithmetic_premises.cpp	!support && !listing	!support	^e2e_finite_support$
finite-support-lookup	compiler/automation/src/arithmetic_premises.cpp	std::holds_alternative<k::Element>(test->lhs.node) && claim	claim	^e2e_finite_support$
finite-support-search-diagnostic	compiler/automation/src/arithmetic_premises.cpp	const auto untried = candidates.size() - tried;	const auto untried = candidates.size() - candidates.size();	^e2e_finite_support$
finite-support-typed-key	compiler/artifact/src/evidence_collections.cpp	present[0].slot >= outer || present[1] != key	present[0].slot >= outer	^e2e_finite_support$
finite-support-typed-body	compiler/artifact/src/evidence_collections.cpp	body == found(read, key)	body.tag == "some"	^e2e_finite_support$
forall-machine-endpoint	compiler/automation/src/premise_matching.hpp	guarded && quantified.front().is_integer() && triggers.empty()	guarded && quantified.front() == k::Type{k::kMathInteger} && triggers.empty()	^scenario_laws_quantifiers$
first-order-split-offered	compiler/automation/src/decidable_sides.cpp	return decided_by_order(sides) || decided_by_enumeration(sides) || decided_by_first_order(sides);	return decided_by_order(sides) || decided_by_enumeration(sides) || (decided_by_first_order(sides) && false);	^(unit_arithmetic_test|e2e_conditions)$
first-order-split-only-orders	compiler/automation/src/decidable_sides.cpp	return decided_by_order(sides) || decided_by_enumeration(sides) || decided_by_first_order(sides);	return decided_by_order(sides) || decided_by_enumeration(sides) || (decided_by_first_order(sides) && false) || decide(*sides.front()).has_value();	^(e2e_disjunction|negative_conditions)$
selection-in-disjunctive-goal	compiler/automation/src/selections.cpp	return found ? found : selection_in(*disjunction->right, counting, split_keys);	return found && false ? found : std::nullopt;	^unit_arithmetic_test$
premise-selection-split	compiler/automation/src/arithmetic.cpp	if (premises_[index - 1].selected || premises_[index - 1].restated) {	if (true) {	^e2e_conditions$
indexed-selection-premise	compiler/automation/src/arithmetic.cpp	return by_derived_selection(goal);	return std::nullopt;	^e2e_dependent_signatures$
derived-selection-after-comparisons	compiler/automation/src/arithmetic.cpp	if (auto selected = by_premise_selection(goal)) {	if (auto selected = by_premise_selection(goal).or_else([&] { return by_derived_selection(goal); })) {	^e2e_allowance_verdicts$
indexed-selection-transport	compiler/automation/src/arithmetic.cpp	evidence = obligations::convert_equality(*eq, std::get<k::Eq>(exposed->node), std::move(evidence));	evidence = k::ProofTerm::reflexivity();	^e2e_dependent_signatures$
indexed-selection-direct	compiler/automation/src/arithmetic.cpp	direct ? std::optional{fact.proposition} : normalized_selection(context_, *eq)	normalized_selection(context_, *eq)	^e2e_dependent_signatures$
indexed-selection-keeps-evidence	compiler/automation/src/arithmetic.cpp	std::move(*cases), std::move(evidence));	std::move(*cases), k::ProofTerm::reflexivity());	^e2e_dependent_signatures$
implied-premise-proven	compiler/automation/src/arithmetic.cpp	premise = without_cases(boolean_budget_, [&] { return prove(*implication->premise); });	premise = std::nullopt;	^e2e_conditions$
selection-route-reads-condition	compiler/obligations/src/contracts_routes.cpp	self(choice->operands[0], true, self);	self(choice->operands[0], inside, self);	^e2e_conditional_locals$
definedness-unsequenced-call	compiler/obligations/src/contracts_evaluation.cpp	if (!sequenced_before(site, *post.call)) {	if (false && !sequenced_before(site, *post.call)) {	^negative_signed_arithmetic$
operand-order-early	clang/src/operand_orders.cpp	if (earlier && owes(operands[index], depth + 1)) {	if (false && earlier && owes(operands[index], depth + 1)) {	^negative_operand_orders$
operand-order-selection	clang/src/selections.cpp	early_operands(selecting, chosen_arms, signature.cxx17_or_later)	(static_cast<void>(selecting), std::vector<EarlyOperand>{})	^negative_operand_orders$
operand-order-declarator	clang/src/declarations.cpp	if (declared.size() > 1) {	if (false && declared.size() > 1) {	^negative_operand_orders$
operand-order-index	clang/src/nested_calls.cpp	|| !may_not_return(computed)	|| true	^negative_operand_orders$
operand-order-call-body	clang/src/operand_orders.cpp	if (may_not_return(node)) {	if (steps_[index].kind != EffectEvent::Kind::Closure && may_not_return(node)) {	^negative_operand_orders$
operand-order-snapshot	clang/src/returning_calls.cpp	if (entry_marker(function)) {	if (false && entry_marker(function)) {	^negative_entry_values_adversarial$
operand-order-pruning	compiler/elaboration/src/elaborate_expressions.cpp	shown_ && !order && std::ranges::all_of(edge->sites	shown_ && std::ranges::all_of(edge->sites	^negative_operand_orders$
operand-order-call-entry	compiler/obligations/src/contracts_evaluation.cpp	const auto on_arm = calling(scope, reached, posts);	const auto on_arm = calling(scope, reached, {});	^negative_operand_orders$
operand-order-guard	compiler/obligations/src/contracts_evaluation.cpp	for (const auto& [guard, taken] : std::views::reverse(reached.guards)) {	for (const auto& [guard, taken] : std::views::reverse(reached.guards)) { if (guard) continue;	^negative_operand_orders$
operand-order-replay	compiler/obligations/src/coverage_state.hpp	if (sequenced_before(site, *call))	if (true || sequenced_before(site, *call))	^negative_operand_orders$
pure-definedness-refused	compiler/obligations/src/generate.cpp	if (const auto site = detail::first_definedness_site(defined)) {	if (const auto site = (false ? detail::first_definedness_site(defined) : std::nullopt)) {	^negative_signed_arithmetic$
law-argument-definedness	compiler/obligations/src/generate_evidence.cpp	if (const auto sites = detail::definedness_sites(argument); !sites.empty()) {	if (const auto sites = detail::definedness_sites(argument); false && !sites.empty()) {	^negative_signed_arithmetic$
product-range-corners	kernel/src/linear.cpp	!multiply(a, b, product) || product < lowest(primitive.type) || product > highest(primitive.type)	!multiply(a, b, product)	^kernel_definedness_test$|^unit_definedness_arithmetic_test$|^negative_signed_arithmetic$
widening-conversion-range	kernel/src/linear.cpp	ranges_.emplace(variable, std::pair{lowest(from), highest(from)});	ranges_.emplace(variable, std::pair{Wide{0}, Wide{0}});	^kernel_definedness_test$|^unit_definedness_arithmetic_test$|^negative_signed_arithmetic$
conversion-identity-widening-only	kernel/src/linear.cpp	if (lowest(from) >= lowest(target) && highest(from) <= highest(target)) {	if (true) {	^kernel_definedness_test$|^unit_definedness_arithmetic_test$
truncating-remainder-magnitude	kernel/src/linear.cpp	const Wide largest = (divisor < 0 ? -divisor : divisor) - 1;	const Wide largest = (divisor < 0 ? -divisor : divisor) - 2;	^kernel_definedness_test$|^unit_definedness_arithmetic_test$
remainder-sign-of-dividend	kernel/src/linear.cpp	return either(*opposite_dividend, 0, remainder, 0);	return either(*opposite_dividend, 0, remainder, 1);	^kernel_definedness_test$|^unit_definedness_arithmetic_test$
representability-fails-outside	kernel/src/linear.cpp	return holds ? bound(**exact, primitive->type) : outside(**exact, primitive->type);	return holds ? bound(**exact, primitive->type) : (false ? outside(**exact, primitive->type) : bound(**exact, primitive->type));	^kernel_definedness_test$|^unit_definedness_arithmetic_test$
definedness-not-self-supposed	compiler/obligations/src/contracts_evaluation.cpp	emit(entered, Origin::DefinedBehavior, function_.qualified_name, site.operation->provenance.range,	auto before = entered; before.events.emplace_back(*condition); emit(before, Origin::DefinedBehavior, function_.qualified_name, site.operation->provenance.range,	^negative_signed_arithmetic$
bit-field-storage-width	clang/src/types.cpp	resolved = std::move(*storage);	(void)storage;	^e2e_bit_fields$
bit-field-elaborated-width	compiler/elaboration/src/elaborate_expressions.cpp	vir::Type storage = vir::Type::integer(type.bit_width, type.is_signed);	vir::Type storage = vir::Type::integer(type.width, type.is_signed);	^e2e_bit_fields$
bit-field-receiver-storage	clang/src/signature.cpp	converted = std::move(*storage);	(void)storage;	^e2e_bit_fields$
bit-field-clause-width	clang/src/signature.cpp	expr.type.bit_width = stored.bit_width;	(void)stored;	^e2e_bit_fields$
bit-field-pointee-storage	clang/src/formed_places.cpp	type = std::move(*storage);	(void)storage;	^e2e_bit_fields$
bit-field-read-widened	clang/src/bit_fields.cpp	if (storage->bit_width == 0) {	if (true) {	^e2e_bit_fields$
bit-field-store-marked	clang/src/bit_fields.cpp	stored.node = Conversion{{std::move(value)}, false, true};	stored.node = Conversion{{std::move(value)}, false, false};	^negative_bit_fields$
bit-field-store-bound	compiler/obligations/src/definedness.cpp	if (conversion->operands.size() == 1 && conversion->stored &&	if (false && conversion->operands.size() == 1 && conversion->stored &&	^negative_bit_fields$
bit-field-bind-converts	clang/src/lowering.cpp	value = stored_in_bit_field(std::move(value), declared, at);	(void)at;	^(e2e|negative)_bit_fields$
bit-field-update-read-widened	clang/src/writes.cpp	Expr current = widened_bit_field(previous, updated, signature.refinements);	Expr current = previous;	^e2e_compound_integer_types$
bit-field-padding	clang/src/bit_fields.cpp	if (width >= declared.width) {	if (width == declared.width) {	^negative_bit_fields$
bit-field-refinement-widened	compiler/obligations/src/contracts_membership.cpp	arguments.push_back(kernel::Term::primitive(kernel::PrimOp::Convert, declared.integer_type(), {value}));	arguments.push_back(value);	^e2e_bit_fields$
bit-field-refinement-retained	compiler/elaboration/src/elaborate_expressions.cpp	converted = std::move(storage);	return storage;	^negative_bit_field_bindings$
bit-field-union-refused	clang/src/bit_fields.cpp	if (clang_getCursorKind(clang_getCursorSemanticParent(field)) == CXCursor_UnionDecl) {	if (false) {	^negative_bit_fields$
bit-field-unnamed-skipped	clang/src/base_subobjects.cpp	if (clang_Cursor_isBitField(field) == 0 || !take(clang_getCursorSpelling(field)).empty()) {	if (true) {	^e2e_bit_fields$
bit-field-const-reference-temporary	clang/src/call_objects.cpp	if (accessed_bit_field(outer).has_value()) {	if (false) {	^e2e_bit_fields$
bit-field-default-initializer	clang/src/value_initialization.cpp	return bit_field_literal(field, model);	return bit_field_literal(field, model) ? std::optional<std::int64_t>{clang_getFieldDeclBitWidth(field)} : std::nullopt;	^negative_bit_fields$
bit-field-default-range	clang/src/value_initialization.cpp	return fitting_integer(value, model, clang_getFieldDeclBitWidth(field));	return fitting_integer(value, model, model.width);	^negative_bit_fields$
pointer-call-havocs-aliases	clang/src/calls.cpp	for (const std::size_t reached : invalidate_pointee_aliases(state, handed, invalidated)) {	for (const std::size_t reached : (false ? invalidate_pointee_aliases(state, handed, invalidated) : std::vector<std::size_t>{})) {	^negative_verified_storage$
pointer-call-havoc-without-reference-writes	clang/src/calls.cpp	        havoc_pointees({});	        (void)0;	^negative_verified_storage$
pointer-call-havoc-beside-reference-writes	clang/src/calls.cpp	    havoc_pointees(targets);	    (void)targets;	^negative_verified_storage$
representability-outside-below	kernel/src/linear.cpp	finish(expression, Wide{1} - lowest(type))	finish(expression, Wide{2} - lowest(type))	^kernel_definedness_test$
representability-outside-above	kernel/src/linear.cpp	finish(*opposite, highest(type) + 1)	finish(*opposite, highest(type) + 2)	^kernel_definedness_test$
conversion-wrap-modulus	kernel/src/linear.cpp	reduced.terms.emplace(wrap, -modulus(target));	reduced.terms.emplace(wrap, -2 * modulus(target));	^kernel_definedness_test$
division-identity-divisor	kernel/src/linear.cpp	identity.terms.emplace(*quotient, divisor);	identity.terms.emplace(*quotient, divisor + 1);	^kernel_definedness_test$
unknown-divisor-remainder-below	kernel/src/linear.cpp	either(divisor, 0, *excess, 1)	either(divisor, 0, *excess, 2)	^kernel_definedness_test$
unknown-divisor-remainder-above	kernel/src/linear.cpp	either(divisor, 0, *shortfall, 1)	either(divisor, 0, *shortfall, 2)	^kernel_definedness_test$
negative-divisor-remainder-upper	kernel/src/linear.cpp	either(*negative, 0, *upper, 1)	either(*negative, 0, *upper, 2)	^kernel_definedness_test$
negative-divisor-remainder-lower	kernel/src/linear.cpp	either(*negative, 0, *lower, 1)	either(*negative, 0, *lower, 2)	^kernel_definedness_test$
negative-divisor-remainder-zero	kernel/src/linear.cpp	either(*negative, 0, *upper, 1)	either(*negative, 1, *upper, 1)	^kernel_definedness_test$
unsigned-remainder-within-dividend	kernel/src/linear.cpp	return constrain(*within, 0);	return constrain(*within, 1);	^kernel_definedness_test$
remainder-sign-of-nonnegative-dividend	kernel/src/linear.cpp	either(dividend, 1, *opposite_remainder, 0)	either(dividend, 1, *opposite_remainder, 1)	^kernel_definedness_test$
refined-binder-membership	compiler/obligations/src/generate_propositions.cpp	suppose_membership(program, quantified->binders, std::move(stated), location,	suppose_membership(program, {}, std::move(stated), location,	^negative_quantified_propositions$|^unit_quantified_propositions_test$
refined-parameter-membership	compiler/obligations/src/generate_propositions.cpp	auto ranged = suppose_membership(program, types, std::move(body), {}, 0, &unstated, nullptr, nullptr, conclusion);	auto ranged = ((void)program, (void)conclusion, std::expected<kernel::Proposition, Failure>(std::move(body)));	^negative_quantified_propositions$|^unit_quantified_propositions_test$
forall-binder-refinement-kept	clang/src/formal.cpp	binder_type.refinements = std::move(*refined);	(void)refined;	^negative_quantified_propositions$|^e2e_refined_quantifiers$
quantified-record-members	clang/src/formal.cpp	convert_type(clang_getCursorType(binder), 0, ReferenceModel::Opaque, &signature.refinements);	convert_type(clang_getCursorType(binder));	^e2e_quantified_propositions$
equality-operand-refinement-kept	clang/src/formal.cpp	equality.operand_type.refinements = std::move(*refined);	(void)refined;	^negative_quantified_propositions$
formal-equality-refinement-owed	compiler/obligations/src/definedness.cpp	equality != nullptr && math_collections::requires_membership(equality->operand_type)	false && equality != nullptr && math_collections::requires_membership(equality->operand_type)	^negative_quantified_propositions$|^unit_quantified_propositions_test$
entry-values-post-state-shifted	compiler/obligations/src/entry_values.cpp	position += static_cast<std::uint32_t>(parameters_);	(void)parameters_;	^(e2e|negative)_entry_values$
entry-values-read-at-entry	compiler/obligations/src/entry_values.cpp	if (scoped_ && (!entry || position >= parameters_)) {	if (scoped_) {	^(e2e|negative)_entry_values$
entry-values-result-refused	compiler/obligations/src/entry_values.cpp	if (entry && position == parameters_)	if (false)	^(e2e|negative)_entry_values$
entry-values-where-written	compiler/obligations/src/contracts_build.cpp	return source::aliases_storage(parameter.passing);	return false && source::aliases_storage(parameter.passing);	^(e2e|negative)_entry_values$
entry-values-bound-outermost	compiler/obligations/src/contracts_build.cpp	values = entry;	values = arguments; (void)entry;	^(e2e|negative)_entry_values$
entry-values-return-entered	compiler/obligations/src/contracts_conditions.cpp	entry.push_back(kernel::Term::variable(kernel::parameter_reference(scope.binders.size(), index)));	entry.push_back(arguments[index]);	^(e2e|negative)_entry_values$
entry-values-call-before-effects	compiler/obligations/src/contracts_evaluation.cpp	postcondition_at(*callee, entry, arguments,	postcondition_at(*callee, arguments, arguments,	^(e2e|negative)_entry_values$
entry-values-override-entered	compiler/obligations/src/contracts_overrides.cpp	postcondition_at(stated, base_before, base_arguments, result)	postcondition_at(stated, base_arguments, base_arguments, result)	^(e2e|negative)_entry_values$
entry-values-word-unqualified	compiler/frontend/src/entry_values.cpp	return index == 0 || (tokens[index - 1].text != "::" && tokens[index - 1].text != ".");	return true;	^(e2e_entry_values|conformance_contextual_identifiers)$
entry-values-written-for-clang	compiler/frontend/src/entry_values.cpp	probe.replace(tokens[index].span.offset, 3, "$ol");	(void)probe;	^(e2e|negative)_entry_values$
entry-values-marker-reserved	compiler/frontend/src/domains.cpp	if (first.is_punctuator("$") && name.text == "ol") {	if (false) {	^(e2e|negative)_entry_values$
entry-values-nested-refused	clang/src/entry_values.cpp	if (kind == CXCursor_CallExpr && is_snapshot(clang_getCursorReferenced(cursor))) {	if (false) {	^(e2e|negative)_entry_values$
entry-values-static-storage-refused	clang/src/entry_values.cpp	if (clang_getCursorKind(named) == CXCursor_VarDecl &&	if (false && clang_getCursorKind(named) == CXCursor_VarDecl &&	^(e2e|negative)_entry_values$
entry-values-marker-instantiates-nothing	clang/src/proof_instantiation.cpp	if (entry_marker(declaration) || 	if ((false && entry_marker(declaration)) || 	^(e2e|negative)_entry_values$
range-membership-recognized	compiler/obligations/src/generate_ranges.cpp	return member && *member && **member == premise;	return false && member && *member && **member == premise;	^e2e_integer_domains$
range-membership-owed	compiler/obligations/src/generate_ranges.cpp	if (!member.has_value()) {	if (false) {	^(e2e|negative)_integer_domains$
range-definedness-owed	compiler/obligations/src/generate_proofs.cpp	std::optional<kernel::ProofTerm> required = established_here(body, *owed.left);	std::optional<kernel::ProofTerm> required = kernel::ProofTerm::reflexivity();	^negative_integer_domains$
range-rewrites-each-observation	compiler/obligations/src/generate_rewrites.cpp	found = next(true);	found = next(true) && false;	^e2e_integer_domains$
induction-restates-the-premise	compiler/obligations/src/generate_cases.cpp	return kernel::shift(outside, binders) == premise ? std::optional{std::move(outside)} : std::nullopt;	return std::optional{std::move(outside)};	^(e2e|negative)_induction$
induction-closed-past-trusted	compiler/obligations/src/generate_cases.cpp	const std::size_t standing = trusted + body.assumptions.size();	const std::size_t standing = body.assumptions.size();	^e2e_induction$
induction-disjunctive-goal	compiler/automation/src/arithmetic.cpp	searching_ == introductions_open_ && quantified->binder.is_integer()	searching_ == 0 && quantified->binder.is_integer()	^unit_arithmetic_test$
induction-witness-body	compiler/automation/src/arithmetic.cpp	self(self, *some->body, depth);	(void)some;	^unit_arithmetic_test$
existential-linked-equations	compiler/automation/src/witnesses.cpp	if (!compose || nested != 0 || fuel == 0 || found.size() >= 96 ||	if (compose || nested != 0 || fuel == 0 || found.size() >= 96 ||	^unit_arithmetic_test$
induction-right-alternative	compiler/automation/src/arithmetic.cpp	            self(self, *either->right, depth);	            (void)either;	^unit_arithmetic_test$
statement-scope	compiler/obligations/src/generate_proofs.cpp	*written = kernel::shift(*written, extra);	*written = kernel::shift(*written, 0);	^e2e_converted_propositions$
statement-quantifier	compiler/obligations/src/generate_proofs.cpp	lower_proposition(assumed.proposition, body.program, body.definitions, parameters);	lower_proposition(assumed.proposition, body.program, body.definitions, depth);	^e2e_converted_propositions$
statement-parameter	compiler/obligations/src/generate_cases.cpp	--at_zero.source_parameters;	(void)at_zero.source_parameters;	^e2e_converted_propositions$
statement-conversion	compiler/obligations/src/generate_proofs.cpp	states(shifted) || convertible(body.context, shifted, *written)	states(shifted)	^e2e_converted_propositions$
statement-premise-once	compiler/obligations/src/generate_proofs.cpp	stated ? position : kConverted	stated ? position : kRange	^e2e_converted_propositions$
statement-rewrite	compiler/obligations/src/generate_rewrites.cpp	rewrite_arguments(*node.body, terms, remaining, depth + 1, binders + 1);	return;	^e2e_converted_propositions$
quantified-rewrite-scope	compiler/obligations/src/generate_proofs.cpp	goal, engine, std::move(equality));	goal, engine);	^unit_quantified_propositions_test$|^e2e_foundation_judgments$
induction-consumes-the-predecessor	compiler/elaboration/src/elaborate_statements.cpp	if (index < frame.enclosing && mentions_position(aliases[index], frame.subject))	if (false && index < frame.enclosing && mentions_position(aliases[index], frame.subject))	^(negative_induction|negative_proof_bindings)$
induction-predecessor-again	compiler/elaboration/src/elaborate_statements.cpp	return frame.subject == position && frame.enclosing >= bound;	return false && frame.subject == position && frame.enclosing >= bound;	^negative_induction$
mathematical-observation-instantiates-nothing	clang/src/proof_instantiation.cpp	|| mathematical_namespace(declaration)) {	|| (false && mathematical_namespace(declaration))) {	^e2e_integer_domains$
mathematical-observation-not-a-candidate	clang/src/proof_instantiation.cpp	&& !mathematical_namespace(cursor)) {	&& (true || !mathematical_namespace(cursor))) {	^e2e_integer_domains$
entry-values-marker-not-a-candidate	clang/src/proof_instantiation.cpp	!self.generated_name(name) && !entry_marker(cursor)	!self.generated_name(name) && (true || !entry_marker(cursor))	^(e2e|negative)_entry_values$
void-postcondition-result-position	compiler/elaboration/src/elaborate_contracts.cpp	++position;	(void)position;	^negative_quantified_propositions$
collection-void-result	compiler/elaboration/src/elaborate_contracts.cpp	if (!visit_index_references(expression, make_room))	if (false && !visit_index_references(expression, make_room))	^negative_quantified_propositions$
collection-entry-values	compiler/obligations/src/entry_values.cpp	if (!elaboration::visit_index_references(rewritten, move_reference))	if (false && !elaboration::visit_index_references(rewritten, move_reference))	^negative_quantified_propositions$
collection-induction-index	compiler/elaboration/src/elaborate_statements.cpp	if (const auto* alias = alias_at(position)) {	if (const auto* alias = false ? alias_at(position) : nullptr) {	^negative_quantified_propositions$|^e2e_integer_domains$
collection-zero-index	compiler/elaboration/src/elaborate_statements.cpp	if (!visit_index_references(expression, shift)) {	if (false && !visit_index_references(expression, shift)) {	^e2e_integer_domains$
collection-index-equality	compiler/elaboration/include/cppl/elaboration/index_references.hpp	return type(type, equality->operand_type, 0, 0);	return equality != nullptr;	^negative_quantified_propositions$
collection-index-cast	clang/src/collection_types.cpp	result.operation = conversion->written ? Op::Cast : Op::Convert;	result.operation = Op::Convert;	^e2e_integer_domains$
analysis-target-compared	compiler/driver/src/pipeline.cpp	if (analyzed->unit.target != target->effective) {	if (false) {	^negative_analysis_target$
apple-deployment-unique	compiler/driver/src/target.cpp	std::ranges::count(job, "-triple") != 1)	std::ranges::count(job, "-triple") < 1)	^negative_objective_cpp_interfaces$
apple-deployment-of-each-stage	compiler/driver/src/target.cpp	return job_triple(stage) == target;	return job_triple(stage).has_value();	^negative_analysis_target$
compile-stages-one-chain	compiler/driver/src/target.cpp	*std::next(output) != jobs[stage].back())	std::next(output)->empty())	^negative_analysis_target$
compile-stages-written	compiler/driver/src/target.cpp	output == before.end() || std::next(output) == before.end() ||	output != before.end() &&	^negative_analysis_target$
objective-c-semantics-of-each-stage	compiler/driver/src/target.cpp	return objective_c_options(job) != options;	return objective_c_options(job).empty();	^negative_analysis_target$
apple-deployment-identity	compiler/driver/src/interface_io.cpp	configuration.target = std::move(deployment->triple);	configuration.target = std::move(triple);	^negative_objective_cpp_interfaces$
analysis-target-named	compiler/driver/src/target.cpp	given.push_back("--target=" + target.triple);	(void)target.triple;	^negative_analysis_target$
analysis-release-present	compiler/driver/src/target.cpp	if (driver.empty())	if (false && driver.empty())	^negative_analysis_target$
analysis-release-match	compiler/driver/src/target.cpp	if (driver != analysis)	if (false && driver != analysis)	^negative_analysis_target$
analysis-release-exact	compiler/driver/src/target.cpp	if (driver != analysis)	if (!driver.starts_with(analysis))	^negative_analysis_target$
analysis-configuration-read	compiler/driver/src/target.cpp	given.push_back("--config=" + file);	(void)file;	^negative_analysis_target$
analysis-default-configuration-unread	compiler/driver/src/target.cpp	given.emplace_back("--no-default-config");	(void)given;	^negative_analysis_target$
xtu-files-read-recorded	compiler/driver/src/driver.cpp	files.insert(files.end(), read->begin(), read->end());	(void)read;	^negative_cross_tu$
xtu-files-read-own-rule	compiler/driver/src/interface_io.cpp	if (argument == "-MF" || argument == "-MT" || argument == "-MQ" || argument == "-MJ") {	if (false) {	^negative_cross_tu$
dependency-rule-target	compiler/driver/src/dependencies.cpp	if (!text.starts_with(target) || text.size() == target.size() || text[target.size()] != ':') {	if (false) {	^unit_dependencies_test$
dependency-one-rule	compiler/driver/src/dependencies.cpp	if (!blank(text[rest])) {	if (false && !blank(text[rest])) {	^unit_dependencies_test$
dependency-escaped-space	compiler/driver/src/dependencies.cpp	name.push_back(' ');	(void)0;	^unit_dependencies_test$
dependency-escaped-hash	compiler/driver/src/dependencies.cpp	name.push_back('#');	(void)0;	^unit_dependencies_test$
dependency-escaped-dollar	compiler/driver/src/dependencies.cpp	name.push_back('$');	(void)0;	^unit_dependencies_test$
driver-language-reset-for-any-input	compiler/driver/src/arguments.cpp	std::ranges::any_of(options.positional, [index](std::size_t later) { return later > index; });	std::ranges::any_of(options.inputs, [index](const Input& later) { return later.argument_index > index; });	^integration_driver_inputs$
domain-protect-name	compiler/driver/src/domain_preprocessing.cpp	copy += marker;	if (text[offset + 1] != 'Z') copy += marker;	^negative_integer_domains$
domain-discarded-argument	compiler/driver/src/domain_preprocessing.cpp	if (may_include) {	if (may_include && bytes(output).value_or("").contains('@')) {	^negative_integer_domains$
domain-conditional-argument	compiler/frontend/src/lexer.cpp	kind.is_identifier("if") || kind.is_identifier("elif")	kind.is_identifier("elif")	^(unit_lexer_test|negative_integer_domains)$
domain-header-name	compiler/frontend/src/lexer.cpp	if (direct || query) {	if (direct && query) {	^(unit_lexer_test|e2e_integer_domains|negative_integer_domains)$
domain-embed-arguments	compiler/frontend/src/lexer.cpp	kind.is_identifier("embed") || kind.is_identifier("pragma")	kind.is_identifier("pragma")	^unit_lexer_test$
domain-trigraph-splice	compiler/frontend/src/lexer.cpp	if (trigraphs && current == '?'	if (false && trigraphs && current == '?'	^(unit_lexer_test|negative_integer_domains)$
domain-splice	compiler/frontend/src/lexer.cpp	&& is_horizontal_space(text[end]))	&& false && is_horizontal_space(text[end]))	^(unit_lexer_test|negative_integer_domains)$
domain-config	compiler/driver/src/target.cpp	if (!frontend::domain_offsets(definition).empty())	if (false && !frontend::domain_offsets(definition).empty())	^negative_integer_domains$
domain-remapped-file	compiler/driver/src/target.cpp	arg.contains("vfsoverlay") || arg.contains("remap-file")	arg.contains("ignored-file-replacement")	^negative_integer_domains$
domain-define-option	compiler/driver/src/domain_preprocessing.cpp	!flag.starts_with("--define-macro=")	!flag.starts_with("--not-a-define=")	^negative_integer_domains$
domain-protect-includes	compiler/driver/src/domain_preprocessing.cpp	if (domains.files.size() != initial) {	if (false && domains.files.size() != initial) {	^e2e_integer_domains$
driver-every-input-out-of-preprocessing	compiler/driver/src/arguments.cpp	if (index < is_input.size()) {	if (index < is_input.size() && std::ranges::any_of(options.inputs, [index](const Input& input) { return input.argument_index == index; })) {	^integration_driver_inputs$
driver-every-cpp-extension	compiler/driver/src/options.cpp	{".cpp", ".CPP", ".cc", ".CC", ".cp", ".cxx", ".CXX", ".c++", ".C++", ".C", ".cppl"}	{".cpp", ".cc", ".cxx", ".c++", ".C", ".cppl"}	^integration_driver_inputs$
driver-preprocessing-options-unread	compiler/driver/src/arguments.cpp	if (!replacements.empty() && !preprocessing) {	if (false && !replacements.empty() && !preprocessing) {	^integration_driver_inputs$
driver-preprocessing-options-kept-for-sources	compiler/driver/src/arguments.cpp	preprocessing = preprocessing || !unpreprocessed_input(options.arguments[index]);	preprocessing = preprocessing || false;	^integration_driver_inputs$
driver-unpreprocessed-inputs	compiler/driver/src/arguments.cpp	return path.find(".so.") != std::string_view::npos ||	return false && path.find(".so.") != std::string_view::npos &&	^integration_driver_inputs$
driver-search-options-unread-without-link	compiler/driver/src/arguments.cpp	if (separate(kSeparate) || (compile_only && separate(kSearchSeparate))) {	if (separate(kSeparate) || (false && compile_only && separate(kSearchSeparate))) {	^integration_driver_inputs$
driver-sdk-kept-for-apple-systems	compiler/driver/src/arguments.cpp	if (argument.starts_with("-isysroot") && reads_sdk(target)) {	if (false && argument.starts_with("-isysroot") && reads_sdk(target)) {	^unit_driver_arguments_test$
driver-sdk-unread-elsewhere	compiler/driver/src/arguments.cpp	if (target.empty()) {	if (true || target.empty()) {	^unit_driver_arguments_test$
driver-sdk-target-not-known	compiler/driver/src/arguments.cpp	if (target.empty()) {	if (false && target.empty()) {	^unit_driver_arguments_test$
driver-sdk-target-of-the-unit	compiler/driver/src/pipeline.cpp	outcome.target = target->effective;	(void)target->effective;	^integration_sdk_options$
driver-sdk-target-of-a-piped-unit	compiler/driver/src/driver.cpp	outcome.target = target->effective;	(void)target->effective;	^integration_sdk_options$
driver-sdk-target-of-a-checked-link	compiler/driver/src/one_step_link.cpp	compile_arguments(alone, replaced, overlay, target);	compile_arguments(alone, replaced, overlay, target.empty() ? target : "wasm32");	^integration_sdk_options$
analysis-options-of-the-compile	compiler/driver/src/target.cpp	runtime_arguments(unit, target.effective);	unit;	^unit_driver_arguments_test$
driver-dependency-file-named	compiler/driver/src/arguments.cpp	if (!named_file) {	if (false) {	^integration_driver_inputs$
msp-strongest-policy-governs	compiler/driver/src/memory_safety.cpp	return left < right ? right : left;	return left == right ? left : right;	^unit_memory_safety_test$|^unit_driver_options_test$|^e2e_memory_safety_profile$
msp-claim-never-promoted	compiler/driver/src/memory_safety.cpp	claim.outcome = weaker(claim.outcome, outcome);	claim.outcome = outcome;	^unit_memory_safety_test$
msp-not-modeled-rejected	compiler/driver/src/memory_safety.cpp	return {Outcome::Rejected, definition.reason, false};	return {Outcome::Checked, definition.reason, false};	^unit_memory_safety_test$|^e2e_memory_safety_profile$
msp-objective-cpp-not-certified	compiler/driver/src/profile_domain.cpp	!runtime_digest.empty() && input.language == Language::Cpp;	!runtime_digest.empty();	^e2e_memory_safety_profile$
msp-strict-refuses-declared-unsafe	compiler/driver/src/memory_safety.cpp	if (policy == Policy::MemorySafeStrict) {	if (false) {	^unit_memory_safety_test$|^e2e_memory_safety_profile$
msp-strict-refuses-dependencies	compiler/driver/src/memory_safety.cpp	const bool strict = policy == Policy::MemorySafeStrict;	const bool strict = policy == Policy::Ordinary;	^unit_memory_safety_test$|^e2e_memory_safety_profile$
msp-strict-refuses-declared-assumption	compiler/driver/src/memory_safety.cpp	if (policy != Policy::MemorySafeStrict) {	if (policy != Policy::Ordinary) {	^unit_memory_safety_test$
msp-dependency-weakens-definition	compiler/driver/src/memory_safety.cpp	if (rests.outcome > verdict.outcome) {	if (false) {	^unit_memory_safety_test$
msp-exclusion-rejects	compiler/driver/src/memory_safety.cpp	if (!domain.exclusions.empty()) {	if (false) {	^unit_memory_safety_test$
msp-open-entry-conditional	compiler/driver/src/memory_safety.cpp	if (!claim.open_entries.empty()) {	if (false) {	^unit_memory_safety_test$
msp-only-executable-closed	compiler/driver/src/memory_safety.cpp	claim.closed = domain.scope == Scope::Executable;	claim.closed = true;	^unit_memory_safety_test$|^e2e_memory_safety_profile$
msp-open-entry-listed	compiler/driver/src/memory_safety.cpp	if (definition.external && domain.scope != Scope::Executable) {	if (false) {	^unit_memory_safety_test$|^e2e_memory_safety_profile$
msp-profile-option-strongest	compiler/driver/src/options.cpp	options.profile = strongest(options.profile, *policy);	options.profile = *policy;	^unit_driver_options_test$|^e2e_memory_safety_profile$
msp-every-unit-scanned	compiler/driver/src/driver.cpp	if ((summary.memory_safety.has_value() || request.record_dependencies) && !outcome.failed) {	if (false) {	^e2e_memory_safety_profile$
msp-claim-decided	compiler/driver/src/driver.cpp	if (summary.memory_safety.has_value() && !failed) {	if (false) {	^e2e_memory_safety_profile$
msp-compare-definitions	compiler/driver/src/shared_definitions.cpp	!meaning || meaning != prior->second.meaning	!meaning	^negative_profile_definitions$
msp-assumed-storage	clang/src/resource_admission.cpp	if (auto reason = assumed_storage(definition, {})) {	if (auto reason = assumed_storage(definition, {}); false) {	^negative_profile_alignment$
msp-misaligned-storage	clang/src/resource_admission.cpp	if (auto reason = misaligned_storage(body, {})) {	if (auto reason = misaligned_storage(body, {}); false) {	^negative_profile_alignment$
bind-compare-sources	compiler/driver/src/shared_definitions.cpp	if (options.inputs.size() < 2) {	if (options.inputs.size() <= 2) {	^negative_shared_definitions$
bind-compare-imports	compiler/driver/src/link_binding.cpp	definitions.include(bound.origin, bound.recorded.definitions)	definitions.include(bound.origin, {})	^negative_shared_definitions$
bind-unrecorded-copy	compiler/driver/src/link_binding.cpp	if (definitions.contains(symbol) &&	if (false && definitions.contains(symbol) &&	^negative_shared_definitions$
bind-native-operator	compiler/driver/src/native_files.cpp	if (clangbridge::library_operator_symbol(name)) {	if (false && clangbridge::library_operator_symbol(name)) {	^negative_linked_allocation$
bind-source-operator	compiler/driver/src/shared_definitions.cpp	if (clangbridge::library_operator_symbol(symbol)) {	if (false && clangbridge::library_operator_symbol(symbol)) {	^negative_linked_allocation$
bind-native-handler	compiler/driver/src/native_files.cpp	if (clangbridge::new_handler_setter(symbol->name)) {	if (selection != Listing::Imports && clangbridge::new_handler_setter(symbol->name)) {	^negative_linked_allocation$
bind-source-handler	compiler/driver/src/shared_definitions.cpp	std::ranges::any_of(code->names(symbol), clangbridge::new_handler_setter)	false	^negative_linked_allocation$
bind-compare-compiled	compiler/driver/src/link_binding.cpp	definitions.include(unit.source, unit.definitions)	definitions.include(unit.source, {})	^negative_shared_definitions$
bind-unknown-meaning	compiler/artifact/src/interface_binding.cpp	meaning = *digest;	meaning = source::Digest{};	^unit_interface_test$
msp-link-only-command-refused	compiler/driver/src/driver.cpp	if (options.profile != Policy::Ordinary && options.inputs.empty() && !options.positional.empty()) {	if (false) {	^e2e_memory_safety_profile$
msp-profile-never-dropped	compiler/driver/src/driver.cpp	if (options.profile != Policy::Ordinary && (options.passthrough || !options.emit_erased_header.empty())) {	if (false) {	^e2e_memory_safety_profile$
msp-closure-unread-options	compiler/driver/src/profile_domain.cpp	if (matches(argument, kUnreadPrefixes, kUnreadWords)) {	if (false && matches(argument, kUnreadPrefixes, kUnreadWords)) {	^e2e_memory_safety_profile$
msp-scan-unread-language	compiler/driver/src/profile_domain.cpp	if (input.language == Language::Unsupported) {	if (false) {	^e2e_memory_safety_profile$
msp-scan-header-unit	compiler/driver/src/profile_domain.cpp	if (input.is_header) {	if (false) {	^e2e_memory_safety_profile$
msp-scan-argument-environment	compiler/driver/src/profile_domain.cpp	if (const std::optional<std::string> variable = argument_editing_environment()) {	if (const std::optional<std::string> variable = std::optional<std::string>{}) {	^e2e_memory_safety_profile$
msp-scan-configuration-files	compiler/driver/src/profile_domain.cpp	for (const std::string& file : target->configuration_files) {	for (const std::string& file : std::vector<std::string>{}) {	^e2e_memory_safety_profile$
msp-rejected-claim-fails	compiler/driver/src/profile_domain.cpp	if (claim.outcome == Outcome::Rejected) {	if (false) {	^e2e_memory_safety_profile$
msp-closure-link-inputs	compiler/driver/src/profile_domain.cpp	if (index >= compiled.size() || compiled[index]) {	if (true) {	^e2e_memory_safety_profile$
msp-closure-response-file	compiler/driver/src/profile_domain.cpp	if (argument.starts_with('@')) {	if (false) {	^e2e_memory_safety_profile$
msp-closure-emission-options	compiler/driver/src/profile_domain.cpp	if (matches(argument, kEmissionPrefixes, kEmissionWords)) {	if (false && matches(argument, kEmissionPrefixes, kEmissionWords)) {	^e2e_memory_safety_profile$
msp-closure-link-options	compiler/driver/src/profile_domain.cpp	} else if (links && matches(argument, kLinkPrefixes, kLinkWords)) {	} else if (false && links && matches(argument, kLinkPrefixes, kLinkWords)) {	^e2e_memory_safety_profile$
msp-shared-library-open	compiler/driver/src/profile_domain.cpp	domain.scope = shared ? Scope::SharedLibrary : Scope::Executable;	domain.scope = shared ? Scope::Executable : Scope::Executable;	^e2e_memory_safety_profile$
msp-unsafe-block-dependency	compiler/driver/src/profile_domain.cpp	definition.dependencies.push_back(Dependency{DependencyKind::UnsafeCode, {}, block});	(void)block;	^e2e_memory_safety_profile$
msp-declared-unsafe-coverage	compiler/driver/src/profile_domain.cpp	definition.coverage = found.unsafe ? Coverage::DeclaredUnsafe : Coverage::NotModeled;	definition.coverage = Coverage::NotModeled;	^e2e_memory_safety_profile$
msp-trusted-law-declared	compiler/driver/src/profile_domain.cpp	domain.declared.push_back(Dependency{DependencyKind::TrustedLaw, law.premise.name, law.premise.location});	(void)law;	^e2e_memory_safety_profile$
msp-trusted-memory-law-declared	compiler/driver/src/profile_domain.cpp	domain.declared.push_back(Dependency{DependencyKind::TrustedMemoryLaw, law.name, law.location});	(void)law;	^e2e_memory_safety_profile$
msp-imported-interface-declared	compiler/driver/src/profile_artifacts.cpp	domain.declared.push_back(Dependency{DependencyKind::ImportedContract, path, {}});	static_cast<void>(path);	^e2e_memory_safety_profile$
msp-declared-refusal-named	compiler/driver/src/profile_domain.cpp	report(engine, Severity::Error, Category::Policy, profile + verdict.reason, dependency.location);	(void)verdict;	^e2e_memory_safety_profile$
msp-record-not-ordinary	compiler/artifact/src/interface_profile.cpp	if (spelled(kPolicies, record.policy).empty()) {	if (false) {	^unit_interface_safety_test$
msp-record-strict-claim-unchecked	compiler/artifact/src/interface_profile.cpp	if (strict && record.claim == SafetyOutcome::Unchecked) {	if (false) {	^unit_interface_safety_test$
msp-record-strict-definition-unchecked	compiler/artifact/src/interface_profile.cpp	if (strict && definition.outcome == SafetyOutcome::Unchecked) {	if (false) {	^unit_interface_safety_test$
msp-record-claim-not-stronger	compiler/artifact/src/interface_profile.cpp	if (definition.outcome > record.claim) {	if (false) {	^unit_interface_safety_test$
msp-record-open-entry-conditional	compiler/artifact/src/interface_profile.cpp	if (definition.external && record.scope != SafetyScope::Executable && record.claim == SafetyOutcome::Checked) {	if (false) {	^unit_interface_safety_test$
msp-record-strict-assumption	compiler/artifact/src/interface_profile.cpp	if (strict && dependency.kind != SafetyAssumption::TrustedLaw &&	if (false && dependency.kind != SafetyAssumption::TrustedLaw &&	^unit_interface_safety_test$
msp-record-checked-when-written	compiler/artifact/src/interface_profile.cpp	if (const std::optional<std::string> problem = safety_problem(record)) {	if (const std::optional<std::string> problem = std::optional<std::string>{}) {	^unit_interface_safety_test$
msp-record-checked-when-read	compiler/artifact/src/interface_profile.cpp	if (const std::optional<std::string> refused = safety_problem(record)) {	if (const std::optional<std::string> refused = std::optional<std::string>{}) {	^unit_interface_safety_test$
msp-record-definitions-ordered	compiler/artifact/src/interface_profile.cpp	if (!previous.empty() && !(previous < definition_text.fields[1])) {	if (false) {	^unit_interface_safety_test$
msp-import-weaker-policy-refused	compiler/driver/src/profile_artifacts.cpp	if (recorded < domain.policy) {	if (false) {	^e2e_memory_safety_profile$
msp-interface-records-profile	compiler/driver/src/driver.cpp	recorded.memory_safety = std::move(*safety);	static_cast<void>(safety);	^e2e_memory_safety_profile$
msp-profile-report-version	compiler/driver/src/trust_report.cpp	json.number(summary.memory_safety.has_value() ? kProfileTrustReportVersion : kTrustReportVersion);	json.number(kTrustReportVersion);	^e2e_memory_safety_profile$
msp-scan-destructor	clang/src/runtime_domain.cpp	if (!destroyed_trivially(type, 0)) {	if (false) {	^e2e_memory_safety_profile$
msp-scan-provided-destructor	clang/src/runtime_domain.cpp	(clang_CXXMethod_isDefaulted(method) == 0 || clang_CXXMethod_isVirtual(method) != 0)) {	(false)) {	^e2e_memory_safety_profile$
msp-scan-trivial-construction-pod	clang/src/runtime_domain.cpp	clang_CXXConstructor_isDefaultConstructor(constructor) != 0 && clang_isPODType(type) != 0) {	clang_CXXConstructor_isDefaultConstructor(constructor) != 0) {	^e2e_memory_safety_profile$
msp-scan-function-reference	clang/src/runtime_domain.cpp	if (!callee) {	if (!callee && false) {	^e2e_memory_safety_profile$
msp-scan-lambda	clang/src/runtime_domain.cpp	return "its initializer holds a lambda, whose body is code";	break;	^e2e_memory_safety_profile$
msp-scan-explicit-instantiation	clang/src/runtime_domain.cpp	if (next == "<" || std::ranges::contains(kNotInstantiating, before)) {	if (next == "<" || std::ranges::contains(kNotInstantiating, before) || true) {	^e2e_memory_safety_profile$
msp-scan-assembly	clang/src/runtime_domain.cpp	if (words.front() == "asm" || words.front() == "__asm" || words.front() == "__asm__") {	if (false) {	^e2e_memory_safety_profile$
msp-scan-system-out-of-line	clang/src/runtime_domain.cpp	if (clang_Cursor_isFunctionInlined(cursor) != 0 && !kept) {	if (true) {	^e2e_memory_safety_profile$
msp-scan-consteval-only	clang/src/runtime_domain.cpp	if (has_word(words, "consteval")) {	if (true) {	^e2e_memory_safety_profile$
msp-scan-partial-specialization-only	clang/src/runtime_domain.cpp	if (take(clang_getCursorUSR(cursor)).find("@VP>") != std::string::npos) {	if (true) {	^e2e_memory_safety_profile$
msp-scan-variable-chain	clang/src/runtime_domain.cpp	if (std::optional<std::string> found = runtime_initialization(definition, chain + 1, seen)) {	if (std::optional<std::string> found = std::optional<std::string>{}) {	^e2e_memory_safety_profile$
msp-scan-initializer-call	clang/src/runtime_domain.cpp	if (!constant && !detail::constant_at_startup(cursor)) {	if (!constant && clang_Cursor_getNumArguments(cursor) != 1 && !detail::constant_at_startup(cursor)) {	^negative_profile_initializers$
msp-scan-unevaluated-requirements	clang/src/runtime_domain.cpp	if (kind == CXCursor_RequiresExpr &&	if (false && kind == CXCursor_RequiresExpr &&	^negative_profile_initializers$
msp-scan-initializer-width	clang/src/constant_values.cpp	Index::from_unsigned(type->width - bits)	Index::from_unsigned(64u - bits)	^negative_profile_initializers$
msp-scan-initializer-layout	clang/src/constant_values.cpp	name == "__builtin_offsetof"	name == "__builtin_offsetof_unavailable"	^negative_profile_initializers$
driver-dependency-target-named	compiler/driver/src/arguments.cpp	if (!named_target) {	if (false) {	^integration_driver_inputs$
driver-runtime-named-after-source	compiler/driver/src/pipeline.cpp	request.scratch / (std::filesystem::path(request.stem).stem().string() + ".ii");	request.scratch / (request.stem + ".runtime.ii");	^integration_driver_inputs$
driver-separate-value-options	compiler/driver/src/options.cpp	if (std::ranges::find(kValueOptions, argument) != kValueOptions.end()) {	if (false && std::ranges::find(kValueOptions, argument) != kValueOptions.end()) {	^negative_analysis_options$|^unit_driver_options_test$
driver-config-value-option	compiler/driver/src/options.cpp	"--config",	"--config-unlisted",	^negative_analysis_options$|^unit_driver_options_test$
driver-multiple-value-options	compiler/driver/src/options.cpp	return multiple->values;	return 1;	^negative_analysis_options$|^unit_driver_options_test$
driver-joined-and-separate-options	compiler/driver/src/options.cpp	if (std::ranges::any_of(kJoinedAndSeparatePrefixes,	if (false && std::ranges::any_of(kJoinedAndSeparatePrefixes,	^negative_analysis_options$|^unit_driver_options_test$
driver-option-values-recorded	compiler/driver/src/options.cpp	options.option_value.push_back(values_left != 0);	options.option_value.push_back(false);	^negative_analysis_options$|^unit_driver_options_test$
driver-option-kept-with-values	compiler/driver/src/arguments.cpp	const std::size_t span = option_span(options, index);	const std::size_t span = 1;	^negative_analysis_options$
driver-runtime-option-kept-with-values	compiler/driver/src/arguments.cpp	if (!option_value(options, index) &&	if (true &&	^negative_analysis_options$
driver-options-end	compiler/driver/src/options.cpp	} else if (argument == "--" && values_left == 0) {	} else if (argument == "---" && values_left == 0) {	^negative_analysis_options$|^unit_driver_options_test$
driver-options-end-not-a-value	compiler/driver/src/options.cpp	} else if (argument == "--" && values_left == 0) {	} else if (argument == "--") {	^unit_driver_options_test$
driver-input-named-as-an-option	compiler/driver/src/options.cpp	argument.insert(0, "./");	argument.insert(0, "");	^negative_link_binding$|^unit_driver_options_test$
driver-dependencies-spelled-out	compiler/driver/src/options.cpp	if (argument == "--write-dependencies") {	if (false) {	^integration_driver_inputs$|^unit_driver_options_test$
driver-user-dependencies-spelled-out	compiler/driver/src/options.cpp	if (argument == "--write-user-dependencies") {	if (false) {	^integration_driver_inputs$|^unit_driver_options_test$
driver-dependencies-handed-one-file	compiler/driver/src/options.cpp	if (handed.size() == 2) {	if (handed.size() >= 2) {	^integration_driver_inputs$|^unit_driver_options_test$
driver-dependencies-handed-first	compiler/driver/src/options.cpp	if (handed.empty() || (handed.front() != "-MD" && handed.front() != "-MMD")) {	if (handed.empty()) {	^unit_driver_options_test$
driver-dependencies-not-a-value	compiler/driver/src/options.cpp	values_left == 0 ? dependency_options(argument)	true ? dependency_options(argument)	^unit_driver_options_test$
driver-dependencies-file-a-value	compiler/driver/src/options.cpp	options.option_value.push_back(at == 2);	options.option_value.push_back(false);	^unit_driver_options_test$
driver-handed-values-empty	compiler/driver/src/options.cpp	if (!value.empty()) {	if (true) {	^unit_driver_options_test$
driver-handed-refused	compiler/driver/src/driver.cpp	return lost_option(input, *handed);	(void)lost_option(input, *handed);	^integration_handed_options$
driver-handed-refused-in-text-alone	compiler/driver/src/driver.cpp	const detail::PipelineRequest::Rejection lost = lost_option(input, *handed);	const detail::PipelineRequest::Rejection lost{};	^integration_handed_options$
driver-handed-refused-by-the-profile	compiler/driver/src/profile_domain.cpp	if (const std::optional<HandedOption> handed = handed_options(options.arguments).other) {	if (const std::optional<HandedOption> handed; handed.has_value()) {	^integration_handed_options$
driver-handed-known	compiler/driver/src/options.cpp	return alone ? 1 : 0;	return 1;	^integration_handed_options$|^unit_driver_options_test$
driver-handed-value-apart	compiler/driver/src/options.cpp	if (std::ranges::contains(kBeforeValue, option)) {	if (false) {	^unit_driver_options_test$
driver-handed-rule-of-the-interface	compiler/driver/src/interface_io.cpp	const std::vector<std::string> given = without_handed_rule(arguments);	const std::vector<std::string>& given = arguments;	^integration_handed_options$
driver-handed-rule-of-the-domains	compiler/driver/src/domain_preprocessing.cpp	const std::vector<std::string> command = without_handed_rule(given);	const std::vector<std::string>& command = given;	^integration_handed_options$
driver-printing-left-out	compiler/driver/src/domain_preprocessing.cpp	const std::vector<std::string> arguments = without_printing(given);	const std::vector<std::string>& arguments = given;	^integration_handed_options$
driver-printing-value	compiler/driver/src/options.cpp	const std::size_t end = options ? std::min(given.size(), index + 1 + separate_values(given[index])) : index + 1;	const std::size_t end = index + 1;	^unit_driver_options_test$
driver-verbose-spelled-out	compiler/driver/src/arguments.cpp	return option == "-v" || option == "--verbose";	return option == "-v";	^negative_analysis_options$
driver-verbose-questions-quiet	compiler/driver/src/arguments.cpp	joined_language(argument).has_value() || prints_commands(argument)));	joined_language(argument).has_value()));	^negative_analysis_options$
driver-verbose-preprocessing	compiler/driver/src/driver.cpp	if (detail::verbose(options)) {	if (false && detail::verbose(options)) {	^negative_analysis_options$
analysis-configuration-found-once	compiler/driver/src/target.cpp	if (!names_configuration) {	if (true || !names_configuration) {	^negative_analysis_options$
analysis-response-file-refused	compiler/driver/src/driver.cpp	if (response.has_value()) {	if (false) {	^negative_analysis_options$
analysis-nested-response-file	compiler/driver/src/target.cpp	if (file != job.end())	if (false && file != job.end())	^negative_analysis_options$
analysis-nested-response-file-sought	compiler/driver/src/target.cpp	return arg.contains('@');	return arg.starts_with('@');	^negative_analysis_options$
analysis-nested-response-file-configured	compiler/driver/src/target.cpp	const bool hands_on = named || !target.configuration_files.empty();	const bool hands_on = named;	^negative_analysis_options$
analysis-nested-response-file-unanswered	compiler/driver/src/target.cpp	return std::unexpected("could not check whether Clang's compile job reads a response file");	static_cast<void>(jobs);	^negative_analysis_options$
analysis-question-unused-arguments	compiler/driver/src/target.cpp	{"-Qunused-arguments", "-x", source_type(language), action, "-###", probe.string()}	{"-x", source_type(language), action, "-###", probe.string()}	^negative_analysis_options$
counterexample-implication-unknown	compiler/automation/src/model.cpp	return premise == Truth::True && conclusion == Truth::False ? Truth::False : Truth::Unknown;	return conclusion == Truth::False ? Truth::False : Truth::Unknown;	^unit_counterexample_test$
counterexample-disjunction-unknown	compiler/automation/src/model.cpp	return left == Truth::False && right == Truth::False ? Truth::False : Truth::Unknown;	return right == Truth::False ? Truth::False : Truth::Unknown;	^unit_counterexample_test$
counterexample-instances-sampled	compiler/automation/src/model.cpp	Truth result = covered ? exhausts : Truth::Unknown;	Truth result = covered || !whole ? exhausts : Truth::Unknown;	^unit_counterexample_test$
counterexample-agreeing-values	compiler/automation/src/model.cpp	if (first.at == second.at) {	if (first.at.path == second.at.path) {	^unit_counterexample_test$
counterexample-premise-unsupposed	compiler/automation/src/counterexample.cpp	if (conclusion == Truth::False && open.empty()) {	if (conclusion == Truth::False) {	^unit_counterexample_test$
counterexample-element-in-range	compiler/automation/src/model_values.cpp	position->value >= domain->extent ||	false ||	^unit_counterexample_test$
counterexample-conjunction-unknown	compiler/automation/src/model.cpp	return left == Truth::True && right == Truth::True ? Truth::True : Truth::Unknown;	return right == Truth::True ? Truth::True : Truth::Unknown;	^unit_counterexample_test$
readable-goal-denied-choice-whole	compiler/obligations/src/readable.cpp	truthful->value == 1 && choice	choice	^unit_readable_goal_test$
readable-goal-names-in-scope	compiler/obligations/src/readable.cpp	bound.push_back(binder_name(names, bound.size()));	bound.insert(bound.begin(), binder_name(names, bound.size()));	^unit_readable_goal_test$
verify-only-writes-no-output	compiler/driver/src/arguments.cpp	if (!names_an_output(options.arguments[index]) || option_value(options, index)) {	if (!(false && names_an_output(options.arguments[index])) || option_value(options, index)) {	^e2e_cli_commands$
verify-only-refuses-cppl-outputs	compiler/driver/src/arguments.cpp	if (!path->empty()) {	if (false) {	^e2e_cli_commands$
analysis-override-environment-refused	compiler/driver/src/pipeline.cpp	if (const std::optional<std::string> variable = argument_editing_environment()) {	if (const std::optional<std::string> variable = (false ? argument_editing_environment() : std::nullopt)) {	^negative_analysis_options$
lsp-machine-options-kept	src/lsp/src/compile_commands.cpp	one_of(argument, kSwitches) || machine_option(argument) ||	one_of(argument, kSwitches) || (false && machine_option(argument)) ||	^lsp_compile_commands_test$|^lsp_interfaces_test$
lsp-architecture-kept	src/lsp/src/compile_commands.cpp	({"-target", "-arch", "-mthread-model", "--std"});	({"-target", "-mthread-model", "--std"});	^lsp_compile_commands_test$
lsp-unpassed-frontend-options	src/lsp/src/compile_commands.cpp	if (argument == "-Xclang" || argument.starts_with("-Xarch_")) {	if (false && (argument == "-Xclang" || argument.starts_with("-Xarch_"))) {	^lsp_compile_commands_test$|^lsp_interfaces_test$
lsp-unpassed-response-file	src/lsp/src/compile_commands.cpp	if (argument.starts_with("@")) {	if (false && argument.starts_with("@")) {	^lsp_compile_commands_test$
lsp-unpassed-configuration	src/lsp/src/compile_commands.cpp	if (argument == "--config" || argument.starts_with("--config=") || argument.starts_with("--config-user-dir=") ||	if (false &&	^lsp_compile_commands_test$
lsp-unpassed-driver	src/lsp/src/compile_commands.cpp	if (named != driver && absolute(named, directory) != normal(driver).string()) {	if (false && named != driver && absolute(named, directory) != normal(driver).string()) {	^lsp_compile_commands_test$
lsp-unverifiable-not-verified	compiler/driver/src/buffer_compile.cpp	const bool stop_after_elaboration = request.stop_after_elaboration || !request.unverifiable.empty();	const bool stop_after_elaboration = request.stop_after_elaboration;	^lsp_interfaces_test$
lsp-unverifiable-reported	compiler/driver/src/buffer_compile.cpp	if (!request.unverifiable.empty() && result.has_cppl) {	if (false) {	^lsp_interfaces_test$
lsp-unverifiable-requested	src/lsp/src/server.cpp	compile_commands_.unpassed_option_for(doc.path(), clang_.empty() ? std::string{CPPL_DEFAULT_CLANG} : clang_)	std::optional<std::string>{}	^lsp_interfaces_test$
aggregate-leaf-equations	compiler/obligations/src/aggregates.cpp	supposed.push_back(kernel::Proposition::equality(*type, std::move(projected), kernel::shift(*value, 1)));	(void)value;	^e2e_struct_values$|^negative_struct_values$
aggregate-leaf-order	compiler/obligations/src/aggregates.cpp	kernel::Term projected = kernel::Term::project(domain, static_cast<std::uint32_t>(index), subject);	kernel::Term projected = kernel::Term::project(domain, static_cast<std::uint32_t>(signature.size() - 1 - index), subject);	^negative_struct_values$
struct-group-effect	clang/src/aggregate_effects.cpp	effects.push_back(CallEffect{group.argument, *version, group.type});	(void)effects;	^e2e_struct_values$|^negative_struct_values$
struct-group-rebound-member	clang/src/aggregate_effects.cpp	return path.has_value() ? member_at(std::move(whole), *path) : std::nullopt;	if (!path.has_value()) { return std::nullopt; } std::vector<PlaceStep> swapped = *path; swapped.back().index ^= 1u; return member_at(std::move(whole), swapped);	^negative_struct_values$
struct-group-unsafe-writes	clang/src/aggregate_effects.cpp	const bool written = group.writable || (call.unsafe_callee && !group.constant);	const bool written = group.writable;	^negative_unsafe_reach$
struct-group-writes-reach-aliases	clang/src/aggregate_effects.cpp	written_storage.insert(written_storage.end(), group.leaves.begin(), group.leaves.end());	(void)group.leaves;	^negative_struct_values$
struct-copy-user-code	clang/src/aggregate_values.cpp	if ((copy || move) && clang_CXXMethod_isDefaulted(member) == 0) {	if (false && (copy || move) && clang_CXXMethod_isDefaulted(member) == 0) {	^negative_struct_values$
struct-copy-member-user-code	clang/src/aggregate_values.cpp	if (std::optional<std::string> inner = user_provided_copy(clang_getCursorType(field), copying, depth + 1)) {	if (std::optional<std::string> inner = (false ? user_provided_copy(clang_getCursorType(field), copying, depth + 1) : std::nullopt)) {	^negative_struct_values$
struct-copy-constructor-kind	clang/src/aggregate_values.cpp	if ((!copy && !move) || clang_Cursor_getNumArguments(construction) != 1) {	if (false && ((!copy && !move) || clang_Cursor_getNumArguments(construction) != 1)) {	^negative_struct_values$
unsafe-callee-call-sequenced	clang/src/expressions.cpp	if (auto refused = sequenced_call ? std::nullopt : unsafe_call_refusal(signature, locals, referenced)) {	if (auto refused = std::optional<std::string>{}) {	^negative_unsafe_callees$
unsafe-callee-default-argument-sequenced	clang/src/default_arguments.cpp	{}, std::nullopt, signature.clause, signature.refinements, signature.unsafe_effects};	{}, std::nullopt, signature.clause, signature.refinements, nullptr};	^negative_unsafe_callees$
member-disjoint-symbolic-target	clang/src/places.hpp	if (path[step].kind == PlaceStep::Kind::SymbolicElement ||	if (false ||	^negative_member_storage$
member-disjoint-symbolic-other	clang/src/places.hpp	other.path[step].kind == PlaceStep::Kind::SymbolicElement) {	false) {	^negative_member_storage$
reference-object-leaves-external	clang/src/body_entry.cpp	member.external = true;	member.external = false;	^negative_member_storage$
reference-object-post-state	clang/src/lowering.cpp	} else if (designated.has_value()) {	} else if (false) {	^negative_member_storage$|^negative_refused_twins$
reference-object-refined-whole	clang/src/body_entry.cpp	                lowering.register_refined_object(parameters[index], parameter.type);	                lowering.register_refined_object(parameters[index], Type{});	^(negative_member_storage|negative_refined_references|negative_refined_objects)$
receiver-std-array-refined-element	clang/src/signature.cpp	if (!stated->empty()) {	if (false) {	^negative_member_storage$
nested-effect-unsequenced	clang/src/nested_effects.cpp	sequenced = separated(other.at, write.at) ||	sequenced = separated(other.at, write.at) || true ||	^negative_nested_effects$
nested-effect-postfix-value	clang/src/writes.cpp	return rest(settled, effect_of(statement) == Effect::Postfix	return rest(settled, false && effect_of(statement) == Effect::Postfix	^e2e_nested_effects$
nested-effect-conditional	clang/src/nested_effects.cpp	        if (evaluation == Evaluation::Conditional) {	        if (false) {	^negative_nested_effects$
nested-effect-reach	clang/src/nested_effects.cpp	        if ((reached || pointers_) && !confined(write)) {	        if (false && (reached || pointers_) && !confined(write)) {	^negative_nested_effects$
nested-effect-do-carried	clang/src/loops.cpp	                next.operands.push_back(carried_value(state, index, frame.statement));	                next.operands.push_back(carried_value(locals, index, frame.statement));	^e2e_nested_effects$
nested-effect-switch-state	clang/src/switches.cpp	                             [&](const Locals& state) { return dispatch_switch(header, state, depth + 1, decided); });	                             [&](const Locals&) { return dispatch_switch(header, locals, depth + 1, decided); });	^e2e_nested_effects$
nested-effect-list-capture	clang/src/nested_effects.cpp	for (std::size_t index = product ? 0 : last; index-- > 0;) {	for (std::size_t index = product ? 0 : last * 0; index-- > 0;) {	^(e2e_nested_effects|negative_nested_effects)$
nested-effect-list-read	clang/src/effect_steps.cpp	        if (rest && event.kind == EffectEvent::Kind::Element && !read) {	        if (false) {	^(negative_nested_effects|negative_control_effects_adversarial)$
nested-effect-condition-variable	clang/src/nested_effects.cpp	    if (kind == CXCursor_DeclStmt || kind == CXCursor_VarDecl) {	    if (kind == CXCursor_DeclStmt) {	^e2e_nested_effects$
goto-label-expression	clang/src/control.cpp	                                  clang_isExpression(clang_getCursorKind(parts[0])) == 0)) {	                                  true)) {	^e2e_goto_statements$
goto-label-after-terminator	clang/src/control.cpp	                           clang_getCursorKind((*from.statements)[next.index]) == CXCursor_LabelStmt);	                           false);	^e2e_goto_statements$
braced-return-lowered	clang/src/selections.cpp	        clang_Cursor_isNull(list) == 0 && aggregates::structural(convert_type(clang_getCursorType(list)))) {	        false) {	^e2e_braced_values$
braced-refinement-owed	clang/src/braced_values.cpp	                    std::move(*body), at, leaves[leaf - 1].type);	                    std::move(*body), at, Type{});	^negative_braced_values$
braced-assignment-formed	clang/src/calls.cpp	        if (clang_Cursor_isNull(list) == 0) {	        if (false) {	^e2e_braced_values$
braced-assigned-value	clang/src/aggregate_effects.cpp	            ? std::optional<Expr>(*assigned_value)	            ? std::optional<Expr>(std::nullopt)	^e2e_braced_values$
designated-declaration-order	clang/src/value_initialization.cpp	        if (found == fields.end() || member < next) {	        if (found == fields.end() || member + 1 < next) {	^negative_braced_values$
designated-by-name	clang/src/value_initialization.cpp	        by_member[member] = parts[1];	        by_member[next] = parts[1];	^e2e_braced_values$
designated-left-out-until	clang/src/value_initialization.cpp	        for (std::size_t index = std::min(last, model.representation.components.size()); index > first; --index) {	        for (std::size_t index = std::min(last + 1, model.representation.components.size()); index > first; --index) {	^e2e_braced_values$
designated-element-effects	clang/src/effect_nodes.cpp	        return parts[1];	        return element;	^e2e_braced_values$
braced-scalar-zero	clang/src/expressions.cpp	            zero.node = IntLiteral{0};	            zero.node = IntLiteral{1};	^negative_braced_values$
braced-empty-local	clang/src/declarations.cpp	if (elements.size() > 1)	if (elements.size() != 1)	^e2e_braced_values$
loop-variable-while	clang/src/control.cpp	        const bool declares = parts.size() == 3 && clang_getCursorKind(parts[0]) == CXCursor_VarDecl;	        const bool declares = false && clang_getCursorKind(parts[0]) == CXCursor_VarDecl;	^e2e_loop_variables$
loop-variable-for	clang/src/statements.cpp	            start >= separators[0] && start < separators[1] && clang_getCursorKind(children[index]) == CXCursor_VarDecl;	            start >= separators[0] && start < separators[1] && false;	^e2e_loop_variables$
loop-variable-decided	clang/src/loops.cpp	    } else if (header.range == nullptr && clang_Cursor_isNull(header.variable) == 0) {	    } else if (false) {	^e2e_loop_variables$
loop-variable-writes	clang/src/loops.cpp	        mark_writes(header.variable, locals, written);	        static_cast<void>(written);	^e2e_loop_variables$
loop-variable-clause	clang/src/loops.cpp	    if (clang_Cursor_isNull(header.variable) != 0 ||	    if (true ||	^negative_loop_variables$
nested-effect-ordered-statement	clang/src/nested_effects.cpp	    const bool ordered = ordered_assignment_ && assigns(effect) && operands.size() == 2;	    const bool ordered = false;	^e2e_nested_effects$
nested-effect-ordered-sides	clang/src/nested_effects.cpp	    here_.commas.back().second = 0;	    here_.commas.back().second = 1;	^e2e_nested_effects$
nested-effect-ordered-mode	clang/src/signature.cpp	scope.cxx17_or_later = year >= 2017;	scope.cxx17_or_later = true;	^negative_nested_effects$
reference-cast-read	clang/src/refused_casts.cpp	    return reference ? Written::Reference : written;	    return reference ? Written::Value : written;	^negative_casts$
reference-cast-unread-name	clang/src/refused_casts.cpp	                const Written read = name == names.end() ? Written::Unread : name->second;	                const Written read = name == names.end() ? Written::Value : name->second;	^negative_casts$
reference-cast-qualifier	clang/src/refused_casts.cpp	    const bool dropping = drops_qualifier(source, target);	    const bool dropping = drops_qualifier(source, target) && false;	^negative_casts$
written-type-cast-children	clang/src/cursors.cpp	            return last(1);	            return Operands{0, shown};	^e2e_written_types$|^negative_written_types$
written-type-cast-operand	clang/src/cursors.cpp	std::ranges::find_if(children.rbegin(), children.rend(), is_expression);	std::ranges::find_if(children.rbegin(), children.rend(), [](CXCursor child) { return is_expression(child) && clang_getCursorKind(child) == CXCursor_DeclRefExpr; });	^e2e_written_types$|^negative_written_types$
written-type-name-operands	clang/src/cursors.cpp	? Operands{}	? Operands{0, shown}	^unit_written_operands_test$
written-type-initializer	clang/src/cursors.cpp	return last(clang_Cursor_isNull(clang_Cursor_getVarDeclInitializer(cursor)) != 0 ? 0 : 1);	return last(1);	^unit_resource_program_test$
written-type-constructor-arguments	clang/src/cursors.cpp	? last(static_cast<std::size_t>(arguments))	? Operands{0, shown}	^unit_written_operands_test$
written-type-member-object	clang/src/cursors.cpp	 || begins_with(cursor, children.front()));	 || children.size() < 99);	^e2e_written_types$|^negative_written_types$
written-type-implicit-extent	clang/src/cursors.cpp	(clang_equalRanges(clang_getCursorExtent(cursor), clang_getCursorExtent(inner.front())) == 0 &&	(clang_equalRanges(clang_getCursorExtent(cursor), clang_getCursorExtent(inner.front())) > 1 &&	^negative_written_types$
written-type-rewritten-negation	clang/src/cursors.cpp	if (depth != 0 || negated.size() != 1) {	if (depth == 0 || negated.size() != 1) {	^e2e_three_way$
written-type-zero-value	clang/src/cursors.cpp	zero = clang_EvalResult_getAsUnsigned(evaluated) == 0;	zero = true;	^negative_written_types$
written-type-unexposed-value	clang/src/literals.cpp	if (scalar_type(type) && bridge::value_initialization(cursor)) {	if (scalar_type(type)) {	^negative_written_types$
written-type-typeid-operand	clang/src/base_subobjects.cpp	const bool direct = count > 2 && clang_equalLocations(	const bool direct = count > 2 || clang_equalLocations(	^negative_written_types$
written-type-refinement-indices	clang/src/refinements.cpp	const auto children = written_children_of(owner);	const auto children = children_of(owner);	^e2e_refinement_index_resolution$|^e2e_refinement_types$
written-type-collection-markers	clang/src/collection_types.cpp	bridge::written_children_of(owner)	children_of(owner)	^e2e_integer_domains$|^negative_integer_domains$
written-type-emplaced-index	clang/src/sum_recognition.cpp	bridge::written_children_of(children.front())	children_of(children.front())	^negative_sum_type_operations$|^e2e_sum_type_operations$
ghost-name-in-a-type	clang/src/ghost.cpp	bridge::written_children_of(cursor)	children_of(cursor)	^negative_ghost_state$
law-refusal-reason	compiler/elaboration/src/elaborate.cpp	                       : function->body_rejection.value_or("the specification expression produced no value"));	                       : std::string("the specification expression produced no value"));	^negative_casts$
predicate-refusal-reason	compiler/elaboration/src/elaborate_proofs.cpp	                                       : function->body_rejection.value_or("the predicate produced no value"));	                                       : std::string("the predicate produced no value"));	^negative_casts$
proposition-refusal-reason	compiler/elaboration/src/elaborate_proofs.cpp	                                       : function->body_rejection.value_or("the proposition produced no value"));	                                       : std::string("the proposition produced no value"));	^negative_casts$
goto-forward-only	clang/src/jumps.cpp	        if (position < level->index) {	        if (false) {	^negative_goto_statements$
goto-leaves-loops	clang/src/jumps.cpp	            level = frame.exit;	            level = level->outer;	^e2e_goto_statements$
goto-skipped-declaration	clang/src/jumps.cpp	            if (clang_getCursorKind(list[skipped]) == CXCursor_DeclStmt) {	            if (false) {	^negative_goto_statements$
class-template-members	clang/src/cursors.cpp	if (clang_Cursor_isNull(pattern) != 0 ||	if (clang_Cursor_isNull(pattern) == 0 ||	^negative_refused_twins$
trust-report-only-compiled	compiler/driver/src/driver.cpp	if (result.exit_code != 0) {	if (result.exit_code != 0 && options.command != Command::TrustReport) {	^e2e_cli_commands$
value-init-zero	clang/src/value_initialization.cpp	return scalar_constant(leaf.type, leaf.member_initializer.value_or(0), at);	return scalar_constant(leaf.type, leaf.member_initializer.value_or(1), at);	^negative_member_storage$
value-init-constructor	clang/src/value_initialization.cpp	if (record && (!memberwise_default(canonical) || effectful_base_construction(canonical))) {	if (record && effectful_base_construction(canonical)) {	^negative_member_storage$
value-init-designated	clang/src/value_initialization.cpp	            if (auto refusal = left_out(clang_getCursorType(list), type, written, prefix, member, false, refused,	            if (auto refusal = left_out(clang_getCursorType(list), type, written, prefix, member, true, refused,	^negative_member_storage$
value-init-scalar-braces	clang/src/expressions.cpp	        if (elements.size() != 1) {	        if (elements.size() != 2) {	^negative_member_storage$
std-array-element-not-through-pointer	clang/src/formed_places.cpp	if (access.library_array && !access.symbolic_indices.empty()) {	if (false) {	^negative_member_storage$
selected-element-terms	clang/src/storage_reads.cpp	return lhs.size() == rhs.size() && std::equal(lhs.begin(), lhs.end(), rhs.begin(), same_term);	return lhs.size() == rhs.size();	^negative_selected_elements$
selected-element-each-bound	clang/src/lowering.cpp	for (std::size_t step = std::min(entry.index_value.size(), entry.extent.size()); step > 0; --step) {	for (std::size_t step = std::min(entry.index_value.size(), entry.extent.size()); step > 1; --step) {	^negative_selected_elements$
selected-element-refined-pointee	clang/src/refined_pointees.cpp	if (!object || !object->has_value()) {	if (true) {	^negative_selected_elements$
selected-element-first-object	clang/src/aliasing.cpp	if (member != (other.path.front().kind == PlaceStep::Kind::Field)) {	if (false && member != (other.path.front().kind == PlaceStep::Kind::Field)) {	^negative_selected_elements$
element-value-selected-position	clang/src/storage_reads.cpp	either.node = Conditional{{selects(element, position, at), std::move(value), std::move(*selected)}};	either.node = Conditional{{boolean_literal(true, at), std::move(value), std::move(*selected)}};	^negative_element_values$
element-value-written-term	clang/src/storage_reads.cpp	here = equal(lhs, rhs);	here = boolean_literal(true, at);	^negative_element_values$
element-value-written-constant	clang/src/storage_reads.cpp	return equal(index, std::move(literal));	return boolean_literal(false, at);	^negative_element_values$
array-element-update-type	clang/src/writes.cpp	const CXType updated_type = clang_getCanonicalType(clang_getCursorType(updated));	const CXType updated_type = clang_getCanonicalType(clang_getCursorType(clang_getCursorReferenced(updated)));	^e2e_compound_integer_types$
update-bit-field-promoted-by-width	clang/src/conversions.cpp	const std::uint16_t bits = place.kind == TypeKind::Bool ? 1 : narrow ? place.bit_width : place.width;	const std::uint16_t bits = place.kind == TypeKind::Bool ? 1 : place.width;	^negative_compound_integer_types$
proof-cache-recall-checked	compiler/automation/src/evidence.cpp	const bool holds = recallable(recalled->strategy) && check_recalled(context, goal, *recalled);	const bool holds = recallable(recalled->strategy) && (true || check_recalled(context, goal, *recalled));	^unit_proof_cache_test$|^e2e_proof_cache$
proof-cache-recall-strategy	compiler/automation/src/evidence.cpp	const bool holds = recallable(recalled->strategy) && 	const bool holds = true && 	^unit_proof_cache_test$
proof-cache-entry-rewritten	compiler/artifact/src/proof_cache.cpp	!key || evidence->id != key->to_hex() ||	!key ||	^unit_proof_cache_test$|^e2e_proof_cache$
proof-cache-directory-existing	compiler/driver/src/proof_cache_io.cpp	used_ += bytes;	used_ += 0;	^e2e_proof_cache$
proof-cache-directory-limit	compiler/driver/src/proof_cache_io.cpp	text.size() > limit_ - retained ||	false ||	^e2e_proof_cache$
proof-cache-directory-replace	compiler/driver/src/proof_cache_io.cpp	const auto retained = used_ - old;	const auto retained = used_;	^e2e_proof_cache$
proof-cache-memory-size	compiler/driver/src/proof_cache_io.cpp	limit_ == 0 ? artifact::kMaxEvidenceBytes : limit_	artifact::kMaxEvidenceBytes	^e2e_proof_cache$
proof-cache-write-limit	compiler/artifact/src/portable.cpp	writer.limit = std::min(limit, kMaxEvidenceBytes);	writer.limit = std::max(limit, kMaxEvidenceBytes);	^unit_proof_cache_test$
proof-cache-memory-evict	compiler/driver/src/proof_cache_io.cpp	used_ > limit_ - entry.text.size() ||	false ||	^e2e_proof_cache$
proof-cache-entry-origin	compiler/artifact/src/proof_cache.cpp	evidence->origin != kSearchOrigin ||	false ||	^unit_proof_cache_test$
proof-cache-entry-subject	compiler/artifact/src/proof_cache.cpp	!evidence->subject.empty() ||	false ||	^unit_proof_cache_test$
proof-cache-entry-premises	compiler/artifact/src/proof_cache.cpp	!evidence->premises.empty()) {	false) {	^unit_proof_cache_test$
three-way-zero-first-swap	clang/src/three_way.cpp	: ThreeWayTest{*op, operands->second, operands->first};	: ThreeWayTest{*op, operands->first, operands->second};	^e2e_three_way$|^negative_three_way$
three-way-relation-table	clang/src/three_way.cpp	{"operator<=", BinaryOp::LessEqual},	{"operator<=", BinaryOp::Less},	^e2e_three_way$|^negative_three_way$
three-way-named-table	clang/src/three_way.cpp	{"is_gteq", BinaryOp::GreaterEqual},	{"is_gteq", BinaryOp::Greater},	^e2e_three_way$|^negative_three_way$
three-way-literal-zero	clang/src/three_way.cpp	if (!literal_zero(first_ordering ? second : first)) {	if (false && !literal_zero(first_ordering ? second : first)) {	^negative_three_way$
three-way-orderings-pair	clang/src/three_way.cpp	if (first_ordering && second_ordering) {	if (false) {	^negative_three_way$
three-way-operand-integral	clang/src/three_way.cpp	if (!floating && !integral(convert_type(clang_getCursorType(operand)))) {	if (!floating && false) {	^negative_three_way$
binding-copy-is-alias	clang/src/decompositions.cpp	return Decomposed{reference && !is_prvalue(clang_Cursor_getVarDeclInitializer(decomposition)), type,	return Decomposed{!is_prvalue(clang_Cursor_getVarDeclInitializer(decomposition)), type,	^e2e_structured_bindings$|^negative_structured_bindings$
binding-member-order	clang/src/decompositions.cpp	steps.push_back(PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(index)});	steps.push_back(PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(count - 1 - index)});	^e2e_structured_bindings$|^negative_structured_bindings$
binding-element-order	clang/src/decompositions.cpp	steps.push_back(PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(index), 0});	steps.push_back(PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(count - 1 - index), 0});	^e2e_structured_bindings$|^negative_structured_bindings$
binding-tuple-size	clang/src/decompositions.cpp	if (specializes_tuple_size(decomposition)) {	if (false && specializes_tuple_size(decomposition)) {	^negative_structured_bindings$
binding-library-class	clang/src/decompositions.cpp	if (declared_in_std(record) || clang_Location_isInSystemHeader(clang_getCursorLocation(record)) != 0) {	if (false) {	^negative_structured_bindings$
binding-bit-field-widened	clang/src/expressions.cpp	return widened_bit_field(read_place(locals, *local, cursor), cursor, signature.refinements);	return read_place(locals, *local, cursor);	^e2e_bit_field_bindings$
binding-bit-field-member	clang/src/bit_fields.cpp	field = bound_member(clang_getCursorReferenced(stripped));	(void)stripped;	^(e2e|negative)_bit_field_bindings$
binding-bit-field-unmodeled	clang/src/decompositions.cpp	member ? unmodeled_bit_field_member(*member, signature.refinements) : std::nullopt	member.has_value() ? std::optional<std::string>{} : std::nullopt	^negative_bit_field_bindings$
binding-unsequenced	clang/src/decompositions.cpp	if (std::ranges::none_of(operands, [](CXCursor operand) { return writes_anything(operand, 0); })) {	if (true) {	^negative_structured_bindings$
binding-call-may-write	clang/src/decompositions.cpp	            return call_may_write(cursor);	            return false && call_may_write(cursor);	^negative_structured_bindings$
binding-written-storage	clang/src/write_scan.cpp	return find_local(locals, bound->declaration, bound->path);	return find_local(locals, bound->declaration, {PlaceStep{PlaceStep::Kind::Field, 0}});	^e2e_structured_bindings$
binding-parameter-followed	clang/src/body_entry.cpp	if (is_decomposition(child)) {	if (false) {	^e2e_structured_bindings$
refined-object-boundary	clang/src/control.cpp	if (!pending->empty()) {	if (false && !pending->empty()) {	^negative_refined_objects$
refined-object-initialization	clang/src/declarations.cpp	        return owing_objects(declaring, declaration, rest);	        return rest(declaring);	^negative_refined_objects$
refined-object-assignment	clang/src/writes.cpp	        return owing_in_turn(state, assigned, statement,	        return [&](const Branch& owed) { return owed(assigned); }(	^negative_refined_objects$
refined-object-update	clang/src/writes.cpp	        return owing_objects(updated, statement,	        return [&](const Branch& owed) { return owed(updated); }(	^negative_refined_objects$
refined-object-head-settled	clang/src/loops.cpp	            frame.head[index].refinement_owed = frame.head[index].version;	            frame.head[index].refinement_owed = std::nullopt;	^e2e_refined_objects$
refined-object-whole-refinements	clang/src/declarations.cpp	        object.refinements = std::move(*resolved);	        object.refinements.clear();	^negative_refined_objects$
refined-object-indeterminate	clang/src/declarations.cpp	        if (refines_an_object(object) && std::ranges::any_of(leaves, &AggregateLeaf::indeterminate)) {	        if (false && refines_an_object(object) && std::ranges::any_of(leaves, &AggregateLeaf::indeterminate)) {	^negative_refined_objects$
refined-object-levels	clang/src/refined_objects.cpp	if (!level->refinements.empty() && !owed_there) {	if (!level->refinements.empty() && !owed_there && prefix.empty()) {	^negative_refined_objects$
refined-object-call-before-write	clang/src/writes.cpp	if (invalidated.empty() && (!call || call->effects.empty())) {	if (invalidated.empty() || !call) {	^negative_refined_objects$|^(e2e|negative)_sequenced_calls$
refined-object-call-discarded	clang/src/effect_steps.cpp	    auto rest = owing_objects(	    auto rest = [](const Locals& before, CXCursor, const Branch& next) { return next(before); }(	^negative_refined_objects$
refined-object-call-returned	clang/src/selections.cpp	        std::optional<Expr> body = owing_objects(state, statement, [&](const Locals& owed) -> std::optional<Expr> {	        std::optional<Expr> body = [&](const Branch& go) { return go(state); }([&](const Locals& owed) -> std::optional<Expr> {	^negative_refined_objects$
refined-object-call-whole	clang/src/aggregate_effects.cpp	    std::optional<Expr> lowered = body.owing_objects(state, statement, [&](const Locals& owed) {	    std::optional<Expr> lowered = [&](const Rest& go) { return go(state); }([&](const Locals& owed) {	^negative_refined_objects$
refined-object-receiver	clang/src/body_entry.cpp	lowering.register_refined_object(signature.receiver->record, std::move(*object));	static_cast<void>(object);	^negative_refined_objects$
refined-object-member-completed	clang/src/construction_steps.cpp	return completes ? owing_objects(written, initialization.at, rest) : rest(written);	return false && completes ? owing_objects(written, initialization.at, rest) : rest(written);	^negative_refined_objects$
refined-object-default-member	clang/src/construction_steps.cpp	if (std::optional<std::string> refused = default_initialized_member(plan, locals)) {	if (std::optional<std::string> refused = std::optional<std::string>{}) {	^negative_refined_objects$
refined-object-entry-premise	compiler/obligations/src/contracts_build.cpp	if (!function.constructed.has_value()) {	if (false) {	^e2e_refined_objects$
refined-object-exit-premise	compiler/obligations/src/contracts_build.cpp	plan.postcondition = conjoined(plan.postcondition, plan.postcondition_applications, std::move(*left));	static_cast<void>(left);	^e2e_refined_objects$
refined-object-premise-leaves	compiler/obligations/src/contracts_build.cpp	path.push_back(static_cast<std::uint32_t>(index));	path.push_back(static_cast<std::uint32_t>(aggregate->operands.size() - 1 - index));	^e2e_refined_objects$
refined-object-override	compiler/obligations/src/contracts_overrides.cpp	index < plan.preconditions.size(); ++index	index < plan.preconditions.size() && function.object_premises.empty(); ++index	^negative_refined_objects$
refined-object-premises	clang/src/bridge.cpp	function.object_premises = std::move(*premises);	static_cast<void>(premises);	^(e2e|negative)_refined_objects$
constructor-member-list-left-out	clang/src/constructions.cpp	                        step.constant = inner.member_initializer.value_or(0);	                        step.constant = std::int64_t{0};	^e2e_constructors$
constructor-member-copy	clang/src/constructors.cpp	clang_Cursor_isNull(aggregates::braced_list(member.value)) != 0 &&	false &&	^negative_constructors$
constructor-parameter-writes	clang/src/constructors.cpp	if (source::may_write(passing)) {	if (false) {	^negative_constructors$
constructor-transfer-fresh	clang/src/constructors.cpp	clang_Cursor_getNumArguments(owner) == 1)	clang_Cursor_getNumArguments(owner) == 2)	^scenario_classes_copies_and_moves$
constructor-transfer-const	clang/src/constructors.cpp	(clang_isConstQualifiedType(bound) != 0) == move ||	false ||	^negative_constructors$
constructor-transfer-initialized	clang/src/constructed_objects.cpp	leaf.external || !leaf.assigned || leaf.captured	leaf.external || leaf.captured	^negative_constructors$
constructor-transfer-confined	clang/src/constructed_objects.cpp	escaped.contains(clang_hashCursor(source)) ||	false ||	^negative_constructors$
constructor-transfer-effect	clang/src/constructed_objects.cpp	group->writable = true;	group->writable = false;	^(e2e_constructors|negative_constructors)$
constructor-transfer-slot	clang/src/constructed_objects.cpp	group->argument = static_cast<std::uint32_t>(receiver->leaves.size());	group->argument = 0;	^scenario_classes_copies_and_moves$
union-active-slot	clang/src/aggregate_values.cpp	return find_local(state, state[selected->root].declaration, {PlaceStep{PlaceStep::Kind::Field, selected->index}});	return state.size() > 1 ? std::optional{state.size() - 1} : std::nullopt;	^negative_member_storage$
union-replaces-member	clang/src/aggregate_values.cpp	state[i] = std::move(leaf);	state.push_back(std::move(leaf));	^e2e_member_storage$
union-bit-field	clang/src/aggregate_values.cpp	if (clang_getCursorKind(member) != CXCursor_FieldDecl || clang_Cursor_isBitField(member) ||	if (clang_getCursorKind(member) != CXCursor_FieldDecl ||	^negative_member_storage$
union-isolated-body	clang/src/aggregate_values.cpp	if (!straight_union_body(function, root.declaration))	if (false && !straight_union_body(function, root.declaration))	^negative_member_storage$
union-value-parameters	clang/src/aggregate_values.cpp	if (clang_equalCursors(parameter, object))	if (true || clang_equalCursors(parameter, object))	^negative_member_storage$
scalar-address-copy	clang/src/scalar_lifetimes.cpp	copy ? bridge::local_scalar_target(locals, *source) : bridge::find_binding(locals, *source)	copy ? std::nullopt : bridge::find_binding(locals, *source)	^e2e_reference_results$
scalar-address-origin	clang/src/scalar_lifetimes.cpp	.referent = root,	.referent = std::size_t{0},	^e2e_reference_results$
scalar-address-volatile	clang/src/scalar_lifetimes.cpp	pointer.kind != CXType_Pointer || clang_isVolatileQualifiedType(pointer)	pointer.kind != CXType_Pointer	^negative_verified_storage$
scalar-address-rebinding	clang/src/scalar_lifetimes.cpp	if (parts.size() != 2 || !scalar(parts.front()) || !scalar(parts.back()))	if (parts.size() != 2)	^negative_verified_storage$
scalar-address-scope	clang/src/scalar_lifetimes.cpp	if (!confined_block(parts, depth + 1, budget, found))	if (true || !confined_block(parts, depth + 1, budget, found))	^e2e_reference_results$
return-reference-identity	clang/src/call_objects.cpp	clang_equalCursors(clang_getCursorReferenced(value), parameter);	true;	^negative_reference_results$
return-reference-type	clang/src/call_objects.cpp	!clang_equalTypes(result, clang_getCanonicalType(clang_getCursorType(parameter))))	false)	^negative_reference_results$
return-reference-local	clang/src/call_objects.cpp	clang_getCursorLinkage(callee) != CXLinkage_Internal || !returns_const_parameter(definition) ||	!returns_const_parameter(definition) ||	^negative_reference_results$
return-reference-value	clang/src/call_objects.cpp	!clang_equalTypes(clang_getUnqualifiedType(type), clang_getUnqualifiedType(clang_getPointeeType(result))))	false)	^negative_reference_results$
return-reference-slot	clang/src/call_objects.cpp	if (!slot || !locals[*slot].assigned || locals[*slot].external || locals[*slot].is_deref() ||	if (!slot || locals[*slot].external || locals[*slot].is_deref() ||	^negative_reference_results$
return-reference-follow	clang/src/call_objects.cpp	return slot;	return std::nullopt;	^e2e_reference_results$
return-reference-template	clang/src/bridge.cpp	const bool executable = std::ranges::contains(request.selection.verified_offsets, function.analysis_offset);	const bool executable = std::ranges::contains(request.selection.verified_offsets, physical_offset(cursor));	^e2e_verified_templates$
array-address-formation	clang/src/scalar_lifetimes.cpp	from->index > *extent	from->index >= *extent	^e2e_reference_results$
array-address-step	clang/src/scalar_lifetimes.cpp	base->index + step->index	step->index	^e2e_reference_results$
array-address-wrap	clang/src/scalar_lifetimes.cpp	if (!step || step->index > kMaxTrackedLeaves)	if (!step)	^negative_verified_storage$
array-address-provenance	clang/src/scalar_lifetimes.cpp	if (!same)	if (false && !same)	^negative_verified_storage$
array-address-distance	clang/src/scalar_lifetimes.cpp	static_cast<std::int64_t>(a->index) - static_cast<std::int64_t>(b->index)	static_cast<std::int64_t>(b->index) - static_cast<std::int64_t>(a->index)	^e2e_reference_results$
array-address-origin	clang/src/scalar_lifetimes.cpp	const bool same = clang_equalCursors(a->declaration, b->declaration);	const bool same = true;	^negative_verified_storage$
record-field-preserve	clang/src/aliasing.cpp	return target.external && other.external && !separate_record_fields(target, other) &&	return target.external && other.external &&	^e2e_entry_values$
record-field-same	clang/src/aliasing.cpp	if (!direct(left) || !direct(right) || !left.diverges_from(right))	if (!direct(left) || !direct(right))	^negative_entry_values$
record-field-scalar	clang/src/aliasing.cpp	return target.external && other.external && !separate_record_fields(target, other) &&	return target.external && other.external && target.path.size() == other.path.size() && !separate_record_fields(target, other) &&	^negative_entry_values$
record-field-loop	clang/src/write_scan.cpp	if (separate_record_fields(place, candidate))	if (false && separate_record_fields(place, candidate))	^e2e_entry_values$
record-field-loop-same	clang/src/write_scan.cpp	if (separate_record_fields(place, candidate))	if (separate_record_fields(place, candidate) || (!place.path.empty() && place.path == candidate.path))	^negative_entry_values$
transport-scalar-size	compiler/artifact/src/evidence_scalar.cpp	if (const auto* length = transported_length(n, context))	if (const auto* length = transported_length(n, context); false && length)	^e2e_math_schemas$
transport-witness-size	compiler/artifact/src/evidence_scalar.cpp	if (const auto* length = transported_length(n, extended))	if (const auto* length = transported_length(n, extended); false && length)	^e2e_math_schemas$
transport-scalar-target	compiler/artifact/src/evidence_scalar.cpp	return &transport.parts[1];	return &transport.parts[0];	^e2e_math_schemas$
constructor-parameter-byte	clang/src/constructors.cpp	clang_Type_getSizeOf(designated) > 1 &&	clang_Type_getSizeOf(designated) > 0 &&	^negative_constructors$
constructor-parameter-unsafe	clang/src/constructed_objects.cpp	if (writes_read_only_parameter(unsafe_effects, constructor)) {	if (false) {	^negative_constructors$
conditional-member-chosen	clang/src/aggregate_values.cpp	member_at(std::move(choice.operands[1]), path);	member_at(choice.operands[2], path);	^negative_constructors$
operator-call-object-first	clang/src/call_objects.cpp	const bool object_first = operator_form(call, callee) || static_operator_form(call, callee);	const bool object_first = (false && operator_form(call, callee)) || static_operator_form(call, callee);	^(e2e|negative)_operator_calls$
operator-call-argument-count	clang/src/call_objects.cpp	return operator_form(call, callee) || static_operator_form(call, callee) ? count - 1 : count;	return (false && operator_form(call, callee)) || static_operator_form(call, callee) ? count - 1 : count;	^(e2e|negative)_operator_calls$
operator-call-form	clang/src/call_objects.cpp	return !children.empty() && (clang_getCursorKind(children.front()) != CXCursor_MemberRefExpr ||	return false && !children.empty() && (clang_getCursorKind(children.front()) != CXCursor_MemberRefExpr ||	^(e2e|negative)_operator_calls$
operator-call-subscript-and-call-only	clang/src/call_objects.cpp	if (spelled != "operator[]" && spelled != "operator()") {	if (false) {	^(e2e|negative)_operator_calls$
operator-call-library-type	clang/src/call_objects.cpp	if (library_record(record)) {	if (false && library_record(record)) {	^(e2e|negative)_operator_calls$
operator-call-lambda	clang/src/call_objects.cpp	if (closure_record(record)) {	if (false && closure_record(record)) {	^(e2e|negative)_operator_calls$
operator-call-record-arguments	clang/src/call_objects.cpp	if (binary_record_call(call, callee, record, spelled))	if (false && binary_record_call(call, callee, record, spelled))	^e2e_operator_calls$
operator-step-member	clang/src/call_objects.cpp	if (step_operator(call, callee, spelled))	if (false && step_operator(call, callee, spelled))	^e2e_operator_calls$
operator-step-prefix	clang/src/call_objects.cpp	if (clang_Cursor_getNumArguments(callee) == 0)	if (false && clang_Cursor_getNumArguments(callee) == 0)	^e2e_operator_calls$
operator-step-zero	clang/src/call_objects.cpp	constant_index_of(argument) == 0;	constant_index_of(argument) == 1;	^e2e_operator_calls$
operator-step-decrement	clang/src/call_objects.cpp	name != "operator++" && name != "operator--"	name != "operator++"	^e2e_operator_calls$
receiver-call-order	clang/src/receiver_steps.cpp	std::ranges::reverse(chain.calls);	(void)chain.calls.size();	^e2e_operator_calls$
receiver-execute-all	clang/src/receiver_steps.cpp	return self(self, index + 1, after);	return self(self, calls.size(), after);	^e2e_operator_calls$
receiver-resolved-field	clang/src/receiver_steps.cpp	PlaceStep::Kind::Field, *field	PlaceStep::Kind::Field, 0u	^e2e_operator_calls$
receiver-early-return	clang/src/receiver_steps.cpp	!std::ranges::all_of(body, direct_update)	(false && !std::ranges::all_of(body, direct_update))	^negative_operator_calls$
receiver-verified-definition	clang/src/receiver_steps.cpp	!std::ranges::contains(*signature.verified, physical_offset(definition))	false	^negative_operator_calls$
receiver-identity	clang/src/receiver_steps.cpp	operand.size() == 1	operand.size() == 2	^e2e_operator_calls$
operator-call-constant-receiver	clang/src/calls.cpp	if (!unsafe_callee && callee_receiver->constant &&	if (false && !unsafe_callee && callee_receiver->constant &&	^scenario_classes_methods$
operator-call-returned-member	compiler/obligations/src/walks.cpp	collect_calls(subject, contracts, calls);	(void)subject;	^scenario_classes_operators$
operator-call-readonly-alias	clang/src/calls.cpp	callee_receiver->writes() && !reads_receiver_only(callee)	callee_receiver->writes()	^e2e_operator_calls$
operator-call-mutable-result	clang/src/calls.cpp	auto result = evaluate(subject, state, invalidated);	auto scratch = state; auto result = evaluate(subject, scratch, invalidated);	^negative_operator_calls$
operator-call-reference-result	clang/src/expressions.cpp	(!retained && clang_getCanonicalType(returned).kind == CXType_LValueReference) ||	false && (!retained && clang_getCanonicalType(returned).kind == CXType_LValueReference) &&	^(e2e|negative)_operator_calls$
operator-call-conversion-member	clang/src/expressions.cpp	clang_getCursorKind(referenced) == CXCursor_ConversionFunction;	false;	^(e2e|negative)_operator_calls$
operator-call-conversion-object	clang/src/signature.cpp	return (kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction) &&	return (kind == CXCursor_CXXMethod) &&	^(e2e|negative)_operator_calls$
operator-call-conversion-effects	clang/src/calls.cpp	if (has_implicit_object(callee)) {	if (clang_getCursorKind(callee) == CXCursor_CXXMethod && clang_CXXMethod_isStatic(callee) == 0) {	^(e2e|negative)_operator_calls$
operator-call-conversion-write-scan	clang/src/write_scan.cpp	if (has_implicit_object(callee)) {	if (clang_getCursorKind(callee) == CXCursor_CXXMethod && clang_CXXMethod_isStatic(callee) == 0) {	^(e2e|negative)_operator_calls$
operator-call-conversion-scalar-only	clang/src/signature.cpp	if ((kind < CXType_Bool || kind > CXType_Int128) && kind != CXType_Enum) {	if (false && (kind < CXType_Bool || kind > CXType_Int128) && kind != CXType_Enum) {	^(e2e|negative)_operator_calls$
operator-call-conversion-virtual	clang/src/signature.cpp	if (clang_CXXMethod_isVirtual(function) != 0) {	if (false) {	^(e2e|negative)_operator_calls$
operator-call-conversion-modifier	compiler/frontend/src/recognizer_declarators.cpp	(tokens[cursor].is_identifier("operator") && conversion_function(tokens, cursor))) {	false) {	^(e2e|negative)_operator_calls$
operator-call-static-refused	clang/src/call_objects.cpp	if (clang_getCursorKind(callee) == CXCursor_CXXMethod && clang_CXXMethod_isStatic(callee) != 0) {	if (false) {	^negative_(operator_calls|member_forms)$
law-proposition-effect-refused	compiler/elaboration/src/elaborate.cpp	if (function != nullptr && function->written_effect.has_value()) {	if (false) {	^negative_specification_admissibility$
proof-proposition-effect-refused	clang/src/formal.cpp	if (std::optional<std::string> effect = specification_effect(child)) {	if (std::optional<std::string> effect = std::optional<std::string>{}) {	^negative_specification_admissibility$
proof-proposition-effect-named	compiler/elaboration/src/elaborate_proofs.cpp	if (function != nullptr && function->written_effect.has_value()) {	if (false) {	^negative_specification_admissibility$
ground-instances-hook	compiler/automation/src/arithmetic.cpp	if (auto instanced = by_ground_instances(goal)) {	if (auto instanced = std::optional<k::ProofTerm>{}) {	^e2e_integer_domains$
nonlinear-hook	compiler/automation/src/arithmetic.cpp	if (auto products = rewriting_ ? std::nullopt : by_product_order(goal)) {	if (auto products = std::optional<k::ProofTerm>{}) {	^(e2e_nonlinear_arithmetic|unit_nonlinear_arithmetic_test)$
nonlinear-square-split	compiler/automation/src/nonlinear.cpp	if (u == v && first->low < 0 && first->high > 0) {	if (false) {	^(e2e_nonlinear_arithmetic|unit_nonlinear_arithmetic_test)$
negative-common-factor	compiler/automation/src/nonlinear.cpp	if (factor->low < 0) {	if (false) {	^e2e_nonlinear_arithmetic$
quotient-goal-literals	compiler/automation/src/quotients.cpp	goal_uses.collect_literals = true;	goal_uses.collect_literals = false;	^e2e_nonlinear_arithmetic$
nonlinear-defined	compiler/automation/src/nonlinear.cpp	return leaf.defined(goal);	return std::nullopt;	^(e2e_nonlinear_arithmetic|unit_nonlinear_arithmetic_test)$
nonlinear-ordering	compiler/automation/src/nonlinear.cpp	leaf.order(products);	static_cast<void>(products);	^e2e_nonlinear_arithmetic$
nonlinear-degree	compiler/automation/src/nonlinear.cpp	constexpr std::size_t kMaxDegree = 4;	constexpr std::size_t kMaxDegree = 2;	^e2e_nonlinear_arithmetic$
boolean-case-split-hook	compiler/automation/src/arithmetic.cpp	auto split = boolean_case_split(goal, search, boolean_budget_);	std::optional<k::ProofTerm> split = std::nullopt;	^(e2e_bool_call_conditions|unit_arithmetic_test|negative_integer_domains_adversarial)$
boolean-case-restated	compiler/automation/src/boolean_cases.cpp	if (auto restated = by_restated_premise(goal, search, budget, available)) {	if (auto restated = false ? by_restated_premise(goal, search, budget, available) : std::nullopt) {	^(e2e_bool_call_conditions|unit_arithmetic_test)$
boolean-case-restated-value	compiler/automation/src/boolean_cases.cpp	const k::Term value = k::Term::literal(k::kBoolean, *holds ? 1 : 0);	const k::Term value = k::Term::literal(k::kBoolean, *holds ? 0 : 1);	^(e2e_bool_call_conditions|unit_arithmetic_test)$
boolean-case-premised	compiler/automation/src/boolean_cases.cpp	if (auto premised = premised_comparison(entry.proposition);	if (auto premised = false ? premised_comparison(entry.proposition) : std::nullopt;	^(e2e_bool_call_conditions|unit_arithmetic_test|negative_integer_domains_adversarial)$
boolean-case-restated-goal	compiler/automation/src/boolean_cases.cpp	if (auto restated = by_restated_goal(goal, search, budget, available)) {	if (auto restated = false ? by_restated_goal(goal, search, budget, available) : std::nullopt) {	^(e2e_bool_integers|unit_arithmetic_test)$
boolean-case-restated-goal-value	compiler/automation/src/boolean_cases.cpp	const k::Term outcome = k::Term::literal(k::kBoolean, *holds ? 1 : 0);	const k::Term outcome = k::Term::literal(k::kBoolean, *holds ? 0 : 1);	^(e2e_bool_integers|unit_arithmetic_test)$
braced-cast-beneath-temporary	clang/src/aggregate_values.cpp	            const CXCursor list = strip_parens(child);	            const CXCursor list = child;	^e2e_destructors$
operator-call-static-object-first	clang/src/call_objects.cpp	const bool object_first = operator_form(call, callee) || static_operator_form(call, callee);	const bool object_first = operator_form(call, callee);	^(e2e|negative)_member_forms$
operator-call-static-argument-count	clang/src/call_objects.cpp	return operator_form(call, callee) || static_operator_form(call, callee) ? count - 1 : count;	return operator_form(call, callee) ? count - 1 : count;	^(e2e|negative)_member_forms$
operator-call-static-variadic	clang/src/call_objects.cpp	} else if (clang_Cursor_isVariadic(callee) != 0 && !names_callee(call, callee) &&	} else if (false && clang_Cursor_isVariadic(callee) != 0 && !names_callee(call, callee) &&	^negative_operator_calls$
operator-call-static-lambda	clang/src/call_objects.cpp	if (!static_operator_form(call, callee)) {	if (true) {	^negative_operator_calls$
member-static-object-evaluated	clang/src/call_objects.cpp	if (object.has_value() && !inert_object(*object)) {	if (false && object.has_value() && !inert_object(*object)) {	^negative_(operator_calls|member_forms)$
member-static-object-member-access	clang/src/call_objects.cpp	if (clang_getCursorKind(named) == CXCursor_MemberRefExpr) {	if (false) {	^negative_member_forms$
member-static-object-thread-local	clang/src/call_objects.cpp	clang_getCursorTLSKind(declaration) == CXTLS_None);	true);	^negative_member_forms$
member-explicit-object	clang/src/signature.cpp	const bool explicit_object = count > 0 && clang_getTokenKind(tokens[0]) == CXToken_Keyword &&	const bool explicit_object = false && count > 0 && clang_getTokenKind(tokens[0]) == CXToken_Keyword &&	^(e2e|negative)_member_forms$
member-explicit-object-probe	compiler/frontend/src/projection_declarations.cpp	implicit_object = verified.member && !verified.static_member && verified.explicit_object.length == 0;	implicit_object = verified.member && !verified.static_member;	^(e2e|negative)_member_forms$
member-explicit-object-deduced	compiler/frontend/src/recognizer_state.hpp	if (!verified.explicit_specialization && !placeholders.empty()) {	if (!explicit_object && !verified.explicit_specialization && !placeholders.empty()) {	^unit_recognizer_test$|^negative_member_forms$
member-specifier-result-type	compiler/frontend/src/projection_declarations.cpp	keep(source::ByteSpan{from, specifier.offset - from});	keep(source::ByteSpan{from, specifier.end() - from});	^e2e_member_forms$
member-specifier-pure-after	compiler/frontend/src/recognizer_functions.cpp	if (is_specifier(tokens, cursor, "pure") && specifier_introduces_declaration(tokens, cursor)) {	if (false) {	^unit_recognizer_test$|^negative_member_forms$
member-specifier-unsafe-after	compiler/frontend/src/recognizer_functions.cpp	if (is_specifier(tokens, cursor, "unsafe") && specifier_introduces_declaration(tokens, cursor)) {	if (false) {	^unit_recognizer_test$|^negative_member_forms$
member-specifier-deduced-return	compiler/frontend/src/recognizer_state.hpp	verified.deduced_result = word;	verified.deduced_result = {};	^negative_member_forms$
unsafe-rebind-static-operator	clang/src/unsafe.cpp	const int skipped = as_operator || static_operator_form(root, callee) ? 1 : 0;	const int skipped = as_operator ? 1 : 0;	^negative_member_forms$
member-trailing-return-result	compiler/frontend/src/projection_declarations.cpp	if (verified.trailing_return.length != 0) {	if (false) {	^e2e_member_forms$
member-trailing-return-qualified	compiler/frontend/src/recognizer_functions.cpp	} else if (tokens[cursor].is_punctuator("->")) {	} else if (false) {	^unit_recognizer_test$|^e2e_member_forms$
brace-elision-direct	clang/src/value_initialization.cpp	clang_getCursorKind(element) == CXCursor_InitListExpr ||	true ||	^e2e_brace_elision$
brace-elision-left-out	clang/src/value_initialization.cpp	    return left_out(object, type, written, prefix, member, false, refused, leaves);	    return std::nullopt;	^(e2e_brace_elision|e2e_member_storage)$
brace-elision-constructor-refused	clang/src/value_initialization.cpp	        if (inner.kind == CXType_Record && (declares_constructor(inner) || !bridge::decomposed_bases(inner).empty())) {	        if (false) {	^negative_brace_elision$
destruction-labelled-declaration	clang/src/destructions.cpp	    for (unsigned depth = 0; depth < kMaxExpressionDepth && clang_getCursorKind(statement) == CXCursor_LabelStmt;	    for (unsigned depth = 0; depth < kMaxExpressionDepth && clang_getCursorKind(statement) == CXCursor_InvalidCode;	^(e2e_destructors|negative_destructors)$
pack-probe-expansion	compiler/frontend/src/template_headers.cpp	arguments += pack ? "..." : "";	arguments += "";	^e2e_fold_expressions$
pack-argument-elements	clang/src/collect.cpp	argument.spelling = (**printed)[position];	argument.spelling = std::to_string(index);	^e2e_fold_expressions$
fold-empty-comma	clang/src/statements.cpp	const bool ellipsis = count == 1 && take(clang_getTokenSpelling(unit, tokens[0])) == "...";	const bool ellipsis = false;	^e2e_fold_expressions$
fold-if-condition	clang/src/control.cpp	(inside == 1 && within_fold(start_of(parts[0]), *head));	false;	^e2e_fold_expressions$
fold-sizeof-pack	clang/src/expressions.cpp	if (kind == CXCursor_UnaryExpr || kind == CXCursor_RequiresExpr || kind == CXCursor_SizeOfPackExpr) {	if (kind == CXCursor_UnaryExpr || kind == CXCursor_RequiresExpr || false) {	^e2e_fold_expressions$
fold-parenthesized-statement	clang/src/control.cpp	return lower_statement_form(inner.front(), next, locals, depth + 1);	static_cast<void>(inner.front());	^e2e_fold_expressions$
pack-element-name	clang/src/cursors.cpp	return spelling + "...[" + std::to_string(*position) + "]";	return spelling;	^negative_fold_expressions$
braced-argument-formed	clang/src/nested_calls.cpp	                events.push_back(EffectEvent{EffectEvent::Kind::Braced, list, passed});	                static_cast<void>(list);	^e2e_braced_arguments$
braced-argument-every-path	clang/src/nested_calls.cpp	        evaluation == Evaluation::Always ? braced_arguments(cursor) : std::vector<BracedArgument>{};	        braced_arguments(cursor);	^negative_braced_arguments$
braced-argument-rvalue-refused	clang/src/calls.cpp	clang_getCursorKind(strip_parens(aggregates::copied_value(argument))) == CXCursor_InitListExpr) {	false) {	^negative_braced_arguments$
braced-argument-cleanups-statement	clang/src/control.cpp	if (effect_of(inner) != Effect::None && temporaries_destroy_silently(statement)) {	if (false) {	^e2e_braced_arguments$
call-write-touches	clang/src/nested_calls.cpp	            touches_.push_back(Touch{*target.key, here_, place, target.declaration, id, false, false, site});	            static_cast<void>(site);	^negative_nested_effects$
call-write-opaque	clang/src/nested_calls.cpp	        if (writes->opaque && !call_refusal_) {	        if (false) {	^negative_nested_effects$
call-write-other-calls	clang/src/nested_effects.cpp	const bool reached = write.call.has_value() ? reaches_other_calls(*write.call) : calls_;	const bool reached = write.call.has_value() ? false : calls_;	^negative_nested_effects$
indexed-call-ordered	clang/src/nested_calls.cpp	writes ? !ordered_assignment_ || subscript->pointed	writes ? subscript->pointed	^negative_indexed_calls$
indexed-call-object-written	clang/src/nested_calls.cpp	            if (touches_[written].call.has_value() && touches_[written].key == touches_[read].key) {	            if (false) {	^negative_indexed_calls$
indexed-call-step	clang/src/nested_calls.cpp	    events.push_back(EffectEvent{EffectEvent::Kind::Index, computed, false, !writes});	    static_cast<void>(computed);	^e2e_indexed_calls$
indexed-call-writes-kept	clang/src/effect_steps.cpp	        *rest = unknown(state, changed, std::move(*rest), at);	        static_cast<void>(changed);	^e2e_(indexed|sequenced)_calls$
assignment-call-ordered	clang/src/writes.cpp	    if (!signature.cxx17_or_later) {	    if (false) {	^negative_sequenced_calls$
compound-call-before-read	clang/src/nested_effects.cpp	!designates && !compound_call	!designates && (!compound_call || true)	^e2e_sequenced_calls$
braced-call-last	clang/src/nested_effects.cpp	                last = index + 1;	                last = index;	^e2e_sequenced_calls$
sequenced-call-siblings	clang/src/nested_effects.cpp	            separated(call_sites_[own].at, call_sites_[site].at)) {	            true) {	^negative_nested_effects$
out-parameter-handed-summary	clang/src/calls.cpp	assigns_handed(cursor, callee, handed.parameter, local.declaration, signature.verified, invariant_prefix);	true;	^negative_out_parameters$
out-parameter-handed-site	clang/src/calls.cpp	                checked->site = InitializedRead::Site::Handed;	                static_cast<void>(checked);	^negative_out_parameters$
out-parameter-flag-set	clang/src/calls.cpp	rebound_leaves.insert_or_assign(state[flag].version, boolean_literal(true, cursor));	rebound_leaves.insert_or_assign(state[flag].version, boolean_literal(false, cursor));	^e2e_out_parameters$
out-parameter-other-argument	clang/src/out_parameters.cpp	        if (static_cast<std::size_t>(other) != index &&	        if (false &&	^negative_out_parameters$
out-parameter-branch-merge	clang/src/out_parameters.cpp	            return Flow{true, taken.assigned && other.assigned, true};	            return Flow{true, taken.assigned || other.assigned, true};	^negative_out_parameters$
out-parameter-assigned-value-read	clang/src/out_parameters.cpp	return names(operands[1], parameter_) ? kRefused : Flow{true, true, true};	return Flow{true, true, true};	^e2e_out_parameters$
out-parameter-unsafe-block	clang/src/out_parameters.cpp	        if (unsafe_marker_of(statement, *prefix_).has_value()) {	        if (false && unsafe_marker_of(statement, *prefix_).has_value()) {	^e2e_out_parameters$
float-fact-goal	kernel/src/check.cpp	!(*row == proposition)	false && (!(*row == proposition))	^kernel_
float-row-types	kernel/src/float_facts.cpp	if (types.size() != 1) {	if (false && types.size() != 1) {	^kernel_float_test$
float-row-precision	kernel/src/float_facts.cpp	is_machine(n) && n.width <= precision(f)	is_machine(n) && (true || n.width <= precision(f))	^kernel_float_test$
float-row-integer	kernel/src/float_facts.cpp	row == 15 && is_supported(n)	row == 15 && (true || is_supported(n))	^kernel_float_test$
float-row-count	kernel/include/cppl/kernel/floating.hpp	kFloatRows = 59;	kFloatRows = 58;	^kernel_float_test$
float-row-mono-order	kernel/src/float_facts.cpp	body = implies(fle(f, var(2), var(1)), std::move(body));	body = implies(fle(f, var(1), var(2)), std::move(body));	^kernel_float_test$
float-row-mono-premises	kernel/src/float_facts.cpp	body = implies(std::move(premise), std::move(body));	static_cast<void>(premise);	^kernel_float_test$
float-row-mono-finite	kernel/src/float_facts.cpp	body = implies(fin(f, var(0)), std::move(body));	static_cast<void>(body);	^kernel_float_test$
float-row-negation-keeps	kernel/src/float_facts.cpp	f1(predicate, f, f1(FloatOp::FNeg, f, var(0)))	f1(predicate, f, var(0))	^kernel_float_test$
float-row-finite-not-nan	kernel/src/float_facts.cpp	implies(fin(f, var(0)), is0(f1(FloatOp::IsNan	implies(fin(f, var(0)), is1(f1(FloatOp::IsNan	^kernel_float_test$
float-row-finite-not-inf	kernel/src/float_facts.cpp	implies(fin(f, var(0)), is0(f1(FloatOp::IsInf	implies(fin(f, var(0)), is1(f1(FloatOp::IsInf	^kernel_float_test$
float-row-not-nan-inf-finite	kernel/src/float_facts.cpp	implies(is0(f1(FloatOp::IsInf, f, var(0))), fin(f, var(0)))	fin(f, var(0))	^kernel_float_test$
float-row-finite-between	kernel/src/float_facts.cpp	implies(fle(f, var(0), var(1)), fin(f, var(0)))	implies(fle(f, var(1), var(0)), fin(f, var(0)))	^kernel_float_test$
float-row-fneg-nan	kernel/src/float_facts.cpp	return negation_keeps(FloatOp::IsNan, f);	return negation_keeps(FloatOp::IsInf, f);	^kernel_float_test$
float-row-fneg-inf	kernel/src/float_facts.cpp	return negation_keeps(FloatOp::IsInf, f);	return negation_keeps(FloatOp::IsFinite, f);	^kernel_float_test$
float-row-fneg-finite	kernel/src/float_facts.cpp	return negation_keeps(FloatOp::IsFinite, f);	return negation_keeps(FloatOp::IsNan, f);	^kernel_float_test$
float-row-fneg-antitone	kernel/src/float_facts.cpp	fle(f, f1(FloatOp::FNeg, f, var(0)), f1(FloatOp::FNeg, f, var(1)))	fle(f, f1(FloatOp::FNeg, f, var(1)), f1(FloatOp::FNeg, f, var(0)))	^kernel_float_test$
float-row-flt-feq	kernel/src/float_facts.cpp	implies(flt(f, var(1), var(0)), is0(f2(FloatOp::FEq, f, var(1), var(0))))	implies(flt(f, var(0), var(1)), is0(f2(FloatOp::FEq, f, var(1), var(0))))	^kernel_float_test$
float-row-flt-feq-sym	kernel/src/float_facts.cpp	implies(flt(f, var(1), var(0)), is0(f2(FloatOp::FEq, f, var(0), var(1))))	implies(flt(f, var(1), var(0)), is1(f2(FloatOp::FEq, f, var(0), var(1))))	^kernel_float_test$
float-row-fle-trans	kernel/src/float_facts.cpp	implies(fle(f, var(1), var(0)), fle(f, var(2), var(0)))	implies(fle(f, var(1), var(0)), fle(f, var(0), var(2)))	^kernel_float_test$
float-row-fle-flt-trans	kernel/src/float_facts.cpp	implies(flt(f, var(1), var(0)), flt(f, var(2), var(0)))	implies(flt(f, var(1), var(0)), flt(f, var(0), var(2)))	^kernel_float_test$
float-row-flt-fle-trans	kernel/src/float_facts.cpp	implies(flt(f, var(2), var(1)),	implies(fle(f, var(2), var(1)),	^kernel_float_test$
float-row-flt-fle	kernel/src/float_facts.cpp	implies(flt(f, var(1), var(0)), fle(f, var(1), var(0)))	implies(flt(f, var(1), var(0)), fle(f, var(0), var(1)))	^kernel_float_test$
float-row-fadd-monotone-r	kernel/src/float_facts.cpp	f2(FloatOp::FAdd, f, var(0), var(2)), f2(FloatOp::FAdd, f, var(0), var(1))	f2(FloatOp::FAdd, f, var(0), var(1)), f2(FloatOp::FAdd, f, var(0), var(2))	^kernel_float_test$
float-row-fsub-monotone-l	kernel/src/float_facts.cpp	f2(FloatOp::FSub, f, var(2), var(0)), f2(FloatOp::FSub, f, var(1), var(0))	f2(FloatOp::FSub, f, var(1), var(0)), f2(FloatOp::FSub, f, var(2), var(0))	^kernel_float_test$
float-row-fsub-antitone-r	kernel/src/float_facts.cpp	f2(FloatOp::FSub, f, var(0), var(1)), f2(FloatOp::FSub, f, var(0), var(2))	f2(FloatOp::FSub, f, var(0), var(2)), f2(FloatOp::FSub, f, var(0), var(1))	^kernel_float_test$
float-row-fmul-monotone-l	kernel/src/float_facts.cpp	mono(f, {fle(f, zero(f), var(0))}, f2(FloatOp::FMul, f, var(2), var(0)),	mono(f, {}, f2(FloatOp::FMul, f, var(2), var(0)),	^kernel_float_test$
float-row-fmul-monotone-r	kernel/src/float_facts.cpp	mono(f, {fle(f, zero(f), var(0))}, f2(FloatOp::FMul, f, var(0), var(2)),	mono(f, {}, f2(FloatOp::FMul, f, var(0), var(2)),	^kernel_float_test$
float-row-fmul-antitone-l	kernel/src/float_facts.cpp	mono(f, {fle(f, var(0), zero(f))}, f2(FloatOp::FMul, f, var(1), var(0)),	mono(f, {fle(f, zero(f), var(0))}, f2(FloatOp::FMul, f, var(1), var(0)),	^kernel_float_test$
float-row-fmul-antitone-r	kernel/src/float_facts.cpp	mono(f, {fle(f, var(0), zero(f))}, f2(FloatOp::FMul, f, var(0), var(1)),	mono(f, {}, f2(FloatOp::FMul, f, var(0), var(1)),	^kernel_float_test$
float-row-fdiv-monotone-l	kernel/src/float_facts.cpp	mono(f, {flt(f, zero(f), var(0))}, f2(FloatOp::FDiv, f, var(2), var(0)),	mono(f, {fle(f, zero(f), var(0))}, f2(FloatOp::FDiv, f, var(2), var(0)),	^kernel_float_test$
float-row-fdiv-antitone-l	kernel/src/float_facts.cpp	mono(f, {flt(f, var(0), zero(f))}, f2(FloatOp::FDiv, f, var(1), var(0)),	mono(f, {fle(f, var(0), zero(f))}, f2(FloatOp::FDiv, f, var(1), var(0)),	^kernel_float_test$
float-row-fdiv-antitone-r	kernel/src/float_facts.cpp	fle(f, zero(f), var(0)), flt(f, zero(f), var(2))}	fle(f, zero(f), var(0))}	^kernel_float_test$
float-row-fdiv-monotone-r	kernel/src/float_facts.cpp	fle(f, var(0), zero(f)), flt(f, zero(f), var(2))}	fle(f, var(0), zero(f)), fle(f, zero(f), var(2))}	^kernel_float_test$
float-row-fdiv-antitone-r-neg	kernel/src/float_facts.cpp	fle(f, zero(f), var(0)), flt(f, var(1), zero(f))}	fle(f, zero(f), var(0)), flt(f, var(2), zero(f))}	^kernel_float_test$
float-row-fdiv-monotone-r-neg	kernel/src/float_facts.cpp	fle(f, var(0), zero(f)), flt(f, var(1), zero(f))}	flt(f, var(1), zero(f))}	^kernel_float_test$
float-row-fsub-fadd	kernel/src/float_facts.cpp	f2(FloatOp::FAdd, f, var(1), f1(FloatOp::FNeg, f, var(0)))	f2(FloatOp::FAdd, f, var(1), var(0))	^kernel_float_test$
float-row-of-int-finite	kernel/src/float_facts.cpp	fin(f, f1(FloatOp::FOfInt, f, var(0)))	fin(f, var(0))	^kernel_float_test$
float-row-of-int-finite-machine	kernel/src/float_facts.cpp	row == 50 && is_machine(n)	row == 50 && (true || is_machine(n))	^kernel_float_test$
float-row-of-int-finite-integer	kernel/src/float_facts.cpp	row == 15 || row == 16 || row == 50	row == 15 || row == 16	^kernel_float_test$
float-row-feq-reflexive	kernel/src/float_facts.cpp	return all1(f, implies(is0(f1(FloatOp::IsNan, f, var(0))), is1(f2(FloatOp::FEq, f, var(0), var(0)))));	return all1(f, implies(is1(f1(FloatOp::IsNan, f, var(0))), is1(f2(FloatOp::FEq, f, var(0), var(0)))));	^kernel_float_test$
float-row-feq-symmetric	kernel/src/float_facts.cpp	return all2(f, implies(is1(f2(FloatOp::FEq, f, var(1), var(0))), is1(f2(FloatOp::FEq, f, var(0), var(1)))));	return all2(f, implies(is1(f2(FloatOp::FEq, f, var(1), var(0))), is1(f2(FloatOp::FEq, f, var(1), var(0)))));	^kernel_float_test$
float-row-feq-nonstrict	kernel/src/float_facts.cpp	return all2(f, implies(is1(f2(FloatOp::FEq, f, var(1), var(0))), fle(f, var(1), var(0))));	return all2(f, implies(is1(f2(FloatOp::FEq, f, var(1), var(0))), flt(f, var(1), var(0))));	^kernel_float_test$
float-row-fle-antisymmetric	kernel/src/float_facts.cpp	implies(fle(f, var(0), var(1)), is1(f2(FloatOp::FEq, f, var(1), var(0))))));	implies(fle(f, var(1), var(0)), is1(f2(FloatOp::FEq, f, var(1), var(0))))));	^kernel_float_test$
float-row-negative-less	kernel/src/float_facts.cpp	implies(is0(f2(FloatOp::FLt, f, var(1), var(0))), fle(f, var(0), var(1))))));	implies(is1(f2(FloatOp::FLt, f, var(1), var(0))), fle(f, var(0), var(1))))));	^kernel_float_test$
float-row-negative-less-equal	kernel/src/float_facts.cpp	implies(is0(f2(FloatOp::FLe, f, var(1), var(0))), flt(f, var(0), var(1))))));	implies(is1(f2(FloatOp::FLe, f, var(1), var(0))), flt(f, var(0), var(1))))));	^kernel_float_test$
float-row-fle-not-nan-left	kernel/src/float_facts.cpp	return all2(f, implies(fle(f, var(1), var(0)), is0(f1(FloatOp::IsNan, f, var(1)))));	return all2(f, implies(fle(f, var(1), var(0)), is1(f1(FloatOp::IsNan, f, var(1)))));	^kernel_float_test$
float-row-fle-not-nan-right	kernel/src/float_facts.cpp	return all2(f, implies(fle(f, var(1), var(0)), is0(f1(FloatOp::IsNan, f, var(0)))));	return all2(f, implies(fle(f, var(1), var(0)), is1(f1(FloatOp::IsNan, f, var(0)))));	^kernel_float_test$
int-fact-goal	kernel/src/check.cpp	!(proposition == *row)	false && (!(proposition == *row))	^kernel_int_facts_test$
int-fact-no-row	kernel/src/check.cpp	int_row(fact->row, fact->types);	int_row(fact->row, fact->types).value_or(proposition);	^kernel_int_facts_test$
int-row-types	kernel/src/int_facts.cpp	if (types.size() != 1 || !types[0].is_integer()) {	if (types.empty() || !types[0].is_integer()) {	^kernel_int_facts_test$
int-row-supported	kernel/src/int_facts.cpp	if (!is_supported(t)) {	if (false) {	^kernel_int_facts_test$
int-row-signed	kernel/src/int_facts.cpp	if (t.signedness == Signedness::Unsigned) {	if (t.signedness != Signedness::Unsigned) {	^kernel_int_facts_test$
int-row-unsigned-product	kernel/src/int_facts.cpp	return all2(t, is1(p2(PrimOp::MulFits, t, p2(PrimOp::Quotient, t, var(1), var(0)), var(0))));	return all2(t, is1(p2(PrimOp::MulFits, t, p2(PrimOp::Quotient, t, var(0), var(0)), var(0))));	^kernel_int_facts_test$
int-row-smaller	kernel/src/int_facts.cpp	return all3(t, implies(is1(p2(PrimOp::LessEqual, t, var(2), var(1))),	return all3(t, implies(is1(p2(PrimOp::Less, t, var(2), var(1))),	^kernel_int_facts_test$
int-row-unsigned-antitone	kernel/src/int_facts.cpp	return all3(t, implies(is1(p2(PrimOp::Less, t, zero, var(1))),	return all3(t, implies(is1(p2(PrimOp::LessEqual, t, zero, var(1))),	^kernel_int_facts_test$
int-row-quot-rem	kernel/src/int_facts.cpp	p2(PrimOp::Remainder, t, var(1), var(0))),	p2(PrimOp::Quotient, t, var(1), var(0))),	^kernel_int_facts_test$
int-row-machine	kernel/src/int_facts.cpp	if (row < 4 && !is_machine(t)) {	if (row < 3 && !is_machine(t)) {	^kernel_int_facts_test$
int-row-dividend-least	kernel/src/int_facts.cpp	Term::literal(t, minimum_value(t))	Term::literal(t, maximum_value(t))	^kernel_int_facts_test$
int-row-divisor-minus-one	kernel/src/int_facts.cpp	var(0), Term::literal(t, -1)	var(0), Term::literal(t, 1)	^kernel_int_facts_test$
int-row-toward-nonneg	kernel/src/int_facts.cpp	is1(p2(PrimOp::LessEqual, t, var(2), var(1))));	is1(p2(PrimOp::LessEqual, t, var(1), var(2))));	^kernel_int_facts_test$
int-row-toward-nonpos	kernel/src/int_facts.cpp	is1(p2(PrimOp::LessEqual, t, var(1), var(2))));	is1(p2(PrimOp::LessEqual, t, var(2), var(1))));	^kernel_int_facts_test$
int-row-toward-fits	kernel/src/int_facts.cpp	implies(std::move(toward), implies(is1(p2(PrimOp::MulFits, t, var(1), var(0))),	implies(std::move(toward), implies(is1(p2(PrimOp::MulFits, t, var(2), var(0))),	^kernel_int_facts_test$
int-row-antitone-positive	kernel/src/int_facts.cpp	body = implies(is1(p2(PrimOp::Less, t, zero, var(1))),	body = implies(is1(p2(PrimOp::LessEqual, t, zero, var(1))),	^kernel_int_facts_test$
int-row-antitone-sign	kernel/src/int_facts.cpp	return antitone(t, is1(p2(PrimOp::LessEqual, t, zero, var(2))),	return antitone(t, is1(p2(PrimOp::LessEqual, t, var(2), zero)),	^kernel_int_facts_test$
int-row-antitone-order	kernel/src/int_facts.cpp	zero, var(2))), p2(PrimOp::Quotient, t, var(2), var(0)),	zero, var(2))), p2(PrimOp::Quotient, t, var(2), var(1)),	^kernel_int_facts_test$
quotient-hook	compiler/automation/src/arithmetic.cpp	if (auto quotients = rewriting_ ? std::nullopt : quotient_evidence(refuter_, binders_, *facts(), goal)) {	if (auto quotients = std::optional<k::ProofTerm>{}) {	^e2e_quotient_bounds$
quotient-halved	compiler/automation/src/quotients.cpp	for (const int value : {1, 2, 3, 4, 8, 16, 32, 64}) {	for (const int value : {1, 3, 4, 8, 16, 32, 64}) {	^e2e_quotient_bounds$
quotient-greatest-literal	compiler/automation/src/quotients.cpp	            ordered(k::Term::literal(type, *std::prev(above)), quotient.divisor);	            ordered(k::Term::literal(type, literals.front()), quotient.divisor);	^e2e_quotient_bounds$
quotient-least-literal	compiler/automation/src/quotients.cpp	                ordered(quotient.divisor, k::Term::literal(type, *least));	                ordered(quotient.divisor, k::Term::literal(type, literals.back()));	^e2e_quotient_bounds$
quotient-toward-zero-first	compiler/automation/src/quotients.cpp	search.toward_zero(quotient, operands.second);	static_cast<void>(operands);	^e2e_quotient_bounds$
quotient-toward-zero-second	compiler/automation/src/quotients.cpp	search.toward_zero(quotient, operands.first);	static_cast<void>(operands);	^e2e_quotient_bounds$
quotient-part-first	compiler/automation/src/quotients.cpp	search.toward_divisor(quotient, operands.second);	static_cast<void>(operands);	^e2e_quotient_bounds$
quotient-part-second	compiler/automation/src/quotients.cpp	search.toward_divisor(quotient, operands.first);	static_cast<void>(operands);	^e2e_quotient_bounds$
quotient-keeps-sign	compiler/automation/src/quotients.cpp	signs = search.keep_sign(quotient) || signs;	static_cast<void>(quotient);	^e2e_quotient_bounds$
quotient-dividend-sign	compiler/automation/src/arithmetic_premises.cpp	    for (auto& dividend : quotient_dividends(context_, goal)) {	    for (auto& dividend : std::vector<std::pair<k::IntType, k::Term>>{}) {	^e2e_quotient_bounds$
table-hook	compiler/automation/src/boolean_cases.cpp	if (auto tabled = table_case_split(goal, search, budget)) {	if (auto tabled = std::optional<k::ProofTerm>{}) {	^e2e_quotient_bounds$
table-ranges	compiler/automation/src/tables.cpp	if (std::optional<Table> ranges = table_in(concluding, true)) {	if (std::optional<Table> ranges = std::nullopt) {	^(e2e_ranged_cases|unit_table_cases_test)$
table-range-cut	compiler/automation/src/tables.cpp	return subject_first ? states(Bound{false, value - 1, holds}) : states(Bound{false, value, !holds});	return subject_first ? states(Bound{false, value, holds}) : states(Bound{false, value, !holds});	^unit_table_cases_test$
connected-parts	compiler/automation/src/boolean_cases.cpp	return budget.open < kMaxOpenBooleanSplits ? connected_case_split(goal, search, budget) : std::nullopt;	return std::nullopt;	^e2e_ranged_cases$
table-relevant	compiler/automation/src/tables.cpp	if (!share_a_variable(mentioned, table->stated) &&	if (false && !share_a_variable(mentioned, table->stated) &&	^unit_table_cases_test$
table-sides	compiler/automation/src/tables.cpp	under_sides(search, goal, std::move(conjunctions), [&] { return Chain(*table, goal, search).from(0); });	under_sides(search, goal, {}, [&] { return Chain(*table, goal, search).from(0); });	^unit_table_cases_test$
facts-cite-hypothesis	compiler/automation/src/scope.cpp	} else if (costs[index] < costs[*known]) {	} else if (false && costs[index] < costs[*known]) {	^e2e_quotient_bounds$
offer-sides-taken-apart	compiler/automation/src/boolean_cases.cpp	conjunction != nullptr && !taken_apart) {	conjunction != nullptr && (true || !taken_apart)) {	^unit_table_cases_test$
implied-selection-splits-given-back	compiler/automation/src/arithmetic.cpp	selection_splits_ = selections;	static_cast<void>(selections);	^e2e_quotient_bounds$
float-literal-canonical	kernel/src/float_terms.cpp	if (!floating::canonicalb(literal.format, literal.bits)) {	if (false && !floating::canonicalb(literal.format, literal.bits)) {	^kernel_float
float-operand-canonical	kernel/src/float_terms.cpp	if (literal->format != format || !floating::canonicalb(format, literal->bits)) {	if (false && (literal->format != format || !floating::canonicalb(format, literal->bits))) {	^kernel_float
float-canonical-nan	kernel/src/floating.cpp	|| b == top(f) * hp(f) + hp(f) / 2U)	|| true || b == top(f) * hp(f) + hp(f) / 2U)	^kernel_float
float-canonical-width	kernel/src/floating.cpp	U{b} < 2U * U{span(f)} &&	(true || U{b} < 2U * U{span(f)}) &&	^kernel_float
float-operand-types	kernel/src/float_terms.cpp	if (!(argument == annotation)) {	if (false && !(argument == annotation)) {	^kernel_float
float-trunc-machine-target	kernel/src/float_terms.cpp	!annotation.is_integer() || !is_machine(annotation.integer_type()) || !arguments[0].is_float()	!annotation.is_integer() || (false && !is_machine(annotation.integer_type())) || !arguments[0].is_float()	^kernel_float
float-commutative-order	kernel/src/float_terms.cpp	std::is_gt(compare(operands[0], operands[1]))	false && std::is_gt(compare(operands[0], operands[1]))	^kernel_float
float-commutative-only	kernel/src/float_terms.cpp	if ((op == FloatOp::FAdd || op == FloatOp::FMul) && std::is_gt(	if ((true || op == FloatOp::FAdd || op == FloatOp::FMul) && std::is_gt(	^kernel_float
float-rounding-ties-even	kernel/src/floating.cpp	return (half & 1U) == 0 ? half : half + 1U;	return half + 1U;	^kernel_float
float-sticky-bit	kernel/src/floating.cpp	s || low_bits(n, -k) != 0	s || (false && low_bits(n, -k) != 0)	^kernel_float
float-compare-strict	kernel/src/float_terms.cpp	std::is_lt(*order) : std::is_lteq(*order)	std::is_lteq(*order) : std::is_lt(*order)	^kernel_float
float-compare-unordered	kernel/src/float_terms.cpp	return boolean(false);	return boolean(true);	^kernel_float
float-shift-primitive	kernel/src/substitution.cpp	if (const auto* primitive = std::get_if<FloatPrim>(&term.node)) {	if (const auto* primitive = std::get_if<FloatPrim>(&term.node); false && primitive != nullptr) {	^kernel_float
float-instantiate-primitive	kernel/src/substitution.cpp	if (const auto* primitive = std::get_if<FloatPrim>(&body.node)) {	if (const auto* primitive = std::get_if<FloatPrim>(&body.node); false && primitive != nullptr) {	^kernel_float
pure-guard-owed	compiler/obligations/src/definedness.cpp	sites.push_back(DefinednessSite{&expression, Definedness::Precondition, guards, &*applied});	(void)applied;	^negative_verified_pure_applications$
pure-guard-selected	compiler/obligations/src/definedness.cpp	auto condition = applied(site, lower);	auto condition = applied(site, lower); if (condition) { return condition; }	^e2e_verified_pure_applications$
measure-decided-definedness	compiler/obligations/src/definedness.cpp	return owed.undecided ? std::move(owed.undecided) : std::move(owed.decided);	return std::move(owed.undecided);	^(e2e|negative)_termination_definedness$
coverage-dispatched-descent	compiler/obligations/src/coverage_values.hpp	if (recursive(call->callee.usr) || std::ranges::any_of(call->dispatch, recursive, &vir::SymbolId::usr))	if (recursive(call->callee.usr))	^(e2e|negative)_termination_definedness$
dependent-index-reads-object	clang/src/formal.cpp	if (signature.receiver.has_value() && reads_implicit_object(arg))	if (false && signature.receiver.has_value() && reads_implicit_object(arg))	^negative_dependent_signatures$
dependent-index-mutable-member	clang/src/formal.cpp	if (has_mutable_member(type) && reads_declaration(arg, signature.parameters[j]))	if (false && has_mutable_member(type) && reads_declaration(arg, signature.parameters[j]))	^negative_dependent_signatures$
dependent-index-shadow	compiler/frontend/src/formal_projection.cpp	const auto self = bound_value_name(context);	const auto self = binder->name;	^e2e_dependent_signatures$
indexed-record-identity	clang/src/refinements.cpp	CXCursor declaration = *resolved_declaration;	CXCursor declaration = clang_getTypeDeclaration(written.type);	^negative_dependent_signatures$
indexed-collection-order	clang/src/refinements.cpp	occurrence = applications->front();	occurrence = applications->back();	^negative_integer_domains$
collection-element-reference	clang/src/collection_types.cpp	if (argument_kind == CXType_LValueReference || argument_kind == CXType_RValueReference)	if (argument_kind == CXType_RValueReference)	^negative_integer_domains_adversarial$
collection-index-depth	compiler/obligations/src/contracts_membership.cpp	auto term = kernel::shift(*parameter, keys);	auto term = kernel::shift(*parameter, keys == 0 ? 0u : keys - 1);	^e2e_integer_domains$
collection-index-domain	compiler/obligations/src/contracts_membership.cpp	domains = conjoined(std::move(domains), std::move(outer));	(void)outer;	^negative_integer_domains_adversarial$|^unit_collection_membership_test$
collection-index-definedness	compiler/obligations/src/contracts_membership.cpp	domains = conjoined(std::move(domains), std::move(*required));	static_cast<void>(domains);	^negative_integer_domains_adversarial$
collection-index-addition	compiler/obligations/src/contracts_membership.cpp	binary = vir::BinaryOp::Add;	binary = vir::BinaryOp::Sub;	^e2e_integer_domains$
collection-index-lookup	compiler/obligations/src/contracts_membership.cpp	if (kernel::shift(outer, keys) != domain)	if (false && kernel::shift(outer, keys) != domain)	^unit_collection_membership_test$
collection-index-conversion	clang/src/collection_types.cpp	!refinement_indices::embeds(*actual, target)	false	^negative_integer_domains_adversarial$
collection-index-shift-mode	clang/src/signature.cpp	scope.cxx20_or_later = year >= 2020;	scope.cxx20_or_later = year >= 2017;	^negative_integer_domains_adversarial$
collection-index-shift-direction	clang/src/collection_types.cpp	Op::ShiftLeftCxx20 : Op::ShiftLeft;	Op::ShiftRightCxx20 : Op::ShiftRight;	^e2e_integer_domains$|^negative_integer_domains_adversarial$
index-definition-admitted	compiler/obligations/src/generate.cpp	if (!definitions.contains(usr)) {	if (usr.empty()) {	^negative_integer_domains_adversarial$
index-definition-required	clang/src/index_definitions.hpp	unit.required_index_definitions.try_emplace(function->usr, function->location);	(void)function;	^negative_integer_domains_adversarial$
index-definition-forwarded	compiler/obligations/src/generate_cppl.cpp	&elaborated.required_index_definitions	nullptr	^negative_integer_domains_adversarial$
index-call-eager	clang/src/index_definitions.hpp	actual.operation == Op::Parameter || actual.operation == Op::Literal	actual.width != 0	^negative_integer_domains_adversarial$
index-call-parameter	clang/src/index_definitions.hpp	return arguments[position];	return arguments.front();	^e2e_integer_domains$
index-call-requires-body	clang/src/index_definitions.hpp	const auto found = definitions.find(call.callee_usr);	const auto found = definitions.end();	^e2e_integer_domains$
index-constant-scope	clang/src/collection_types.cpp	refinement_indices::Budget budget{.scope = &scope.refinements};	refinement_indices::Budget budget;	^negative_integer_domains_adversarial$
index-constant-alias	clang/src/refinements.cpp	refinement_indices::Budget budget{.scope = &scope};	refinement_indices::Budget budget;	^negative_integer_domains_adversarial$
index-constant-fold	clang/src/refinements.cpp	if (resolved && !needs_check(cursor))	if (resolved)	^negative_integer_domains_adversarial$
index-constant-contract	clang/src/index_definitions.hpp	scope.guarded.insert(symbol_of(cursor));	scope.guarded.clear();	^negative_integer_domains_adversarial$
index-constant-refinement	clang/src/index_definitions.hpp	return refinement_use(parameter, selection).has_value();	return refinement_use(parameter, selection).has_value() && false;	^negative_integer_domains_adversarial$
index-constant-interpreter	clang/src/refinement_indices.hpp	budget.scope->guarded.contains(symbol_of(function)))	budget.scope->guarded.contains(symbol_of(function)) && false)	^negative_integer_domains_adversarial$
index-call-static	clang/src/index_definitions.hpp	kind == CXCursor_CXXMethod && clang_CXXMethod_isStatic(cursor)	kind == CXCursor_CXXMethod && !clang_CXXMethod_isStatic(cursor)	^e2e_integer_domains$
index-constant-target	clang/src/refinements.cpp	!refinement_indices::constant_body(definition) || may_apply_guard(definition, budget, depth + 1)	may_apply_guard(definition, budget, depth + 1)	^negative_integer_domains_adversarial$
refinement-default-declaration	clang/src/refinements.cpp	std::ranges::find(families, *offset, &Selection::Refinement::alias_offset)	std::ranges::find(families, take(clang_getCursorSpelling(alias)), &Selection::Refinement::name)	^negative_refinement_defaults$
refinement-default-neutral	clang/src/refinements.cpp	if (!neutral_expression(*expression, earlier, budget, 0))	if (false && !neutral_expression(*expression, earlier, budget, 0))	^negative_refinement_defaults$
refinement-default-prefix	clang/src/refinements.cpp	expression ? values.read(*expression, local) : std::nullopt	expression ? values.read(*expression, {}) : std::nullopt	^e2e_refinement_defaults$
refinement-default-trailing	clang/src/refinements.cpp	if (i == arguments.size()) {	if (i == arguments.size() && i == 0) {	^e2e_refinement_defaults$
index-constant-wrapper	clang/src/refinements.cpp	!refinement_indices::constant_body(definition) || may_apply_guard(definition, budget, depth + 1)	!refinement_indices::constant_body(definition)	^negative_integer_domains_adversarial$
index-binder-rejection	compiler/elaboration/src/elaborate_expressions.cpp	message += ". " + binder.representation.rejection;	message += ".";	^negative_integer_domains_adversarial$
collection-index-right-mode	compiler/obligations/src/contracts_membership.cpp	term.operation == Op::ShiftLeftCxx20 || term.operation == Op::ShiftRightCxx20	term.operation == Op::ShiftLeftCxx20	^negative_integer_domains_adversarial$
dependent-family-farthest	compiler/frontend/src/namespaces.cpp	for (std::size_t around = path.size() + 1; around > 0; --around) {	for (std::size_t around = 1; around > 0; --around) {	^e2e_dependent_signature_scopes$|^negative_dependent_signatures$
dependent-family-transparent	compiler/frontend/src/namespaces.cpp	} else if (!step.transparent) {	} else if (true) {	^e2e_dependent_signature_scopes$
dependent-default-delimited	compiler/frontend/src/projection_parameters.cpp	binder_groups(tokens, first, last, defaults.spans)	binder_groups(tokens, first, last)	^e2e_dependent_signature_scopes$
dependent-probe-binds-own-name	compiler/frontend/src/projection_declarations.cpp	{written.offset, parameter.name_span.offset - written.offset}, dependent, defaults);	{written.offset, parameter.name_span.end() - written.offset}, dependent, defaults);	^e2e_dependent_signature_scopes$
dependent-index-modifiable	clang/src/formal.cpp	if ((!clang_isConstQualifiedType(type) || clang_isVolatileQualifiedType(type) ||	if ((	^negative_dependent_signatures$
dependent-index-by-value	clang/src/formal.cpp	designates_storage(type)) &&	false) &&	^negative_dependent_signatures$
dependent-restated-parameters	compiler/elaboration/src/elaborate.cpp	restated.parameters = converted.parameters;	(void)restated.parameters;	^e2e_dependent_signatures$
coverage-dependent-premise	compiler/obligations/src/coverage_propositions.hpp	conclusion = std::move(ranged);	(void)ranged;	^e2e_dependent_signatures$
coverage-scalar-natural-equality	compiler/obligations/src/coverage_scalar_lowering.hpp	if (natural_type(equal->operand_type))	if (false && natural_type(equal->operand_type))	^e2e_integer_domains$
coverage-scalar-dependent-requirement	compiler/obligations/src/coverage_scalar_lowering.hpp	required = conjoined(required, requirement(argument->conditions));	(void)required;	^e2e_dependent_signatures$
refinement-braced-alias-operand	clang/src/refinement_indices.hpp	            const auto value = value_of(children.back());	            const auto value = value_of(children.front());	^e2e_refinement_index_resolution$
refinement-static-receiver-not-dropped	clang/src/refinement_indices.hpp	clang_getCursorKind(definition) == CXCursor_CXXMethod && !static_call_without_receiver(cursor, function)	false	^e2e_refinement_index_resolution$
refinement-update-storage-conversion	clang/src/refinement_indices.hpp	value = convert(*model, *updated);	value = updated;	^e2e_refinement_index_resolution$
refinement-update-computation-type	clang/src/refinement_indices.hpp	Integer computation = *right_type;	Integer computation = *model;	^e2e_refinement_index_resolution$
refinement-header-initialization	clang/src/refinement_indices.hpp	if (!initialize(children.front()))	if (false)	^e2e_refinement_index_resolution$
refinement-condition-scope	clang/src/refinement_indices.hpp	BindingScope iteration{bindings};	(void)0;	^e2e_refinement_index_resolution$
bool-update-increment-refused	clang/src/writes.cpp	(stored.kind != TypeKind::Bool || operands.size() != 2)	stored.kind != TypeKind::Bool	^negative_bool_integers$
bool-update-converted-back	clang/src/conversions.cpp	return boolean_conversion(std::move(value), std::move(target), at);	return integral_conversion(std::move(value), std::move(target), at, false);	^(e2e|negative)_bool_integers$
narrow-increment-computed-at-int	clang/src/conversions.cpp	if (!lower_rank && !narrow) {	if (!narrow) {	^negative_bit_operations_adversarial$
compound-computed-at-operand-type	clang/src/writes.cpp	computation = std::move(common);	(void)common;	^e2e_compound_integer_types$
compound-result-converted-back	clang/src/writes.cpp	return converted(std::move(value), declared);	return value;	^(e2e|negative)_compound_integer_types$
pointer-offset-addition	clang/src/access.cpp	clang_getCursorBinaryOperatorKind(pointer) == CXBinaryOperator_Add	clang_getCursorBinaryOperatorKind(pointer) != CXBinaryOperator_Mul	^negative_pointer_updates$
pointer-update-place-bound	clang/src/writes.cpp	await_binding(state, before);	static_cast<void>(before);	^(e2e|negative)_pointer_updates$
pointer-update-owes-readable	clang/src/writes.cpp	if (!resolve_storage(strip_parens(target), state, Capability::Kind::Readable)) {	if (!resolve_storage(strip_parens(target), state, Capability::Kind::Writable)) {	^negative_pointer_updates$
narrow-increment-target-int	compiler/driver/src/target.cpp	target.int_width = int_width_of(*macros);	target.int_width = 32;	^negative_bit_operations_adversarial$
constructor-default-argument-pure	clang/src/constructions.cpp	std::optional<std::string> refused = value_refusal(*stated, scan, depth);	std::optional<std::string> refused;	^negative_constructors$
constructor-argument-call-writes	clang/src/constructions.cpp	if (writes_of(cursor, scan.unsafe).has_value()) {	if (false) {	^negative_constructors$
constructor-argument-object-call	clang/src/constructions.cpp	has_implicit_object(callee) || explicit_object_member(callee)) {	false) {	^negative_constructors$
constructor-argument-nested-call	clang/src/constructions.cpp	argument_refusal(cursor, callee, static_cast<unsigned>(index), scan, depth + 1)) {	false ? argument_refusal(cursor, callee, static_cast<unsigned>(index), scan, depth + 1) : std::nullopt) {	^negative_constructors$
pure-guard-invariant	compiler/obligations/src/generate_propositions.cpp	const Reach reach{&calls, &program.guarded, &versions, &opaque};	const std::vector<GuardedDefinition> empty; const Reach reach{&calls, &empty, &versions, &opaque};	^negative_verified_pure_applications$
pure-guard-unfolded	compiler/obligations/src/generate_terms.cpp	callee = guarded->definition;	(void)guarded;	^e2e_verified_pure_applications$
pure-guard-not-total	compiler/obligations/src/generate.cpp	} else if (guard.has_value()) {	} else if (false && guard.has_value()) {	^negative_verified_pure_applications$
pure-guard-unverified-applier	compiler/obligations/src/generate.cpp	if (guarded != applied.end()) {	if (false && guarded != applied.end()) {	^negative_verified_pure_applications$
pure-guard-unvalidatable	compiler/obligations/src/generate.cpp	if (const auto site = detail::first_definedness_site(refinement.predicate, &program.guarded)) {	if (const auto site = detail::first_definedness_site(refinement.predicate, nullptr)) {	^negative_verified_pure_applications$
pure-guard-identity	compiler/obligations/src/interface.cpp	proposition(guard->precondition);	(void)guard;	^negative_cross_tu$
clause-member-by-value-only	clang/src/call_objects.cpp	passing_of(clang_getCursorType(object.declaration)) != source::ParameterPassing::Value) {	false) {	^negative_verified_pure_applications$
pure-member-unchanged-object	compiler/elaboration/src/body_walks.cpp	if (returned == nullptr || returned->operands.size() < 2) {	if (true) {	^e2e_verified_pure_applications$
pure-local-read	compiler/elaboration/src/body_walks.cpp	return node.place.root.kind == vir::PlaceRoot::Kind::Local && node.place.path.empty();	return true;	^unit_pure_definitions_test$
pure-local-write	compiler/elaboration/src/body_walks.cpp	return node.place.root.kind == vir::PlaceRoot::Kind::Local && node.place.path.empty() &&	return true &&	^unit_pure_definitions_test$
pure-local-write-shape	compiler/elaboration/src/body_walks.cpp	node.operands.size() == 2 && !node.declared.is_refined()	node.operands.size() >= 1 && !node.declared.is_refined()	^unit_pure_definitions_test$
pure-local-refinement	compiler/elaboration/src/body_walks.cpp	!node.declared.is_refined() &&	true &&	^unit_pure_definitions_test$
pure-local-type	compiler/elaboration/src/body_walks.cpp	node.declared == node.operands.front().type &&	true &&	^unit_pure_definitions_test$
pure-local-representation	compiler/elaboration/src/body_walks.cpp	expr.type.representation.kind != source::RepresentationKind::None	false	^unit_pure_definitions_test$
pure-local-value	compiler/elaboration/src/body_walks.cpp	expr.type.is_domain() || expr.type.is_refined() ||	expr.type.is_domain() ||	^unit_pure_definitions_test$
pure-local-effect	compiler/elaboration/src/body_walks.cpp	node.effects.empty() && node.dispatch.empty() &&	true &&	^unit_pure_definitions_test$
pure-local-modeled	compiler/elaboration/src/body_walks.cpp	!node.library && !node.validation &&	true &&	^unit_pure_definitions_test$
pure-local-predicate	compiler/elaboration/src/body_walks.cpp	!node.formal_membership && !node.dependent_equality &&	true &&	^unit_pure_definitions_test$
pure-local-argument	compiler/elaboration/src/body_walks.cpp	std::ranges::all_of(node.arguments, local_definition);	true;	^unit_pure_definitions_test$
pure-local-operands	compiler/elaboration/src/body_walks.cpp	return std::ranges::all_of(node.operands, local_definition);	return true;	^unit_pure_definitions_test$
pure-local-by-value	compiler/elaboration/src/elaborate.cpp	parameter.passing == source::ParameterPassing::Value	parameter.passing != source::ParameterPassing::Value	^e2e_verified_pure_applications$
pure-local-contract	compiler/elaboration/src/elaborate.cpp	return candidate.contract == nullptr &&	return true &&	^negative_characterized_applications$
pure-selection-unfolded	compiler/automation/src/arithmetic_premises.cpp	if (auto proof = by_conditional(exposed))	if (auto proof = by_conditional(exposed); false && proof)	^e2e_verified_pure_applications$
pure-selection-transport	compiler/automation/src/arithmetic_premises.cpp	return obligations::convert_equality(std::get<k::Eq>(exposed.node), *eq, std::move(*proof));	return proof;	^e2e_verified_pure_applications$
alternative-unfold	compiler/automation/src/arithmetic_premises.cpp	if (!endpoint)	if (true || !endpoint)	^unit_arithmetic_test$
alternative-replay	compiler/automation/src/arithmetic_premises.cpp	k::ProofTerm::reflexivity(), std::move(*cases));	k::ProofTerm::hypothesis(k::HypothesisIndex{999}), std::move(*cases));	^unit_arithmetic_test$
alternative-rebuild	compiler/automation/src/arithmetic_premises.cpp	if (!selection_in(expanded, counting_))	if (selection_in(expanded, counting_))	^unit_arithmetic_test$
alternative-lhs	compiler/automation/src/selections.cpp	if (holds_selection(exposed.lhs)	if (false && holds_selection(exposed.lhs)	^unit_arithmetic_test$
alternative-rhs	compiler/automation/src/selections.cpp	if (holds_selection(exposed.rhs)	if (false && holds_selection(exposed.rhs)	^unit_arithmetic_test$
alternative-conjunction	compiler/automation/src/selections.cpp	return found ? found : selection_in(*both->right, counting, split_keys);	return found && false ? found : std::nullopt;	^unit_arithmetic_test$
alternative-second-arm	compiler/automation/src/selections.cpp	return left ? left : self(self, *either->right);	return left;	^unit_arithmetic_test$
alternative-leaf-budget	compiler/automation/src/selections.cpp	if (remaining == 0)	if (remaining == 1)	^unit_arithmetic_test$
base-decomposed-upcast-positions	clang/src/base_upcasts.cpp	        member_value.node = Projection{static_cast<std::uint32_t>(position), {derived}};	        member_value.node = Projection{static_cast<std::uint32_t>(member), {derived}};	^e2e_multiple_inheritance$|^negative_multiple_inheritance$
base-decomposed-virtual-first	clang/src/base_subobjects.cpp	    for (const CXType shared : walk.virtual_bases) {	    for (const CXType shared : std::vector<CXType>{}) {	^e2e_multiple_inheritance$
base-decomposed-access-position	clang/src/access.cpp	    return static_cast<std::uint32_t>((*positions)[*own]);	    return own;	^e2e_multiple_inheritance$
base-decomposed-receiver-position	clang/src/access.cpp	                path.front().index = static_cast<std::uint32_t>((*positions)[path.front().index]);	                (void)positions;	^e2e_multiple_inheritance$
base-decomposed-receiver-storage	clang/src/signature.cpp	    if (decomposed.has_value()) {	    if (false) {	^e2e_multiple_inheritance$
base-decomposed-left-out	clang/src/declarations.cpp	                              : left_out(base, base_type, written, prefix, 0, false,	                              : left_out(base, base_type, written, prefix, 0, true,	^e2e_multiple_inheritance$
value-initialized-implicitly	clang/src/declarations.cpp	    } else if (implicitly_value_initializes(initializer)) {	    } else if (false) {	^e2e_multiple_inheritance$
value-initialized-zero	clang/src/value_initialization.cpp	    return left_out(declared, type, written, {}, 0, false,	    return left_out(declared, type, written, {}, 0, true,	^e2e_multiple_inheritance$
downcast-defined-only	clang/src/base_subobjects.cpp	    if (!same_class(object, target) &&	    if (false &&	^negative_downcasts$
downcast-most-derived	clang/src/base_subobjects.cpp	    if (kind != CXCursor_DeclRefExpr && kind != CXCursor_MemberRefExpr) {	    if (static_cast<void>(kind), true) {	^negative_downcasts$
dynamic-cast-upcast	clang/src/base_upcasts.cpp	    if (bridge::base_upcast(clang_getCursorType(cursor), clang_getCursorType(*operand))) {	    if (false) {	^e2e_downcasts$
dynamic-cast-refused	clang/src/refused_casts.cpp	            return dynamic_cast_refusal(cursor);	            return static_cast<void>(&dynamic_cast_refusal), std::nullopt;	^negative_downcasts$
typeid-refused	clang/src/refused_casts.cpp	        case CXCursor_CXXTypeidExpr:	        case CXCursor_CXXTypeidExpr: return std::nullopt;	^negative_downcasts$
lambda-closure-local	clang/src/declarations.cpp	if (closure_lambda(declaration).has_value()) {	if (false) {	^e2e_lambdas$
lambda-update-alone	clang/src/closures.cpp	items->size() == 1 && named.size() == 1 && !is_reference(variable)	!is_reference(variable)	^negative_lambdas$
lambda-update-bind	clang/src/closure_lowering.cpp	return update_then(*step, declaring, capture);	return update_then(*step, declaring, [&](const Locals&, const Expr& saved) { return capture(declaring, saved); });	^e2e_lambdas$
lambda-update-write	clang/src/write_scan.cpp	mark_write(*step, *state.scan, state.nesting);	(void)step;	^negative_lambdas$
lambda-call-followed	clang/src/nested_effects.cpp	if (const std::optional<ClosureCall> call = closure_call(cursor)) {	if (const std::optional<ClosureCall> call = std::optional<ClosureCall>{}) {	^e2e_lambdas$
lambda-call-closure-class	clang/src/closures.cpp	if (!same_declaration(closure_class(found.lambda), clang_getCursorSemanticParent(callee))) {	if (same_declaration(closure_class(found.lambda), clang_getCursorSemanticParent(callee))) {	^e2e_lambdas$
lambda-static-operator	clang/src/closures.cpp	!named && clang_CXXMethod_isStatic(callee) != 0 && !static_operator_form(call, callee)	!named && clang_CXXMethod_isStatic(callee) != 0	^(e2e|negative)_lambdas$
lambda-alias-owner	clang/src/closures.cpp	found.closure = closure_owner(declaration);	found.closure = declaration;	^e2e_verified_observations$
lambda-mutable-ordered	clang/src/nested_calls.cpp	touch(call.closure, id);	(void)id;	^(negative_lambdas|negative_operator_calls)$
lambda-mutable-loop-copy	clang/src/write_scan.cpp	mark_storage(copy.copy, {}, scan);	(void)copy;	^negative_lambdas$
lambda-mutable-parameter	clang/src/write_scan.cpp	mark_storage(copy.name, {}, scan);	(void)copy;	^e2e_lambdas$
lambda-c-variadic-refused	clang/src/closures.cpp	if (clang_Cursor_isVariadic(call_operator) != 0) {	if (false) {	^negative_lambdas$
lambda-body-statement-refused	clang/src/closures.cpp	if (std::optional<std::string> statement = unmodeled_statement_in(body, prefix, 0)) {	if (std::optional<std::string> statement = false ? unmodeled_statement_in(body, prefix, 0) : std::optional<std::string>{}) {	^negative_lambdas$
lambda-star-this-refused	clang/src/closures.cpp	if (spelled.size() == 2 && spelled[0] == "*" && spelled[1] == "this") {	if (false) {	^negative_lambdas$
lambda-pack-capture-refused	clang/src/closures.cpp	while (next < named.size() && (pack || next == first) &&	while (next < named.size() && next == first &&	^(e2e_lambda_captures|negative_lambdas)$
lambda-reference-init-capture-refused	clang/src/closures.cpp	if (reference) {	if (false && reference) {	^negative_lambdas$
lambda-acting-init-capture-refused	clang/src/closures.cpp	if (acts(initializer, 0) && !update) {	if (false && acts(initializer, 0) && !update) {	^negative_lambdas$
lambda-explicit-copy	clang/src/closures.cpp	if (reference) {	if (true || reference) {	^(e2e_lambdas|negative_lambdas)$
lambda-default-copy	clang/src/closures.cpp	if (default_copy == offset_of(clang_getCursorLocation(copy)) &&	if (false &&	^(e2e_lambdas|negative_lambdas)$
lambda-escape-refused	clang/src/closures.cpp	state.escaped = cursor;	(void)cursor;	^negative_lambdas$
lambda-escape-call-object	clang/src/closures.cpp	state.calls.push_back(strip_parens(clang_Cursor_getArgument(cursor, 0)));	(void)0;	^e2e_lambdas$
lambda-local-copy	clang/src/closures.cpp	state.calls.push_back(*operand);	(void)operand;	^e2e_lambdas$
lambda-copy-values	clang/src/closure_lowering.cpp	member.field = slot++;	member.field = slot;	^(e2e|negative)_lambdas$
lambda-copy-source	clang/src/closure_lowering.cpp	const auto members = value_members(*captures, source);	const auto members = value_members(*captures, declaration);	^(e2e|negative)_lambdas$
lambda-copy-call	clang/src/closure_lowering.cpp	if (local_copy_operand(call->closure)) {	if (false) {	^(e2e|negative)_lambdas$
lambda-copy-loop	clang/src/write_scan.cpp	mark_storage(lambda->closure, {}, scan);	(void)lambda;	^negative_lambdas$
lambda-copy-parameter	clang/src/write_scan.cpp	mark_storage(member.name, {}, scan);	(void)member;	^e2e_lambdas$
lambda-copy-record-leaves	clang/src/closure_lowering.cpp	!aggregates::leaf_paths(type, {}, paths) ||	true ||	^(e2e|negative)_lambdas$
lambda-copy-record-suffix	clang/src/closure_lowering.cpp	entry.path.erase(entry.path.begin());	entry.path.clear();	^(e2e|negative)_lambdas$
lambda-written-parameter-copy-refused	clang/src/closure_lowering.cpp	forget(captured.copy, declaring);	if (clang_getCursorKind(captured.name) == CXCursor_ParmDecl) { continue; } forget(captured.copy, declaring);	^(e2e_lambdas|negative_lambdas)$
lambda-written-parameter-copy-at-call	clang/src/closure_lowering.cpp	!signature.position_of(captured.name).has_value() || holds(inner, captured.name)) {	!signature.position_of(captured.name).has_value()) {	^negative_lambdas$
lambda-unsafe-named-refused	clang/src/closure_lowering.cpp	if (named_declarations(block).contains(clang_hashCursor(declaration))) {	if (false) {	^negative_lambdas$
lambda-reach-reference-writes	clang/src/closures.cpp	state.reach.named.push_back(declaration);	(void)declaration;	^negative_lambdas$
lambda-reach-unbounded	clang/src/closures.cpp	state.reach.unnamed = true;	state.reach.unnamed = false;	^negative_lambdas$
lambda-unbounded-sequenced	clang/src/nested_effects.cpp	if (calls_ || pointers_ || reached) {	if (false && (calls_ || pointers_ || reached)) {	^negative_lambdas$
lambda-conditional-operand-refused	clang/src/nested_calls.cpp	const bool evaluated = evaluation == Evaluation::Always;	const bool evaluated = ((void)evaluation, true);	^negative_lambdas$
lambda-choice-split	clang/src/statements.cpp	selects_closure(selected->when_true, selected->when_false)) {	false) {	^e2e_lambdas$
lambda-choice-short-circuit	clang/src/nested_effects.cpp	if (!chosen->sequenced) {	if (true) {	^e2e_lambdas$
lambda-choice-condition-effects	clang/src/selections.cpp	false, selected.sequenced);	false, false);	^e2e_lambdas$
lambda-choice-return	clang/src/selections.cpp	taken && taken->sequenced) {	taken && false) {	^e2e_lambdas$
lambda-route-nested	clang/src/closures.cpp	if (const auto nested = selected_value(*arm)) {	if (const auto nested = std::optional<SelectedValue>{}) {	^e2e_lambdas$
lambda-route-replay	clang/src/statements.cpp	value = taken->arm;	value.reset();	^e2e_lambdas$
lambda-route-not	clang/src/statements.cpp	candidate = operands.front();	break;	^e2e_lambdas$
lambda-route-guard	clang/src/effect_nodes.cpp	return selects_closure(operands[1], operands[2]);	return false;	^e2e_lambdas$
lambda-route-branches	clang/src/control.cpp	lower_condition(parts[0], arm(parts[1]), arm(parts[2]), locals, depth + 1, false, true)	lower_condition(parts[0], arm(parts[2]), arm(parts[1]), locals, depth + 1, false, true)	^e2e_lambdas$
lambda-route-negated-call	clang/src/closures.cpp	return operands.size() == 1 && closure_arm(operands.front(), depth + 1, found);	return operands.empty();	^e2e_lambdas$
lambda-invoked-argument-effect-refused	clang/src/nested_calls.cpp	if (written_here && events.size() != before) {	if (false && written_here && events.size() != before) {	^negative_lambdas$
lambda-copy-hidden-at-creation	clang/src/closure_lowering.cpp	Local copy{.declaration = captured.copy,	Local copy{.declaration = captured.name,	^e2e_lambdas$
lambda-copy-visible-in-body	clang/src/closure_lowering.cpp	exchange_copies(frame.copies, inner);	(void)frame.copies;	^e2e_lambdas$
lambda-copy-leaves-view	clang/src/closure_lowering.cpp	exchange_copies(frame.copies, after);	(void)frame.copies;	^e2e_lambdas$
lambda-outer-copies-hidden	clang/src/closure_lowering.cpp	if (around->in_view && !written_inside(call->lambda, around->lambda)) {	if (false && around->in_view && !written_inside(call->lambda, around->lambda)) {	^(e2e_lambdas|negative_lambdas)$
lambda-unassigned-copy-refused	clang/src/closure_lowering.cpp	if (!stored.assigned) {	if (false) {	^negative_lambdas$
lambda-destructor-alive-refused	clang/src/closure_lowering.cpp	if (const std::optional<std::string> alive = alive_destroyed(locals)) {	if (const std::optional<std::string> alive = std::optional<std::string>{}) {	^negative_lambdas$
lambda-destructor-in-body-refused	clang/src/closure_lowering.cpp	if (const std::optional<CXCursor> destroyed = destroyed_local(body_of(callee), *this, 0)) {	if (const std::optional<CXCursor> destroyed = false ? destroyed_local(body_of(callee), *this, 0) : std::optional<CXCursor>{}) {	^negative_lambdas$
lambda-specification-refused	clang/src/closure_lowering.cpp	if (!executable_state) {	if (false) {	^(negative_lambdas|negative_verified_functions)$
lambda-default-argument	clang/src/closure_lowering.cpp	const bool defaulted = is_default_argument(argument);	const bool defaulted = false;	^e2e_lambdas$
lambda-reference-default-refused	clang/src/closure_lowering.cpp	if (reference && defaulted) {	if (false) {	^negative_lambdas$
lambda-reference-parameter-binds	clang/src/closure_lowering.cpp	                              .referent = referent,	                              .referent = std::nullopt,	^e2e_lambdas$
lambda-result-refinement	clang/src/closure_lowering.cpp	result.refinements = std::move(*refined);	(void)refined;	^(negative_lambdas|e2e_refinement_flow)$
lambda-result-type-refused	clang/src/closure_lowering.cpp	(result.kind != TypeKind::Void && !modeled(result))) {	false) {	^negative_lambdas$
lambda-invoked-init-capture	clang/src/closure_lowering.cpp	if (immediate && !captures->initialized.empty()) {	if (false) {	^e2e_lambdas$
lambda-invoked-capture-order	clang/src/nested_calls.cpp	visit(clang_Cursor_getVarDeclInitializer(variable), Use::Value, Evaluation::Always, early, depth + 1);	(void)variable;	^negative_lambdas$
lambda-invoked-loop-target	clang/src/write_scan.cpp	return written_storage(clang_getCursorReferenced(initializer), locals, depth + 1);	return std::nullopt;	^(e2e|negative)_lambdas$
lambda-missing-return-refused	clang/src/control.cpp	const bool returns_nothing = result_type.kind == TypeKind::Void;	const bool returns_nothing = true;	^negative_lambdas$
lambda-return-resumes-caller	clang/src/selections.cpp	return give_back(std::move(*returned), state, statement);	return returning(std::move(*returned), state, statement);	^e2e_lambdas$
lambda-loop-writes	clang/src/write_scan.cpp	mark_writes_in(body_of(lambda->call_operator), scan, nesting + 1);	(void)nesting;	^e2e_lambdas$
lambda-loop-sequence-writes	clang/src/aliasing.cpp	mark_sequence_writes(body_of(lambda->call_operator), locals, written, depth + 1);	(void)lambda;	^e2e_lambdas$
lambda-copy-unaliased	clang/src/aliasing.cpp	if (target.captured || other.captured || target.fixes_indices || other.fixes_indices) {	if (target.fixes_indices || other.fixes_indices) {	^e2e_lambdas$
lambda-copy-found-only-in-view	clang/src/closure_lowering.cpp	clang_equalCursors(entry.declaration, captured.copy) != 0;	false;	^e2e_lambdas$
unscoped-enumeration-narrowed	clang/src/types.cpp	if (const std::optional<bool> fixed = fixed_underlying_type(declaration); fixed && !*fixed) {	if (const std::optional<bool> fixed = fixed_underlying_type(declaration); fixed && !*fixed && false) {	^e2e_unscoped_enumerations$
unscoped-enumeration-sign-bit	clang/src/enumerations.cpp	static_cast<std::uint16_t>(1 + std::max(std::bit_width(greatest), std::bit_width(most_negative)));	static_cast<std::uint16_t>(std::max(std::bit_width(greatest), std::bit_width(most_negative)));	^e2e_unscoped_enumerations$
unscoped-enumeration-unfixed-shape	clang/src/enumerations.cpp	if (text == head) {	if (text.starts_with(head)) {	^(e2e|negative)_unscoped_enumerations$
unscoped-enumeration-cast-marked	clang/src/enumerations.cpp	std::get<Conversion>(converted.node).enumerated = true;	(void)std::get<Conversion>(converted.node).enumerated;	^(negative_unscoped_enumerations|negative_enum_casts)$
unscoped-enumeration-cast-elaborated	compiler/elaboration/src/elaborate_expressions.cpp	vir::Conversion{{std::move(*operand)}, conversion->written, conversion->stored, conversion->enumerated};	vir::Conversion{{std::move(*operand)}, conversion->written, conversion->stored, false};	^(negative_unscoped_enumerations|negative_enum_casts)$
unscoped-enumeration-cast-owed	compiler/obligations/src/definedness.cpp	site(Definedness::Enumeration);	(void)0;	^(negative_unscoped_enumerations|negative_enum_casts)$
unscoped-enumeration-only-zero-refused	clang/src/enumerations.cpp	if (unfixed_values(clang_getCursorDefinition(declaration), underlying.is_signed).only_zero) {	if (false) {	^negative_unscoped_enumerations$
unscoped-enumeration-bit-field-holds	clang/src/bit_fields.cpp	if (width >= declared.width) {	if (width == declared.width || (width > declared.width && clang_getCanonicalType(clang_getCursorType(field)).kind != CXType_Enum)) {	^(negative_bit_fields|e2e_unscoped_enumerations)$
bit-bounds-share	compiler/automation/src/arithmetic.cpp	if (auto shared = bitwise_conjunction(refuter_.context(), binders_, *facts(), goal)) {	if (auto shared = std::optional<k::ProofTerm>{}) {	^unit_bit_bounds_test$
bit-bounds-restricted	compiler/automation/src/bit_bounds.cpp	if (pairs.size() != 1) {	if (true || pairs.size() != 1) {	^e2e_bit_ranges$
bit-bounds-reversed-group	compiler/automation/src/bit_bounds.cpp	test->op == k::PrimOp::LessEqual || test->op == k::PrimOp::GreaterEqual	test->op == k::PrimOp::LessEqual	^e2e_bit_ranges$
bit-bounds-retention	compiler/automation/src/bit_lemmas.cpp	if (built.size() == max_lemmas) {	if (false && built.size() == max_lemmas) {	^unit_bit_bounds_test$
bit-bounds-hook	compiler/automation/src/nonlinear.cpp	if (auto bits = bitwise_evidence(refuter, binders, facts, goal)) {	if (auto bits = std::optional<k::ProofTerm>{}) {	^(e2e_bit_bounds|unit_bit_bounds_test)$
bit-bounds-sum-fits	compiler/automation/src/bit_bounds.cpp	known.push_back(std::move(*fitted));	static_cast<void>(fitted);	^(e2e_bit_bounds|unit_bit_bounds_test)$
bit-bounds-merge-weight	compiler/automation/src/bit_lemmas.cpp	return plus(type_, lower, detail::times(type_, literal(power(length)), upper));	return plus(type_, lower, detail::times(type_, literal(power(length) / 2), upper));	^(e2e_bit_bounds|unit_bit_bounds_test)$
bit-bounds-capacity	compiler/automation/src/bit_lemmas.cpp	return literal(power(length) - 1);	return literal(power(length) - 2);	^(e2e_bit_bounds|unit_bit_bounds_test)$
signed-product-corners	compiler/automation/src/arithmetic_premises.cpp	factors(*term);	static_cast<void>(term);	^(unit_nonlinear_arithmetic_test|e2e_nonlinear_arithmetic)$
signed-product-guard	compiler/automation/src/quotients.cpp	goal_uses.collect_products = true;	goal_uses.collect_products = false;	^unit_nonlinear_arithmetic_test$
guarded-update-facts	compiler/automation/src/quotients.cpp	fact_uses.collect_products = true;	fact_uses.collect_products = false;	^e2e_compound_integer_types$
guarded-update-quotients	compiler/automation/src/quotients.cpp	!row(rows::quot_rem, {number(*upper_), y_})	false	^e2e_compound_integer_types$
signed-product-reconstruct	compiler/automation/src/quotients.cpp	!row(rows::quot_rem, {number(limit_), y_})	false	^unit_nonlinear_arithmetic_test$
unsigned-product-limit	compiler/automation/src/quotients.cpp	k::divide(limit_, d), 2 * d - 1	limit_, 2 * d - 1	^e2e_unsigned_quotients$
unsigned-product-order	compiler/automation/src/quotients.cpp	return finish(ordered->statement, ordered->proof, x_, quotient(y_));	return std::nullopt;	^e2e_unsigned_quotients$
signed-product-zero	compiler/automation/src/quotients.cpp	edge_ = unit;	edge_ = 0;	^unit_nonlinear_arithmetic_test$
signed-product-interval	compiler/automation/src/quotients.cpp	auto proof = intervals(0, bits);	auto proof = intervals(0, bits - 1);	^unit_nonlinear_arithmetic_test$
unsigned-ring-even	compiler/automation/src/arithmetic_rewriting.cpp	odd /= 2;	return std::nullopt;	^(unit_arithmetic_test|e2e_linear_equalities)$
unsigned-ring-scale	compiler/automation/src/arithmetic_rewriting.cpp	inverse |= bit;	static_cast<void>(bit);	^(unit_arithmetic_test|e2e_linear_equalities)$
unsigned-ring-connected	compiler/automation/src/arithmetic_rewriting.cpp	scaled.insert(scaled.end(), facts_in_scope->begin(), facts_in_scope->end());	static_cast<void>(scaled);	^e2e_linear_equalities$
shift-count-related	compiler/automation/src/operand_cases.cpp	counts.push_back(*next->count);	static_cast<void>(next);	^unit_bit_bounds_test$
shift-count-premise	compiler/automation/src/operand_cases.cpp	proof = by_arithmetic(concrete, specialized);	proof = by_arithmetic(concrete);	^e2e_bit_bounds$
shift-count-split-bound	compiler/automation/src/arithmetic_prover.hpp	constexpr std::size_t kMaxCountSplits = 128;	constexpr std::size_t kMaxCountSplits = 16;	^e2e_bit_bounds$
shift-count-root	compiler/automation/src/selections.cpp	if (counting && counts_root(term, *counting)) {	if (counting && false && counts_root(term, *counting)) {	^e2e_bit_bounds$
shift-count-excluded-case	compiler/automation/src/arithmetic_premises.cpp	auto excluded = by_arithmetic(k::Proposition::falsity());	std::optional<k::ProofTerm> excluded;	^unit_arithmetic_test$
refutation-equality-substituted	compiler/refutation/src/elimination.cpp	substituting ? substitution(rows, gone, table) : std::optional<Substitution>{};	(false && substituting) ? substitution(rows, gone, table) : std::optional<Substitution>{};	^(unit_refutation_test|e2e_linear_equalities)$
refutation-abandoned-falls-back	compiler/refutation/src/refute.cpp	if (abandoned) {	if (false) {	^unit_refutation_test$
refutation-settled-fallback	compiler/refutation/src/refute.cpp	return {settled.settle(), std::nullopt};	return {};	^unit_refutation_test$
refutation-settled-wrap-fixed	compiler/refutation/src/refute.cpp	if (interval.lowest && interval.highest && *interval.lowest == *interval.highest) {	if (false) {	^unit_refutation_test$
refutation-settled-lowest-rounded	compiler/refutation/src/refute.cpp	const Wide lowest = -floor_divide(-least, -own);	const Wide lowest = -floor_divide(least, -own);	^unit_refutation_test$
refuter-fails-under-true-premises	compiler/automation/src/refuter.cpp	std::ranges::all_of(facts, [&](const k::Proposition& fact) { return truth(valuation, fact) == true; });	std::ranges::all_of(facts, [&](const k::Proposition& fact) { return truth(valuation, fact) != false; });	^unit_refuter_test$
refuter-answers-by-fact	compiler/automation/src/refuter.cpp	question.push_back(numbered(fact));	static_cast<void>(numbered(fact));	^unit_refuter_test$
refuter-step-names-needed-facts	compiler/automation/src/refuter.cpp	                drawn_.push_back(first);	                static_cast<void>(first);	^unit_refuter_test$
converted-truth-value-followed	compiler/automation/src/arithmetic_rewriting.cpp	if (equality.type == k::Type{k::kBoolean} && !truths)	static_cast<void>(truths); if (equality.type == k::Type{k::kBoolean})	^e2e_compound_integer_types$
converted-value-rewritten	compiler/automation/src/arithmetic_rewriting.cpp	    std::vector<Equality> known = converted_values(*facts_in_scope);	    std::vector<Equality> known;	^e2e_compound_integer_types$
evidence-size-bounded	compiler/automation/src/evidence_size.cpp	    if (size > left_) {	    if (false && size > left_) {	^negative_bit_term_bound$
shared-proof-held-once	compiler/automation/src/nonlinear_lemmas.cpp	const bool shared = proofs.size() < drawn.size() &&	const bool shared = false && proofs.size() < drawn.size() &&	^unit_nonlinear_arithmetic_test$
candidate-ends-where-stuck	compiler/obligations/src/status.cpp	    if (shaping.stuck) {	    if (false && shaping.stuck) {	^unit_automation_compositions_test$
candidate-stuck-only-unequal	compiler/obligations/src/status.cpp	shaping.stuck = !lhs || !rhs || !(*lhs == *rhs);	shaping.stuck = true;	^unit_automation_compositions_test$
projection-strongest-row-kept	compiler/refutation/src/elimination.cpp	distinct[same].constant = std::max(distinct[same].constant, row.constant);	static_cast<void>(row.constant);	^unit_refutation_test$
refutation-solution-checked	compiler/refutation/src/assignment.cpp	if (!holds(state)) {	if (false) {	^unit_refutation_test$
boolean-values-settle	compiler/automation/src/arithmetic.cpp	if (auto settled = by_boolean_values(goal)) {	if (auto settled = std::optional<k::ProofTerm>{}) {	^(e2e_bool_integers|unit_arithmetic_test)$
boolean-promoted-guard	compiler/automation/src/arithmetic.cpp	equality->type != boolean && k::is_comparison(operation->op)	equality->type != boolean && false	^(unit_arithmetic_test|e2e_math_library)$
decided-first-pass-runs	compiler/automation/src/evidence.cpp	if (decided_first && !concludes_with_selection(goal)) {	if (decided_first) {	^e2e_decided_selections$
decided-first-taken-arm	compiler/automation/src/decided_cases.cpp	return split_on(selection, *motive, search, std::pair{excluded, std::move(*refuted)});	return split_on(selection, *motive, search, std::pair{!excluded, std::move(*refuted)});	^e2e_decided_selections$
decided-first-arm-refuted	compiler/automation/src/decided_cases.cpp	auto contradiction = search.arithmetic(k::Proposition::falsity());	auto contradiction = std::optional<k::ProofTerm>{k::ProofTerm::reflexivity()};	^e2e_decided_selections$
directed-implied-bridging-only	compiler/automation/src/arithmetic.cpp	if (implication == nullptr || (decided_first_ && !bridges(proposition, goal)) ||	if (implication == nullptr ||	^e2e_called_implications$
directed-implied-bridges-both-sides	compiler/automation/src/relevance.cpp	return equality != nullptr && named_by(goal, equality->lhs) && named_by(goal, equality->rhs);	return equality != nullptr && named_by(goal, equality->lhs);	^e2e_called_implications$
directed-disjunction-reassociated	compiler/automation/src/disjunctions.cpp	return by_reassociation(*inner, *disjunction.right);	static_cast<void>(inner); return std::nullopt;	^e2e_called_implications$
directed-disjunction-sides-by-arithmetic	compiler/automation/src/disjunctions.cpp	const bool enumerated = directed_ && can_decide(goal, true);	const bool enumerated = false;	^e2e_called_implications$
directed-remaining-side-by-arithmetic	compiler/automation/src/disjunctions.cpp	if (auto evidence = directed_ ? search_.arithmetic(side) : search_.prove(side)) {	if (auto evidence = search_.prove(side)) {	^e2e_called_implications$
directed-values-decided	compiler/automation/src/disjunctions.cpp	if (!can_decide(goal, directed_)) {	if (!can_decide(goal)) {	^e2e_called_implications$
decided-first-outermost-split	compiler/automation/src/decided_cases.cpp	const auto selection = outermost_selection(goal);	const std::optional<k::Term> selection;	^e2e_called_implications$
rounding-cut-floor	compiler/refutation/src/integer_rounding.cpp	const Wide bound = floor_divide(-row.constant, divisor);	const Wide bound = floor_divide(-row.constant, divisor) + 1;	^unit_refutation_test$
rounding-normalised-rows	compiler/refutation/src/integer_rounding.cpp	            if (divisor >= 2) {	            if (false) {	^unit_refutation_test$
rounding-unit-substitution	compiler/refutation/src/integer_rounding.cpp	if (partner != RowTable::kNone) {	if (false) {	^unit_refutation_test$
rounding-at-each-node	compiler/refutation/src/refute.cpp	if (auto cuts = refuting_cuts()) {	if (auto cuts = false ? refuting_cuts() : std::nullopt) {	^unit_refutation_test$
rounding-used-cuts	compiler/refutation/src/refute.cpp	if ((*multipliers)[standing + index] != 0) {	if (false) {	^unit_refutation_test$
directive-spliced-lines	compiler/frontend/src/lexer.cpp	while (!is_marker && cursor < text_.size() && cursor > offset_ &&	while (false && cursor < text_.size() && cursor > offset_ &&	^unit_lexer_test$|^formatter_test$
format-directive-withheld	compiler/formatter/src/format.cpp	if (directive_spells_cppl(request.text.substr(directive.span.offset, directive.span.length))) {	if (false) {	^formatter_test$
format-directive-clause-words	compiler/formatter/src/format_clauses.cpp	{"verified", "law", "proof", "proves", "expects", "ensures", "decreases", "invariant"}) {	std::initializer_list<std::string_view>{}) {	^formatter_test$
format-declaration-below-its-template-header	compiler/formatter/src/format.cpp	begin_line(header->line_break, region.declaration_column);	begin_line(header->line_break, 0);	^formatter_test$
format-declaration-line-of-its-template-header	compiler/formatter/src/format_clauses.cpp	return header ? header->offset : declaration_offset;	return header ? declaration_offset : declaration_offset;	^formatter_test$
format-declaration-begins-with-its-specifiers	compiler/formatter/src/format_clauses.cpp	region.declaration_offset = unchecked ? verified.keyword.offset : verified.declaration_offset;	region.declaration_offset = unchecked ? verified.keyword.offset : verified.keyword.offset;	^formatter_test$
format-macro-before-another-specifier	compiler/formatter/src/format_macros.cpp	reading.declaration_starts.lower_bound(offset);	reading.declaration_starts.find(offset);	^formatter_test$
format-macro-of-a-later-declaration	compiler/formatter/src/format_macros.cpp	std::min(offset, led->second);	led->second;	^formatter_test$
format-macro-blanked	compiler/formatter/src/format_macros.cpp	out[offset] = ' ';	static_cast<void>(out[offset]);	^formatter_test$
format-macro-recognized-only	compiler/formatter/src/format_macros.cpp	return !recognized.contains(declaration.keyword);	return false && !recognized.contains(declaration.keyword);	^formatter_test$
format-macro-specifiers-not-blanked	compiler/formatter/src/format_macros.cpp	if (!is_ordinary_specifier(before)) {	if (true || !is_ordinary_specifier(before)) {	^formatter_test$
format-macro-undefined-unseen	compiler/formatter/src/format_macros.cpp	return false; // undefined here, or defined in terms of itself	return true; // undefined here, or defined in terms of itself	^formatter_test$
format-macro-replacement-probed	compiler/formatter/src/format_macros.cpp	return replacement.has_value() && replacement_read_past(*replacement);	return replacement.has_value();	^formatter_test$
format-macro-braces-unseen	compiler/formatter/src/format_macros.cpp	if (token.is_punctuator("{") || token.is_punctuator("}")) {	if (false) {	^formatter_test$
format-macro-function-like-unseen	compiler/formatter/src/format_macros.cpp	!declaration.function_like &&	true &&	^formatter_test$
format-macro-template-header-kept	compiler/formatter/src/format_macros.cpp	led.header = tokens[*open - 1].span.offset;	static_cast<void>(open);	^formatter_test$
format-macro-as-written-kept	compiler/formatter/src/format.cpp	return touches_as_written(reading, edit.span);	return false && touches_as_written(reading, edit.span);	^formatter_test$
format-macro-as-written-withheld	compiler/formatter/src/format.cpp	cppl_spans.insert(cppl_spans.end(), reading.as_written.begin(), reading.as_written.end());	static_cast<void>(0);	^formatter_test$
format-macro-declaration-start	compiler/formatter/src/format.cpp	region.declaration_offset = declaration_start(reading, region.declaration_offset);	static_cast<void>(declaration_start(reading, region.declaration_offset));	^formatter_test$
scope-found-renewed	compiler/automation/src/arithmetic_premises.cpp	if (scope_.available == nullptr || scope_.stamp != stamp || scope_.binders != binders_.size()) {	if (scope_.available == nullptr) {	^(unit_arithmetic_test|e2e_exponent_tables)$
contract-quantified-lhs	compiler/automation/src/premise_matching.hpp	suggest(equality->lhs, equality->rhs);	(void)equality;	^e2e_verified_calls$
contract-quantified-rhs	compiler/automation/src/premise_matching.hpp	suggest(equality->rhs, equality->lhs);	(void)equality;	^e2e_verified_calls$
contract-guard-left	compiler/automation/src/premise_matching.hpp	guard_arguments(*both->left, arguments, budget);	(void)both;	^e2e_verified_calls$
contract-guard-right	compiler/automation/src/premise_matching.hpp	guard_arguments(*both->right, arguments, budget);	(void)both;	^e2e_verified_calls$
contract-guard-tuple	compiler/automation/src/premise_matching.hpp	combine(combine, 0, pinned);	(void)pinned;	^e2e_verified_calls$
contract-guard-binder-order	compiler/automation/src/premise_matching.hpp	std::views::reverse(pins)	pins	^e2e_verified_calls$
guard-choice-left	compiler/automation/src/premise_matching.hpp	guard_arguments(*either->left, arguments, budget);	(void)either;	^e2e_disjunction$
guard-choice-right	compiler/automation/src/premise_matching.hpp	guard_arguments(*either->right, other, budget);	(void)other;	^e2e_disjunction$
guard-choice-prefix	compiler/automation/src/premise_matching.hpp	offer(pinned);	(void)pinned;	^e2e_disjunction$
guard-choice-left-evidence	compiler/automation/src/ground_instances.cpp	disjunction_introduction(std::move(*left), false);	disjunction_introduction(std::move(*left), true);	^e2e_disjunction$
guard-choice-right-evidence	compiler/automation/src/ground_instances.cpp	disjunction_introduction(std::move(*right), true);	disjunction_introduction(std::move(*right), false);	^e2e_disjunction$
guard-choice-keeps-universal	compiler/automation/src/ground_instances.cpp	std::holds_alternative<k::Forall>(instance.proposition.node) ||	false ||	^e2e_disjunction$
guard-choice-keeps-disjunction	compiler/automation/src/ground_instances.cpp	std::holds_alternative<k::Or>(instance.proposition.node) ||	false ||	^e2e_disjunction$
guard-choice-checks-falsity	compiler/automation/src/ground_instances.cpp	std::holds_alternative<k::Falsity>(instance.proposition.node));	false);	^unit_arithmetic_test$
contract-guard-binder-independent	compiler/obligations/src/generate_inference.cpp	if (kernel::shift(lowered, 1) != term)	if (false && kernel::shift(lowered, 1) != term)	^unit_automation_compositions_test$
conjunct-comparison-cases-given-back	compiler/automation/src/arithmetic.cpp	std::tie(boolean_budget_.splits, boolean_budget_.restated) = cases;	static_cast<void>(cases);	^e2e_allowance_verdicts$
table-subject-bound	compiler/automation/src/tables.cpp	(!share_a_variable(mentioned, table->read) || (equation && equation->type.width > 1))) {	(true || (equation && equation->type.width > 1))) {	^e2e_trailing_zeros$
table-literal-goal	compiler/automation/src/tables.cpp	(!share_a_variable(mentioned, table->read) || (equation && equation->type.width > 1))) {	(!share_a_variable(mentioned, table->read) || (false && equation && equation->type.width > 1))) {	^unit_table_cases_test$
table-concluded-found	compiler/automation/src/tables.cpp	offer_sides(InScope{std::move(conclusion), 0, index, false, proven}, available);	static_cast<void>(proven);	^e2e_trailing_zeros$
table-concluded-supposed	compiler/automation/src/tables.cpp	const Scope available = in_scope(search);	const Scope available{};	^e2e_trailing_zeros$
table-concluded-cases	compiler/automation/src/tables.cpp	return states_a_case(*conjunction->left, table) || states_a_case(*conjunction->right, table);	return conjunction == nullptr;	^e2e_trailing_zeros$
rounding-substituted-rows-offered	compiler/refutation/src/integer_rounding.cpp	changed.push_back(next.size());	static_cast<void>(next.size());	^unit_refutation_test$
refutation-strongest-row-kept	compiler/refutation/src/elimination.cpp	if (rows[index].constant > rows[kept[same]].constant) {	if (false) {	^unit_refutation_test$
implied-premise-without-cases	compiler/automation/src/arithmetic.cpp	premise = without_cases(boolean_budget_, [&] { return prove(*implication->premise); });	premise = prove(*implication->premise);	^e2e_integer_divisibility$
implied-premise-arithmetic-first	compiler/automation/src/arithmetic.cpp	for (const bool searched : {false, true}) {	for (const bool searched : {true}) {	^e2e_guarded_cases$
restated-facts	compiler/automation/src/arithmetic.cpp	if (auto fact = restating()) {	if (auto fact = std::optional<k::ArithmeticFact>{}) {	^e2e_guarded_cases$
static-local-constant-admitted	clang/src/declarations.cpp	if (const std::optional<std::string> refused = static_local_refusal(declaration, name)) {	if (const std::optional<std::string> refused = std::optional<std::string>{"refused"}) {	^e2e_static_storage$
static-local-mutable-refused	clang/src/static_storage.cpp	if (clang_isConstQualifiedType(declared) == 0 || clang_isVolatileQualifiedType(declared) != 0) {	if (false) {	^negative_static_storage$
static-local-scalar-type	clang/src/static_storage.cpp	if ((canonical.kind < CXType_Bool || canonical.kind > CXType_Int128) && canonical.kind != CXType_Enum &&	if (false && canonical.kind != CXType_Enum &&	^negative_static_storage$
static-local-initializer-checked	clang/src/static_storage.cpp	if (!initializer_is_checked(declaration)) {	if (false && !initializer_is_checked(declaration)) {	^negative_static_storage$
shared-storage-constant-read	clang/src/static_storage.cpp	if (clang_isConstQualifiedType(declared) != 0 && clang_isVolatileQualifiedType(declared) == 0) {	if (clang_isConstQualifiedType(declared) != 0 || clang_isVolatileQualifiedType(declared) == 0) {	^negative_static_storage$
shared-storage-thread-named	clang/src/static_storage.cpp	const bool thread = clang_getCursorTLSKind(variable) != CXTLS_None;	const bool thread = false;	^negative_static_storage$
shared-storage-read-refused	clang/src/expressions.cpp	if (std::optional<std::string> shared = shared_storage_refusal(referenced)) {	if (std::optional<std::string> shared = std::optional<std::string>{}) {	^negative_static_storage$
shared-storage-write-refused	clang/src/writes.cpp	if (const std::optional<std::string> shared = shared_storage_refusal(declaration)) {	if (const std::optional<std::string> shared = std::optional<std::string>{}) {	^negative_static_storage$
thread-local-lowered	clang/src/declarations.cpp	if (clang_getCursorTLSKind(declaration) != CXTLS_None) {	if (false) {	^(e2e_static_storage|negative_static_storage|e2e_safety_subset)$
thread-local-lambda-body	clang/src/thread_locals.cpp	if (!inlines.empty()) {	if (false) {	^negative_static_storage$
thread-local-scalar-type	clang/src/thread_locals.cpp	if (((canonical < CXType_Bool || canonical > CXType_Int128) && canonical != CXType_Enum &&	if (((canonical == CXType_Invalid) &&	^negative_static_storage$
thread-local-volatile	clang/src/thread_locals.cpp	        clang_isVolatileQualifiedType(written) != 0) {	        false) {	^negative_static_storage$
thread-local-checked-initializer	clang/src/thread_locals.cpp	        !initializer_is_checked(declaration)) {	        false) {	^negative_static_storage$
thread-local-no-initializer	clang/src/thread_locals.cpp	if (clang_Cursor_isNull(clang_Cursor_getVarDeclInitializer(declaration)) == 0 &&	if (true &&	^e2e_static_storage$
thread-local-reentry	clang/src/thread_locals.cpp	if (const std::optional<std::string> reentry = reentry_in(body, 0)) {	if (const std::optional<std::string> reentry = false ? reentry_in(body, 0) : std::optional<std::string>{}) {	^negative_static_storage$
thread-local-call	clang/src/thread_locals.cpp	            return "makes a call";	            break;	^negative_static_storage$
thread-local-array-reentry	clang/src/thread_locals.cpp	return "declares a local array";	return std::nullopt;	^negative_concurrency$
thread-local-class-value	clang/src/thread_locals.cpp	if ((clang_isExpression(kind) != 0 || kind == CXCursor_VarDecl) && type == CXType_Record) {	if (false) {	^negative_static_storage$
thread-local-escape	clang/src/thread_locals.cpp	if (escapes(body, around, declaration, 0)) {	if (false && escapes(body, around, declaration, 0)) {	^negative_static_storage$
thread-local-load-unqualified	clang/src/thread_locals.cpp	clang_equalTypes(clang_getCanonicalType(clang_getCursorType(wrapper)), own)	clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(wrapper))), own)	^negative_static_storage$
thread-local-load-recognized	clang/src/thread_locals.cpp	clang_getCursorType(wrapper)), own) != 0;	clang_getCursorType(wrapper)), own) == 0;	^e2e_static_storage$
thread-local-assigned-left	clang/src/thread_locals.cpp	            if (step.position != 0) {	            if (step.position == 0) {	^e2e_static_storage$
thread-local-updated	clang/src/thread_locals.cpp	if (op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PreDec) {	if (op == CXUnaryOperator_AddrOf || op == CXUnaryOperator_PreDec) {	^e2e_static_storage$
thread-local-parenthesis	clang/src/thread_locals.cpp	if (kind == CXCursor_ParenExpr) {	if (false) {	^e2e_static_storage$
thread-local-postfix	clang/src/thread_locals.cpp	return op == CXUnaryOperator_PostInc || op == CXUnaryOperator_PostDec;	return op == CXUnaryOperator_PostInc;	^e2e_static_storage$
thread-local-statement	clang/src/thread_locals.cpp	return kind == CXCursor_CompoundStmt || kind == CXCursor_IfStmt || kind == CXCursor_WhileStmt ||	return kind == CXCursor_NullStmt || kind == CXCursor_IfStmt || kind == CXCursor_WhileStmt ||	^e2e_static_storage$
thread-local-wrapper-load	clang/src/thread_locals.cpp	return loads(node, variable);	return true || loads(node, variable);	^negative_static_storage$
thread-local-refined	clang/src/thread_locals.cpp	if (!resolved->empty()) {	if (false) {	^negative_static_storage$
thread-local-arbitrary-entry	clang/src/thread_locals.cpp	return unknown(declaring, entry, std::move(*rest), declaration);	return false ? std::optional<Expr>{unknown(declaring, entry, std::move(*rest), declaration)} : rest;	^(e2e_static_storage|negative_static_storage|e2e_safety_subset)$
thread-local-pure	compiler/elaboration/src/elaborate.cpp	if (candidate.pure && function->hidden_state.has_value()) {	if (false && function->hidden_state.has_value()) {	^negative_static_storage$
thread-local-state-found	clang/src/static_storage.cpp	if (clang_getCursorKind(body) == CXCursor_VarDecl && clang_getCursorTLSKind(body) != CXTLS_None) {	if (false) {	^negative_static_storage$
thread-local-state-recorded	clang/src/body_entry.cpp	function.hidden_state = hidden_effect_in(members[body_index]);	function.hidden_state = std::nullopt;	^negative_static_storage$
float-bridge-divisor-owed	compiler/obligations/src/float_definedness.cpp	return {Definedness::FloatDivisor, Definedness::FloatRange};	return {Definedness::FloatRange};	^negative_floating_values$
float-bridge-divisor-condition	compiler/obligations/src/float_definedness.cpp	operands[1].second, zero), false);	operands[1].second, zero), true);	^e2e_floating_values$|^negative_floating_values$
float-bridge-divisor-zero	compiler/obligations/src/float_definedness.cpp	const kernel::Term zero = kernel::Term::float_literal(format_of(operand_type), 0);	const kernel::Term zero = kernel::Term::float_literal(format_of(operand_type), 1);	^negative_floating_values$
float-bridge-range-arithmetic	compiler/obligations/src/float_definedness.cpp	        case Op::Neg:	        case Op::Neg: return {};	^negative_floating_values$
float-bridge-range-infinite	compiler/obligations/src/float_definedness.cpp	kernel::Term infinite = only_from(kernel::FloatOp::IsInf, *result_type, *result, operands);	kernel::Term infinite = bit(1);	^negative_floating_values$
float-bridge-range-invalid	compiler/obligations/src/float_definedness.cpp	kernel::Term invalid = only_from(kernel::FloatOp::IsNan, *result_type, *result, operands);	kernel::Term invalid = bit(1);	^negative_floating_values$
float-bridge-range-result	compiler/obligations/src/float_definedness.cpp	return select(classify(op, result_type, result), std::move(inherited), bit(1));	return select(classify(op, result_type, result), bit(1), bit(1));	^negative_floating_values$
float-bridge-truncation-owed	compiler/obligations/src/float_definedness.cpp	return {Definedness::FloatTruncation};	return {};	^negative_floating_values$
float-bridge-narrowing-owed	compiler/obligations/src/float_definedness.cpp	to->width < from->width	to->width > from->width	^negative_floating_values$
float-bridge-truncation-top	compiler/obligations/src/float_definedness.cpp	const unsigned top = integer.is_signed ? integer.width - 1U : integer.width;	const unsigned top = integer.width;	^negative_floating_values$
float-bridge-truncation-upper	compiler/obligations/src/float_definedness.cpp	kernel::Term upper = compare(kernel::FloatOp::FLt, operand_type, value,	kernel::Term upper = compare(kernel::FloatOp::FLe, operand_type, value,	^negative_floating_values$
float-bridge-truncation-signed-least	compiler/obligations/src/float_definedness.cpp	encoding(format, true, top, top)), value);	encoding(format, true, top, 0)), value);	^e2e_floating_values$
float-bridge-truncation-unsigned-least	compiler/obligations/src/float_definedness.cpp	encoding(format, true, 0, 0)), value);	encoding(format, true, 1, 0)), value);	^negative_floating_values$
float-bridge-truncation-wide-least	compiler/obligations/src/float_definedness.cpp	lower_bound = compare(kernel::FloatOp::FLe, operand_type,	lower_bound = compare(kernel::FloatOp::FLt, operand_type,	^e2e_floating_values$
float-bridge-truncation-offset	compiler/obligations/src/float_definedness.cpp	bits |= std::uint64_t{1} << (fraction_bits - offset);	bits |= std::uint64_t{0} << (fraction_bits - offset);	^e2e_floating_values$
float-bridge-contraction-default	compiler/driver/src/floating_target.cpp	    if (!contraction_off) {	    if (false && !contraction_off) {	^negative_floating_values$
float-bridge-contraction-reset	compiler/driver/src/floating_target.cpp	            contraction_off = false;	            static_cast<void>(contraction_off);	^negative_floating_values$
float-bridge-option-family	compiler/driver/src/floating_target.cpp	std::ranges::any_of(kFamily,	false && std::ranges::any_of(kFamily,	^negative_floating_values$
float-bridge-option-harmless	compiler/driver/src/floating_target.cpp	} else if (std::ranges::find(kHarmless, argument) == kHarmless.end() &&	} else if (!kHarmless.empty() &&	^e2e_floating_values$
float-bridge-fast-math-macro	compiler/driver/src/floating_target.cpp	if (defined_value(dump, "__FAST_MATH__").has_value()) {	if (false && defined_value(dump, "__FAST_MATH__").has_value()) {	^negative_floating_values$
float-bridge-expected-macros	compiler/driver/src/floating_target.cpp	if (!value.has_value() || *value != expected.value) {	if (false && (!value.has_value() || *value != expected.value)) {	^negative_floating_values$
float-bridge-x87	compiler/driver/src/floating_target.cpp	    if (x86 &&	    if (false && x86 &&	^negative_floating_values$
float-bridge-configuration-file	compiler/driver/src/floating_target.cpp	options.insert(options.end(), held->begin(), held->end());	(void)held;	^negative_floating_values$
float-bridge-opencl-options	compiler/driver/src/floating_target.cpp	"-cl-",	"-cl-unused-",	^negative_floating_values$
float-bridge-pragma-words	compiler/driver/src/floating_target.cpp	if (floating_pragma_words(words(text, " \t()"))) {	if (false && floating_pragma_words(words(text, " \t()"))) {	^negative_floating_values$
float-bridge-pragma-gate	compiler/driver/src/pipeline.cpp	parse_request.floating = under_pragmas(target->floating, initial_projection.analysis);	parse_request.floating = target->floating;	^negative_floating_values$
float-bridge-type-gate	clang/src/types.cpp	if (!floating_target().modeled) {	if (false && !floating_target().modeled) {	^negative_floating_values$
float-bridge-claim-floating	compiler/obligations/src/contracts_build.cpp	plan.floating = mentions_floating(function);	plan.floating = false;	^e2e_floating_values$
float-bridge-claim-through-call	compiler/obligations/src/trust.cpp	if (callee != index && floating[callee].has_value() && !floating[index].has_value()) {	if (false && callee != index && floating[callee].has_value() && !floating[index].has_value()) {	^e2e_floating_values$
float-bridge-assumption-free	compiler/driver/src/trust_report.cpp	           !obligations::rests_on_floating_environment(claim);	           true;	^e2e_floating_values$
float-bridge-interface-export	compiler/obligations/src/interface.cpp	        if (claim.floating_environment.has_value()) {	        if (false && claim.floating_environment.has_value()) {	^e2e_floating_values$
float-bridge-environment-not-library	compiler/obligations/src/trust.cpp	{ return !(model == environment); });	{ return !(model == environment) || true; });	^e2e_floating_values$
float-bridge-row-prover	compiler/automation/src/arithmetic_rewriting.cpp	return float_row_evidence(current, float_search(), float_budget_);	return std::optional<k::ProofTerm>{};	^e2e_floating_values$
float-bridge-row-closed-premise	compiler/automation/src/float_rows.cpp	k::check(*search_.context, premise, k::ProofTerm::reflexivity(), k::CoreLimits{}).has_value()) {	true) {	^e2e_floating_values$|^negative_floating_values$
float-bridge-greater-order	compiler/obligations/src/float_terms.cpp	return comparison(kernel::FloatOp::FLt, true);	return comparison(kernel::FloatOp::FLt, false);	^e2e_floating_values$|^negative_floating_values$
float-bridge-not-equal	compiler/obligations/src/float_terms.cpp	return kernel::Term::primitive(kernel::PrimOp::Not, kernel::kBoolean, {std::move(*equal)});	return std::move(*equal);	^e2e_floating_values$|^negative_floating_values$
float-bridge-update-operation	clang/src/writes.cpp	op == BinaryOp::Add   ? FloatOperation::Add	op == BinaryOp::Add   ? FloatOperation::Sub	^e2e_floating_values$
float-bridge-increment-binary32	clang/src/writes.cpp	std::uint64_t{0x3F80'0000U}	std::uint64_t{0x4000'0000U}	^e2e_floating_values$
float-bridge-increment-binary64	clang/src/writes.cpp	std::uint64_t{0x3FF0'0000'0000'0000U}	std::uint64_t{0x4000'0000'0000'0000U}	^e2e_floating_values$
float-bridge-literal-exponent	clang/src/floating.cpp	return sign | (static_cast<std::uint32_t>(power + 127) << 23U)	return sign | (static_cast<std::uint32_t>(power + 126) << 23U)	^e2e_floating_values$
float-bridge-literal-subnormal	clang/src/floating.cpp	const auto shift = static_cast<unsigned>(-(power + 97));	const auto shift = static_cast<unsigned>(-(power + 98));	^e2e_floating_values$
float-bridge-literal-sign	clang/src/floating.cpp	bits ^= std::uint64_t{1} << (type.width == 32 ? 31U : 63U);	bits ^= std::uint64_t{1} << (type.width == 32 ? 30U : 63U);	^e2e_floating_values$
float-bridge-to-bool	clang/src/floating.cpp	return operation(at, target, FloatOperation::NotEqual, {	return operation(at, target, FloatOperation::Equal, {	^e2e_floating_forms$
float-selection-other-arm	clang/src/floating.cpp	otherwise[index] = std::move(arms[2]);	otherwise[index] = operands[index];	^e2e_floating_selections$
float-ghost-selection	clang/src/ghost.cpp	if (const auto selected = selection_to_split(declared[index])) {	if (const auto selected = std::optional<SelectedValue>{}) {	^(e2e|negative)_floating_selections$
float-bridge-literal-range	clang/src/floating.cpp	if (not_finite(*encoded, type)) {	if (false && not_finite(*encoded, type)) {	^negative_floating_values$
float-bridge-call-in-operation	compiler/obligations/src/walks.cpp	} else if (const auto* floating = std::get_if<vir::Floating>(&expression.node)) {	} else if (const auto* floating = std::get_if<vir::Floating>(&expression.node); false && floating != nullptr) {	^e2e_floating_values$|^negative_floating_values$
float-bridge-rewrite-inside	compiler/obligations/src/generate_evidence.cpp	    if (const auto* floating = std::get_if<kernel::FloatPrim>(&term.node)) {	    if (const auto* floating = std::get_if<kernel::FloatPrim>(&term.node); false && floating != nullptr) {	^e2e_floating_values$
float-bridge-bounds-decisions	compiler/automation/src/arithmetic_rewriting.cpp	FloatDecisions floats = float_decisions(goal, float_search());	FloatDecisions floats;	^e2e_floating_values$
float-bridge-bounds-cases	compiler/automation/src/arithmetic_rewriting.cpp	return float_cases(goal, floats.cases, float_search(), float_budget_);	return std::optional<k::ProofTerm>{};	^e2e_floating_values$
float-bridge-bounds-sum	compiler/automation/src/float_bounds.cpp	return sum(term, operands[0], operands[1], type);	return std::nullopt;	^e2e_floating_values$
float-bridge-bounds-difference	compiler/automation/src/float_bounds.cpp	return difference(term, operands[0], operands[1], type);	return std::nullopt;	^e2e_floating_values$
float-bridge-bounds-product	compiler/automation/src/float_bounds.cpp	return product(term, operands[0], operands[1], type);	return std::nullopt;	^e2e_floating_values$
float-bridge-bounds-quotient	compiler/automation/src/float_bounds.cpp	return quotient(term, operands[0], operands[1], type);	return std::nullopt;	^e2e_floating_values$
float-bridge-bounds-negation	compiler/automation/src/float_bounds.cpp	return negation(term, operands[0], type);	return std::nullopt;	^e2e_floating_values$
float-bridge-bounds-class	compiler/automation/src/float_bounds.cpp	operation.op == k::FloatOp::IsInf ? kNotInf : kNotNan	operation.op == k::FloatOp::IsInf ? kNotNan : kNotInf	^e2e_floating_values$
float-bridge-bounds-greater	compiler/automation/src/float_bounds.cpp	apply(kGreaterDiff, type, {operands[1], operands[0]}	apply(kGreaterDiff, type, {operands[0], operands[1]}	^e2e_floating_values$
float-bridge-bounds-tightest	compiler/automation/src/float_bounds.cpp	const bool tighter = is_lower ? holds_lt(held, bound, type) : holds_lt(bound, held, type);	const bool tighter = is_lower ? holds_lt(bound, held, type) : holds_lt(held, bound, type);	^e2e_floating_values$
float-bridge-bounds-strict-divisor	compiler/automation/src/float_bounds.cpp	const std::optional<Sign> divisor = strict_sign(b, *rb, type);	const std::optional<Sign> divisor = sign(b, *rb, type);	^e2e_floating_values$
float-bridge-bounds-negative-divisor	compiler/automation/src/float_bounds.cpp	vary(positive ? kFdivLeft : kFdivLeftNeg, positive,	vary(positive ? kFdivLeftNeg : kFdivLeft, positive,	^e2e_floating_values$
float-bridge-bounds-premise-side	compiler/automation/src/float_bounds.cpp	stated->arguments[below ? 1 : 0] != path.end) {	stated->arguments[below ? 0 : 1] != path.end) {	^e2e_floating_values$
float-bridge-bounds-refine	compiler/automation/src/float_bounds.cpp	return premised(term, type, through_operands(term, type));	return through_operands(term, type).or_else([&] { return premised(term, type, std::nullopt); });	^e2e_floating_values$
float-bridge-bounds-sign	compiler/automation/src/float_bounds.cpp	if (holds_le(origin, bounded.lower, type)) {	if (holds_le(bounded.lower, origin, type)) {	^e2e_floating_values$
stdlib-optional-receiver	clang/src/sum_recognition.cpp	if (sum_kind(type) == K::Optional) {	if (false && sum_kind(type) == K::Optional) {	^e2e_standard_library$
stdlib-native-width	compiler/obligations/src/computed_library.cpp	Term answer = Term::literal(out, run ? bits.width : 0);	Term answer = Term::literal(out, run ? bits.width : 1);	^e2e_standard_library$
stdlib-rotate-direction	compiler/obligations/src/computed_library.cpp	const auto left = model == K::RotateLeft ? position : width - position;	const auto left = model == K::RotateRight ? position : width - position;	^scenario_arithmetic_rotations$
stdlib-gcd-result	compiler/obligations/src/library.cpp	magnitude(post, count - 2)	magnitude(post, count - 1)	^e2e_standard_library$
stdlib-gcd-magnitude	compiler/obligations/src/library.cpp	position >= 2 || type.signedness == kernel::Signedness::Unsigned	position >= 2 || type.signedness == kernel::Signedness::Signed	^e2e_standard_library$
stdlib-gcd-minimum	compiler/obligations/src/library.cpp	std::size_t input = 0; input < 2	std::size_t input = 1; input < 2	^negative_standard_library$
stdlib-gcd-remainder	clang/src/library_predicates.cpp	static_cast<std::int64_t>(remainder), cursor	std::int64_t{0}, cursor	^e2e_standard_library$
stdlib-gcd-termination	compiler/obligations/src/library.cpp	summary.preconditions.push_back(SummaryTerms::compare(PrimOp::Equal, type, pre.variable(count - 1), zero));	static_cast<void>(zero);	^e2e_standard_library$
stdlib-swap-left	compiler/obligations/src/library.cpp	same_value(0, swap ? 3 : 1)	same_value(0, swap ? 2 : 1)	^negative_standard_library$
stdlib-swap-right	compiler/obligations/src/library.cpp	same_value(swap ? 1 : count, 2)	same_value(swap ? 1 : count, swap ? 3 : 2)	^negative_standard_library$
stdlib-exchange-old	compiler/obligations/src/library.cpp	same_value(swap ? 1 : count, 2)	same_value(swap ? 1 : count, swap ? 2 : 1)	^negative_standard_library$
stdlib-exchange-place	compiler/obligations/src/library.cpp	same_value(0, swap ? 3 : 1)	same_value(0, swap ? 3 : 2)	^negative_standard_library$
stdlib-transfer-entry	compiler/obligations/src/library.cpp	pre.variable(index), pre.variable(index + 2)	pre.variable(index), pre.variable(1 - index)	^e2e_standard_library$
vir-archive-transfer	vir/src/archive.cpp	return op <= source::LibraryOperation::SuffixView;	return op <= source::LibraryOperation::ComputeValue;	^unit_vir_archive_test$
stdlib-transfer-provenance	clang/src/sum_types.cpp	call->library->operation == source::LibraryOperation::Transfer	call->library->operation == source::LibraryOperation::ComputeValue	^e2e_standard_library$
stdlib-bytes-reverse	compiler/obligations/src/computed_library.cpp	const auto base = Term::literal(bits, 256);	const auto base = Term::literal(bits, 128);	^scenario_arithmetic_rotations$
stdlib-ceil-domain	compiler/obligations/src/library.cpp	SummaryTerms::compare(kernel::PrimOp::LessEqual, bits, pre.variable(0), greatest)	SummaryTerms::compare(kernel::PrimOp::GreaterEqual, bits, pre.variable(0), greatest)	^negative_standard_library$
stdlib-ceil-zero	compiler/obligations/src/computed_library.cpp	for (int i = bits.width - 2; i >= 0; --i)	for (int i = bits.width - 2; i > 0; --i)	^e2e_standard_library$
stdlib-signed-order	compiler/obligations/src/computed_library.cpp	return compare(PrimOp::Less);	return compare(PrimOp::Greater);	^e2e_standard_library$
stdlib-unordered	compiler/obligations/src/computed_library.cpp	return compare(FloatOp::FUnord);	return compare(FloatOp::FEq);	^e2e_standard_library$
stdlib-range-identity	clang/src/library_predicates.cpp	if (!last || clang_equalCursors(clang_getCursorReferenced(*first), clang_getCursorReferenced(*last)) == 0)	if (!last)	^negative_standard_library$
stdlib-range-length	clang/src/library_predicates.cpp	node.arguments[0].type.projections.size() > node.arguments[1].type.projections.size())	node.arguments[0].type.projections.size() < node.arguments[1].type.projections.size())	^negative_standard_library$
stdlib-lex-prefix	compiler/obligations/src/computed_library.cpp	Term before = boolean(left < right);	Term before = boolean(left > right);	^e2e_standard_library$
owner-cast-consumption	clang/src/smart_pointers.cpp	from.allocation.reset();	if (!named_reference_source(strip_parens(argument))) from.allocation.reset();	^negative_standard_library$
stdlib-owner-move	clang/src/smart_pointers.cpp	if (consumes)	if (false && consumes)	^negative_standard_library$
stdlib-owner-reset	clang/src/smart_pointers.cpp	owner.allocation.reset();	(void)owner;	^negative_standard_library$
stdlib-owner-lock	clang/src/smart_pointers.cpp	if (strong_count(state, *weak) > 0)	if (strong_count(state, *weak) == 0)	^e2e_standard_library$
stdlib-float-equality	compiler/obligations/src/library.cpp	kernel::FloatOp::FEq, type,	kernel::FloatOp::FLt, type,	^e2e_standard_library$
stdlib-libcxx-release	compiler/driver/src/library_specification.cpp	contract.library_models.push_back(binding);	(void)binding;	^e2e_standard_library$
stdlib-libcxx-abi	resource/models/src/configuration.cpp	if (macros.libcpp_abi_version != std::optional<std::string>("1")) {	if (macros.libcpp_abi_version == std::optional<std::string>("1")) {	^negative_standard_library$
stdlib-libcxx-family	resource/models/src/configuration.cpp	if (!macros.libcpp_version || macros.glibcxx_release || macros.msvc_stl_version)	if (!macros.libcpp_version || macros.msvc_stl_version)	^negative_standard_library$
sum-payload-leaf	compiler/obligations/src/library.cpp	agreed = agreed ? both(std::move(*agreed), std::move(equal)) : std::move(equal);	agreed = agreed ? std::move(*agreed) : std::move(equal);	^e2e_sum_type_operations$
sum-clause-payload-state	compiler/obligations/src/definedness.cpp	site(Definedness::PayloadState);	(void)0;	^negative_sum_type_operations$
sum-clause-payload-projection	compiler/obligations/src/generate_terms.cpp	return kernel::Term::project(*domain, read, std::move(*subject));	return kernel::Term::project(*domain, 0, std::move(*subject));	^e2e_sum_type_operations$
sum-payload-copy	clang/src/sum_types.cpp	for (const aggregates::Copying copying : {aggregates::Copying::Construction, aggregates::Copying::Assignment}) {	for (const aggregates::Copying copying : std::initializer_list<aggregates::Copying>{}) {	^negative_sum_type_operations$
sum-payload-members	clang/src/sum_types.cpp	[depth](const Type& member) { return modeled_payload(member, depth + 1); });	[depth](const Type& member) { return true || modeled_payload(member, depth + 1); });	^negative_sum_type_operations$
sum-payload-conversion	clang/src/sum_types.cpp	return converted.has_value() ? std::move(*converted) : value;	if (converted.has_value()) { value.type = payload; } return value;	^negative_sum_type_operations$
sum-value-or-held	compiler/obligations/src/library.cpp	both(kernel::predicate(holds(*held, summary.parameters[0], post.variable(0)), false),	both(kernel::predicate(holds(*held, summary.parameters[0], post.variable(0)), true),	^e2e_library_values$
sum-compared-not-held	compiler/obligations/src/library.cpp	both(kernel::predicate(holding, false), answers(false))	both(kernel::predicate(holding, false), answers(true))	^e2e_library_values$
sum-payload-write-scanned	clang/src/write_scan.cpp	if (payload_access(target)) {	if (false && payload_access(target)) {	^(e2e_library_values|negative_refused_twins)$
claim-status-unresolved	compiler/driver/src/claims.cpp	: obligations::Status::Unresolved;	: obligations::Status::Proven;	^e2e_cli_commands$
report-complete-only-whole	compiler/driver/src/explain.cpp	return std::ranges::none_of(engine.diagnostics(),	return true || std::ranges::none_of(engine.diagnostics(),	^(e2e_cli_commands|unit_driver_check_json_test)$
explain-trusted-assumptions	compiler/driver/src/explain.cpp	return record.status != obligations::Status::Proven;	return record.status != obligations::Status::Proven && record.status != obligations::Status::Trusted;	^e2e_trust_closure$
proof-state-accepted	compiler/driver/src/pipeline.cpp	record.proofs.back().accepted = result.verdict.is_proven() && record.written_proof == trace.name;	record.proofs.back().accepted = record.written_proof == trace.name;	^e2e_explain_proofs$
proof-state-wording	src/lsp/src/proof_state_view.cpp	markdown += proof.accepted ? "It closes the goal, in a proof the kernel accepted."	markdown += proof.accepted || true ? "It closes the goal, in a proof the kernel accepted."	^lsp_proof_state_test$
proof-state-version	src/lsp/src/proof_state_view.cpp	if (syntax == nullptr || !document.verified() || document.verified_version() != document.version()) {	if (syntax == nullptr || !document.verified()) {	^lsp_proof_state_test$
rename-changes-names	src/lsp/src/rename_check.cpp	place = changed(before->names, after->names, moves)) {	place = changed(before->names, after->names, moves); false && place.has_value()) {	^lsp_rename_test$
overflow-builtin-stored-op	clang/src/overflow_builtins.cpp	{"__builtin_mul_overflow", BinaryOp::MulWrapping, BinaryOp::MulOverflows},	{"__builtin_mul_overflow", BinaryOp::AddWrapping, BinaryOp::MulOverflows},	^(e2e|negative)_overflow_builtins$
overflow-builtin-tested-op	clang/src/overflow_builtins.cpp	{"__builtin_sub_overflow", BinaryOp::SubWrapping, BinaryOp::SubOverflows},	{"__builtin_sub_overflow", BinaryOp::SubWrapping, BinaryOp::AddOverflows},	^(e2e|negative)_overflow_builtins$
overflow-builtin-flag-negated	compiler/obligations/src/generate_terms.cpp	{kernel::Term::primitive(*fits, operand->integer_type(), {std::move(*lhs), std::move(*rhs)})});	{kernel::Term::primitive(kernel::PrimOp::Not, kernel::kBoolean, {kernel::Term::primitive(*fits, operand->integer_type(), {std::move(*lhs), std::move(*rhs)})})});	^(e2e|negative)_overflow_builtins$
overflow-builtin-operand-converted	clang/src/overflow_builtins.cpp	: integral_conversion(std::move(*value), type, operand, false));	: std::move(*value));	^(e2e|negative)_overflow_builtins$
overflow-builtin-bounded-flag	compiler/automation/src/arithmetic.cpp	stated = nonlinear_evidence(refuter_, binders_, *known, test);	stated = std::nullopt;	^(unit_arithmetic_test|e2e_overflow_builtins)$
overflow-builtin-quotient-flag	compiler/automation/src/arithmetic.cpp	stated = quotient_evidence(refuter_, binders_, *known, test);	stated = std::nullopt;	^e2e_overflow_builtins$
overflow-builtin-declaration	clang/src/overflow_builtins.cpp	|| !builtin_declaration(callee) ||	|| (false && !builtin_declaration(callee)) ||	^negative_overflow_builtins$
overflow-builtin-some-paths	clang/src/overflow_builtins.cpp	    if (!always_evaluated) {	    if (false && !always_evaluated) {	^negative_overflow_builtins$
overflow-builtin-automatic-object	clang/src/overflow_builtins.cpp	    if (!automatic(declaration)) {	    if (false && !automatic(declaration)) {	^negative_overflow_builtins$
overflow-builtin-operand-within	clang/src/overflow_builtins.cpp	        if (!within(*range, *target)) {	        if (false && !within(*range, *target)) {	^negative_overflow_builtins$
overflow-builtin-loop-write	clang/src/write_scan.cpp	builtin && clang_Cursor_isNull(builtin->object) == 0) {	builtin && false) {	^(e2e|negative)_overflow_builtins$
overflow-builtin-escape	clang/src/write_scan.cpp	if (clang_getCursorKind(address) != CXCursor_UnaryOperator) {	if (true || clang_getCursorKind(address) != CXCursor_UnaryOperator) {	^(e2e|negative)_overflow_builtins$
overflow-builtin-route-split	clang/src/control.cpp	        const bool routes = splits_routes(parts[0]);	        const bool routes = false;	^(e2e|negative)_overflow_builtins$
overflow-builtin-route-leaf	clang/src/control.cpp	if (route_effects) {	if (false) {	^(e2e|negative)_overflow_builtins$
overflow-builtin-statement-read	clang/src/nested_effects.cpp	use != Use::Other || clang_equalCursors(cursor, whole)	use != Use::Other	^(e2e|negative)_overflow_builtins$
overflow-builtin-representability-split	compiler/automation/src/boolean_cases.cpp	(k::is_comparison(primitive->op) || k::is_representability(primitive->op))	k::is_comparison(primitive->op)	^(e2e|negative)_overflow_builtins$
overflow-builtin-disjunction-split	compiler/automation/src/boolean_cases.cpp	if (std::holds_alternative<k::Or>(goal.node)) {	if (false && std::holds_alternative<k::Or>(goal.node)) {	^(e2e|negative)_overflow_builtins$
checked-call-flag	compiler/automation/src/arithmetic.cpp	if (auto exposed = by_overflow_premise(goal)) {	if (auto exposed = std::optional<k::ProofTerm>{}) {	^(e2e_checked|unit_arithmetic_test)$
bitvector-solver-hook	compiler/automation/src/evidence.cpp	if (auto words = bitvector_evidence(refuter, goal)) {	if (auto words = std::optional<kernel::ProofTerm>{}) {	^(e2e_bitvectors|unit_arithmetic_test)$
smt-solver-hook	compiler/automation/src/evidence.cpp	if (auto candidate = smt_evidence(refuter, goal))	if (auto candidate = std::optional<kernel::ProofTerm>{})	^(unit_smt_test|e2e_smt)$
smt-decision-motive	compiler/automation/src/smt.cpp	k::shift(goal, 1), std::move(*yes)	goal, std::move(*yes)	^unit_smt_test$
smt-input-budget	compiler/automation/src/smt.cpp	proposition_size(goal, max_nodes + 1) > max_nodes	proposition_size(goal, max_nodes + 1) > max_nodes + 1	^unit_smt_test$
bitvector-solver-width	compiler/automation/src/bitvectors.cpp	bits + width > kInputBits	bits + width >= kInputBits	^unit_arithmetic_test$
disjunction-split-stated-holding	compiler/automation/src/boolean_cases.cpp	literal == nullptr || literal->value != 1)	literal == nullptr)	^e2e_disjunction$
disjunction-computed-result	compiler/automation/src/boolean_cases.cpp	return &guard->lhs;	return nullptr;	^unit_arithmetic_test$
nullable-capability-route	clang/src/lowering.cpp	(!stated.nullable || std::ranges::contains(tested_not_null, parameter));	(true || std::ranges::contains(tested_not_null, parameter));	^(e2e|negative)_nullable_capabilities$
nullable-capability-route-direction	clang/src/control.cpp	if (!tested || tested->second != holds) {	if (!tested || tested->second == holds) {	^(e2e|negative)_nullable_capabilities$
nullable-capability-strict-callee	compiler/obligations/src/contracts_evaluation.cpp	candidate.place.root.id == passed->parameter && (!candidate.nullable || required.nullable) &&	candidate.place.root.id == passed->parameter &&	^(e2e|negative)_nullable_capabilities$
local-address-flag	vir/src/structure.cpp	literal->value != 0	literal->value == 0	^unit_vir_test$
local-address-root	vir/src/structure.cpp	read->place.root.kind != PlaceRoot::Kind::Local	read->place.root.kind == PlaceRoot::Kind::Deref	^unit_vir_test$
local-address-path	vir/src/structure.cpp	read->place.root.version != 0 || !read->place.path.empty()	read->place.root.version != 0	^unit_vir_test$
local-address-version	compiler/obligations/src/contracts_evaluation.cpp	binding->second->version != address->version	binding->second->version == address->version	^e2e_memory_capabilities$
local-address-extent	compiler/obligations/src/contracts_evaluation.cpp	require_bound(available);	require_bound(automatic ? kernel::Term::literal(kernel::kMathInteger, 2) : available);	^(e2e|negative)_memory_capabilities$
local-address-identity	clang/src/passed_objects.cpp	boolean_literal(false, argument), read_place(locals, *binding, argument)	boolean_literal(true, argument), read_place(locals, *binding, argument)	^e2e_memory_capabilities$
local-address-coverage	compiler/obligations/src/coverage_partial.hpp	if (address && !enough(kernel::Term::literal(kernel::kMathInteger, 1)))	if (address && !enough(kernel::Term::literal(kernel::kMathInteger, 0)))	^e2e_memory_capabilities$
nullable-argument-literal	clang/src/passed_objects.cpp	clang_getCursorKind(strip_parens(argument)) == CXCursor_CXXNullPtrLiteralExpr) {	true) {	^negative_verified_calls$
nullable-argument-observation	clang/src/passed_objects.cpp	Aggregate{{boolean_literal(true, argument)}}	Aggregate{{boolean_literal(false, argument)}}	^e2e_nullable_capabilities$
nullable-argument-only-guarded	compiler/obligations/src/contracts_evaluation.cpp	if (required.nullable && required.extent.empty() &&	if (required.extent.empty() &&	^negative_verified_calls$
nullable-argument-type	compiler/obligations/src/contracts_evaluation.cpp	*domain != callee.parameters[position]	*domain == callee.parameters[position]	^e2e_nullable_capabilities$
nullable-argument-field	compiler/obligations/src/contracts_evaluation.cpp	fields.size() != 1 || fields.front() != kernel::Type{kernel::kBoolean}	fields.size() == 1 || fields.front() != kernel::Type{kernel::kBoolean}	^e2e_nullable_capabilities$
nullable-argument-position	compiler/obligations/src/contracts_evaluation.cpp	kernel::predicate(kernel::Term::project(*domain, 0, arguments[position]), true)	kernel::predicate(kernel::Term::project(*domain, 0, arguments.front()), true)	^e2e_nullable_capabilities$
nullable-argument-coverage	compiler/obligations/src/coverage_values.hpp	++count; // VERIFIED-046. The guard must be inactive.	continue;	^e2e_nullable_capabilities$
nullable-argument-replay	compiler/obligations/src/coverage_partial.hpp	if (!bit || bit->value != 1 ||	if (!bit || bit->value != 0 ||	^e2e_nullable_capabilities$
nullable-capability-same-pointer	compiler/frontend/src/formal_projection.cpp	if (tested && named && *tested == *named) {	if (tested && named) {	^(e2e|negative)_nullable_capabilities$
nullable-capability-trusted-law	compiler/elaboration/src/elaborate_contracts.cpp	if (stated.nullable && origin == vir::CapabilityOrigin::TrustedLaw) {	if (false && stated.nullable && origin == vir::CapabilityOrigin::TrustedLaw) {	^(e2e|negative)_nullable_capabilities$
objc-words-any-dialect	compiler/frontend/src/objective_c.cpp	return dialect == Dialect::ObjectiveCpp && at.is_punctuator("@")	return (static_cast<void>(dialect), true) && at.is_punctuator("@")	^(unit_objective_cpp_recognition_test|negative_objective_cpp)$
objc-words-never	compiler/frontend/src/objective_c.cpp	bool objective_c_word(Dialect dialect, const Token& at, const Token& name) {	bool objective_c_word(Dialect dialect, const Token& at, const Token& name) { return false;	^(unit_objective_cpp_recognition_test|e2e_objective_cpp)$
objc-other-language-verified	compiler/driver/src/driver.cpp	if (input.language == Language::Unsupported) {	if (false && input.language == Language::Unsupported) {	^negative_objective_cpp$
objc-runtime-overlay	compiler/driver/src/arguments.cpp	arguments.push_back(language == Language::ObjectiveCpp && !overlay.empty() ? options.arguments[index]	arguments.push_back(false ? options.arguments[index]	^e2e_objective_cpp$
objc-refusals-off	clang/src/bridge.cpp	if (request.objective_c) {	if (false && request.objective_c) {	^negative_objective_c_in_checked_code$
objc-analysis-language	compiler/driver/src/pipeline.cpp	parse_request.objective_c = request.language == Language::ObjectiveCpp;	parse_request.objective_c = false;	^negative_objective_c_in_checked_code$
objc-message-send-named	clang/src/objective_c.cpp	return Construct{"an Objective-C message send", kDispatch};	return std::nullopt;	^negative_objective_c_in_checked_code$
objc-held-by-records	clang/src/objective_c.cpp	found.held = found.scan->find(clang_getCursorType(field), found.depth + 1).held;	found.held = (static_cast<void>(field), Held::None);	^negative_objective_c_in_checked_code$
objc-types-unchecked	clang/src/objective_c.cpp	if (const Found found = scan.find(*type); found.held != Held::None) {	if (const Found found = scan.find(*type); false && found.held != Held::None) {	^negative_objective_c_in_checked_code$
objc-clause-probe-parameters-skipped	clang/src/objective_c.cpp	if (std::ranges::find(clause_probes, take(clang_getCursorSpelling(function))) == clause_probes.end()) {	if (false && std::ranges::find(clause_probes, take(clang_getCursorSpelling(function))) == clause_probes.end()) {	^negative_objective_c_in_checked_code$
objc-clause-probe-parameters-repeated	clang/src/objective_c.cpp	if (clang_getCursorKind(cursor) == CXCursor_ParmDecl &&	if (false && clang_getCursorKind(cursor) == CXCursor_ParmDecl &&	^negative_objective_c_in_checked_code$
objc-interface-identity	compiler/driver/src/interface_io.cpp	configuration.language = mode->identity();	configuration.language = mode->name();	^negative_objective_cpp_interfaces$
objc-runtime-any	compiler/driver/src/target.cpp	if (std::ranges::find(kRuntimes, runtime_kind(*runtime)) == kRuntimes.end()) {	if (false && std::ranges::find(kRuntimes, runtime_kind(*runtime)) == kRuntimes.end()) {	^negative_objective_cpp_interfaces$
objc-semantics-runtime-only	compiler/driver/src/target.cpp	return option.starts_with("-fobjc-") || option.starts_with("-fno-objc-") || option.starts_with("-fblocks") ||	return option.starts_with("-fobjc-runtime=") || option.starts_with("-fblocks") ||	^negative_objective_cpp_interfaces$
objc-mixed-languages	compiler/driver/src/driver.cpp	if (languages.size() > 1) {	if (false) {	^negative_objective_cpp_interfaces$
library-model-standard	resource/models/src/configuration.cpp	const std::optional<std::uint32_t> value = cplusplus.has_value() ? decimal(*cplusplus) : std::nullopt;	const std::optional<std::uint32_t> value = std::optional<std::uint32_t>(201703U);	^unit_resource_models_test$
library-model-release-bounds	resource/models/src/configuration.cpp	!release.has_value() || *release < oldest || *release > newest	!release.has_value() || oldest > newest	^unit_resource_models_test$
library-model-two-libraries	resource/models/src/configuration.cpp	if (gnu && llvm) {	if (false) {	^unit_resource_models_test$
library-model-debug-mode	resource/models/src/configuration.cpp	if (macros.glibcxx_debug.has_value()) {	if (false) {	^unit_resource_models_test$
library-model-string-abi	resource/models/src/configuration.cpp	if (macros.glibcxx_cxx11_abi != std::optional<std::string>("1")) {	if (false) {	^unit_resource_models_test$
library-model-stable-abi	resource/models/src/configuration.cpp	if (macros.libcpp_abi_version != std::optional<std::string>("1")) {	if (false) {	^unit_resource_models_test$
library-model-span-standard	resource/models/src/catalog.cpp	if (rank(configuration.standard) < rank(Standard::Cxx20)) {	if (false) {	^unit_resource_models_test$
library-model-boolean-vector	resource/models/src/catalog.cpp	if (specialization.boolean_vector) {	if (false) {	^unit_resource_models_test$
library-model-scalar-element	resource/models/src/catalog.cpp	if (!specialization.scalar_element) {	if (false) {	^unit_resource_models_test$
library-model-unique-array	resource/models/src/catalog.cpp	if (specialization.array_object) {	if (false) {	^unit_resource_models_test$
library-model-identity-release	resource/models/src/catalog.cpp	std::to_string(configuration.release);	std::string();	^unit_resource_models_test$
resource-contract-share-excess	compiler/obligations/src/resource_contract.cpp	const auto [held, fresh] = totals.try_emplace(each.place, each.permission);	const auto [held, fresh] = std::pair{totals.try_emplace(each.place, each.permission).first, true};	^unit_resource_lowering_test$
resource-contract-authority-once	compiler/obligations/src/resource_contract.cpp	if (authority[other].first == authority[index].first) {	if (false) {	^unit_resource_lowering_test$
resource-contract-never-mints	compiler/obligations/src/resource_contract.cpp	if (std::ranges::none_of(summary.pre.releases,	if (false && std::ranges::none_of(summary.pre.releases,	^unit_resource_lowering_test$
resource-contract-guarded-capability-only	compiler/obligations/src/resource_contract.cpp	if (!capability(clause.kind) || !clause.extents.empty()) {	if (false) {	^unit_resource_lowering_test$
resource-contract-borrows-region	compiler/obligations/src/resource_contract.cpp	const bool unites = postcondition ? clause.kind == Kind::Borrows	const bool unites = postcondition ? false	^unit_resource_lowering_test$
resource-contract-share-version-kept	compiler/obligations/src/resource_contract.cpp	share.first->extents == clause.extents;	true;	^unit_resource_lowering_test$
resource-contract-result-after-ghosts	compiler/obligations/src/resource_contract.cpp	summary.normal.facts.push_back(kernel::shift(guarantee, static_cast<std::uint32_t>(lowering.ghosts.size()),	summary.normal.facts.push_back(kernel::shift(guarantee, static_cast<std::uint32_t>(0),	^unit_resource_lowering_test$
resource-call-chunk-meets	compiler/obligations/src/resource_call.cpp	|| chunk.footprint == checked) && meets(chunk, required);	|| chunk.footprint == checked) && (meets(chunk, required) || true);	^unit_resource_lowering_test$
resource-call-footprint-exact	compiler/obligations/src/resource_call.cpp	return (chunk.footprint == *wanted || chunk.footprint == checked) && meets(	return (chunk.footprint == *wanted || chunk.footprint == checked || true) && meets(	^unit_resource_lowering_test$
resource-call-one-allocation	compiler/obligations/src/resource_call.cpp	(instantiation.regions[region] != held->region || instantiation.generations[region] != held->generation)) {	(false)) {	^unit_resource_lowering_test$
resource-call-live-held	compiler/obligations/src/resource_call.cpp	return chunk.footprint == *wanted && chunk.state != ObjectState::Absent;	return chunk.footprint == *wanted;	^unit_resource_lowering_test$
resource-exit-halves-to-share	compiler/obligations/src/resource_call_steps.cpp	for (std::uint32_t done = 0; halvings.has_value() && done < *halvings; ++done) {	for (std::uint32_t done = 0; false && done < *halvings; ++done) {	^unit_resource_contract_calls_test$
resource-exit-gives-up-other-half	compiler/obligations/src/resource_call_steps.cpp	if (!apply(function, current, resource::DropChunk{last}, steps)) {	if (false) {	^unit_resource_contract_calls_test$
resource-exit-share-exact	compiler/obligations/src/resource_call_steps.cpp	if (*halved == share) {	if (true) {	^unit_resource_contract_calls_test$
resource-member-contents-named	clang/src/resource_arrays.cpp	if (names) {	if (false) {	^unit_resource_contents_test$
resource-member-contents-split	clang/src/resource_arrays.cpp	if (literal && (names || before == resource::ObjectState::Indeterminate)) {	if (literal && before == resource::ObjectState::Indeterminate) {	^unit_resource_contents_test$
resource-member-contents-of-members	clang/src/resource_arrays.cpp	value.has_value() && place.member && place.object->storage	value.has_value() && place.object->storage	^unit_resource_contents_test$
resource-member-contents-automatic	clang/src/resource_arrays.cpp	place.member && place.object->storage == resource::StorageKind::Automatic;	place.member;	^unit_resource_member_functions_test$
resource-member-contents-forwarded	clang/src/resource_places.cpp	return write_element(place, at, value);	return write_element(place, at);	^unit_resource_contents_test$
resource-member-contents-across-call	clang/src/resource_contents.cpp	passed.push_back(run.version);	static_cast<void>(run);	^unit_resource_contract_calls_test$
certificate-text-canonical	compiler/artifact/src/certificate_read.cpp	if (write_certificate(*certificate) != text) {	if (false) {	^unit_certificate_text_test$|^e2e_resource_recheck$
certificate-text-version	compiler/artifact/src/certificate_read.cpp	if (*version != kCertificateVersion) {	if (false) {	^unit_certificate_text_test$
certificate-text-number-list-bound	compiler/artifact/src/certificate_reader.hpp	if (read.size() == resource::kMaxVariables) {	if (false) {	^unit_certificate_text_test$
certificate-evidence-refused-names-nothing	compiler/artifact/src/certificate_evidence.cpp	if (rechecked.refused.has_value() || rechecked.obligations.size() != document.obligations.size()) {	if (rechecked.obligations.size() != document.obligations.size()) {	^unit_certificate_text_test$
certificate-evidence-assumption-unproven	compiler/artifact/src/certificate_evidence.cpp	case RecheckStatus::Trusted:	case RecheckStatus::Trusted: entry.status = resource::EvidenceEntry::Status::Proven; break;	^unit_certificate_text_test$
certificate-evidence-premises-named	compiler/artifact/src/certificate_evidence.cpp	entry.premises.push_back(premise.name);	(void)premise;	^unit_certificate_text_test$
recheck-resource-verdict-exit	tools/cppl-recheck/main.cpp	return verdict.assurance != cppl::resource::Assurance::Rejected;	return true;	^e2e_resource_recheck$
recheck-resource-catalog-passed	compiler/artifact/src/certificate_evidence.cpp	return resource::check(certificate, certificate_evidence(text, *document, rechecked), library_catalog(certificate));	return resource::check(certificate, certificate_evidence(text, *document, rechecked));	^unit_certificate_text_test$
recheck-resource-catalog-asserted-only	compiler/artifact/src/certificate_evidence.cpp	if (imported.origin != resource::SummaryOrigin::Asserted) {	if (false) {	^unit_certificate_text_test$
recheck-resource-catalog-bound-configuration	compiler/artifact/src/certificate_evidence.cpp	return resource::models::library_summaries(certificate.binding.configuration, keys);	return resource::models::library_summaries(resource::models::configuration_component(keys.empty() ? resource::models::Configuration{} : keys.front().configuration), keys);	^unit_certificate_text_test$
resource-boundary-include-own-directory	tests/architecture/resource_boundary.sh	[[ "$included" =~ ^[a-z_]+\.hpp$ ]] && [ -f "$directory/$included" ] && [ ! -L "$directory/$included" ]	[[ "$included" =~ ^[a-z_]+\.hpp$ ]]	^architecture_resource_boundary_fixtures$
resource-boundary-include-no-link	tests/architecture/resource_boundary.sh	 && [ ! -L "$directory/$included" ]; then	; then	^architecture_resource_boundary_fixtures$
bind-object-digest-compared	compiler/driver/src/link_binding.cpp	file.digest == recorded.objects.front().digest) {	true) {	^negative_link_binding$
bind-relied-held	compiler/driver/src/link_binding.cpp	if (!holds.contains({record.symbol, record.entry.to_hex()})) {	if (false) {	^negative_link_binding$
bind-relied-recorded	compiler/driver/src/link_binding.cpp	records.push_back(artifact::Dependency{imported.symbol, imported.entry});	(void)imported.symbol;	^(e2e|negative)_link_binding$
bind-symbol-defined	compiler/driver/src/link_binding.cpp	const auto defined = bound.symbols.find(entry.linkage);	const auto defined = bound.symbols.begin();	^negative_(link|library)_binding$
bind-symbol-strong-at-link	compiler/driver/src/link_binding.cpp	if (defined->second != Definition::Strong) {	if (false) {	^negative_link_binding$
bind-interposition	compiler/driver/src/link_binding.cpp	if (other != record.input && (*inputs)[other].symbols.contains(record.entry->linkage)) {	if (false) {	^negative_link_binding$
bind-response-file	compiler/driver/src/link_binding.cpp	if (argument.starts_with('@')) {	if (false) {	^negative_link_binding$
bind-forwarded-option	compiler/driver/src/link_binding.cpp	if (const auto unsupported = unsupported_linker_argument(options)) {	if (const auto unsupported = unsupported_linker_argument(options); unsupported && options.arguments.empty()) {	^negative_one_step_link$
bind-link-script	compiler/driver/src/link_binding.cpp	option.starts_with("-T") || option.starts_with("-Xarch_")	option.starts_with("-Xarch_")	^negative_link_binding$
bind-weak-replacement	compiler/driver/src/link_binding.cpp	(*inputs)[*input].checked = true;	(*inputs)[*input].checked = false;	^negative_link_binding$
bind-weak-compiled	compiler/driver/src/link_binding.cpp	own != compiled.end(),	false,	^negative_one_step_link$
interface-abi-compare	compiler/driver/src/interface_io.cpp	if (!same_target_abi(recorded, current))	if (false && !same_target_abi(recorded, current))	^negative_analysis_target$
interface-abi-convention	compiler/driver/src/target.cpp	{"-target-abi", "-mfloat-abi",	{"-unused-target-abi", "-mfloat-abi",	^negative_analysis_target$
interface-abi-layout	compiler/driver/src/target.cpp	"-fpack-struct=",	"-unused-pack-struct=",	^negative_analysis_target$
bind-object-abi	compiler/driver/src/link_binding.cpp	if (!same_target_abi(prior, recorded->configuration)) {	if (false && !same_target_abi(prior, recorded->configuration)) {	^negative_analysis_target$
bind-strong-only-recorded	compiler/driver/src/link_binding.cpp	if (found == defined->end() || found->second != Definition::Strong) {	if (found == defined->end()) {	^e2e_link_binding$|^negative_link_binding_formats$
bind-strong-is-text	compiler/driver/src/native_files.cpp	symbol->type == 'T' ? Definition::Strong : Definition::Replaceable	Definition::Strong	^negative_link_binding_formats$
bind-emit-needs-object	compiler/driver/src/link_binding.cpp	if (argument == "-S" || argument == "-fsyntax-only") {	if (false) {	^negative_link_binding$
bind-emit-needs-compile	compiler/driver/src/link_binding.cpp	if (!compiles) {	if (false && (!compiles)) {	^negative_link_binding$
bind-link-validated	compiler/driver/src/driver.cpp	if (!options.passthrough && options.inputs.empty() && !options.compile_only &&	if (false && !options.passthrough && options.inputs.empty() && !options.compile_only &&	^negative_link_binding$
bind-link-beside-verbose	compiler/driver/src/options.cpp	constexpr std::array<std::string_view, 10> kPassthroughOptions = {"-E",	constexpr std::array<std::string_view, 11> kPassthroughOptions = {"-v", "-E",	^negative_link_binding$|^unit_driver_options_test$
bind-call-symbol	compiler/obligations/src/contracts.cpp	if (recorded->entry.linkage != function.linkage_name) {	if (false) {	^negative_link_binding$|^negative_interface_fields$
bind-identity-covers-symbol	compiler/artifact/src/interface.cpp	hasher.update_field(entry.linkage);	(void)entry.linkage;	^unit_interface_test$
bind-entry-object-named	compiler/artifact/src/interface_binding.cpp	if (!named) {	if (false && (!named)) {	^unit_interface_test$|^negative_interface_fields$
bind-unit-names-one-object	compiler/artifact/src/interface_binding.cpp	if (!recorded.library.has_value() && count != 1) {	if (false) {	^unit_interface_test$
bind-reliance-conditional-json	compiler/driver/src/trust_report.cpp	json.string(summary.imports.empty() ? "none_relied" : "conditional");	json.string("none_relied");	^unit_trust_report_test$|^e2e_link_binding$
bind-reliance-conditional-text	compiler/driver/src/trust_report_text.cpp	std::cout << "Implementation binding:      conditional; " << summary.imports.size()	std::cout << "Implementation binding:      established; " << summary.imports.size()	^e2e_link_binding$|^e2e_v1_sweep$
resource-unmodeled-statement-refused	clang/src/resource_lowering.cpp	    return std::unexpected(resource_unmodeled(statement, "statement"));	    return {};	^unit_resource_program_test$
resource-unmodeled-expression-refused	clang/src/resource_values.cpp	    return std::unexpected(resource_unmodeled(expression, "expression"));	    return Value{kernel::Term::literal(kernel::kBoolean, 0), kernel::kBoolean};	^unit_resource_program_test$
resource-unexposed-operand	clang/src/resource_values.cpp	if (!bridge::implicit_operand(expression).has_value()) {	if (false) {	^unit_resource_program_test$
resource-unexposed-value	clang/src/resource_values.cpp	if (scalar && bridge::value_initialization(expression)) {	if (scalar) {	^unit_resource_program_test$
resource-scope-end-on-exit	clang/src/resource_lowering.cpp	        if (Done left = leave_scopes(keep, at); !left) {	        if (Done left = ((void)at, Done{}); !left) {	^unit_resource_program_test$
resource-jump-ends-scopes	clang/src/resource_lowering.cpp	    const std::size_t scopes = loops_.back().scopes;	    const std::size_t scopes = state_.scopes.size();	^unit_resource_program_test$
resource-join-version	clang/src/resource_lowering.cpp	        if (!agree) {	        if (false && !agree) {	^unit_resource_program_test$
resource-loop-head-versions	clang/src/resource_lowering.cpp	    for (Live& live : state_.live) {	    for (Live& live : std::vector<Live>{}) {	^unit_resource_program_test$
resource-short-circuit-route	clang/src/resource_values.cpp	            open_ = both ? first->when_true : first->when_false;	            open_ = both ? first->when_false : first->when_true;	^unit_resource_program_test$
resource-assignment-inside-refused	clang/src/resource_values.cpp	        return std::unexpected(modifies_inside(expression, "an assignment"));	        return value_of(operands[1], depth + 1);	^unit_resource_program_test$
resource-increment-inside-refused	clang/src/resource_values.cpp	        return std::unexpected(modifies_inside(expression, "an increment or a decrement"));	        return value_of(operands[0], depth + 1);	^unit_resource_program_test$
resource-fall-off-refused	clang/src/resource_lowering.cpp	if (reachable() && returns_value_ && !main) {	if (false && reachable() && returns_value_ && !main) {	^unit_resource_program_test$
resource-not-automatic-refused	clang/src/resource_lowering.cpp	    if ((storage != CX_SC_None && storage != CX_SC_Auto) || clang_getCursorTLSKind(variable) != CXTLS_None) {	    if (false && ((storage != CX_SC_None && storage != CX_SC_Auto) || clang_getCursorTLSKind(variable) != CXTLS_None)) {	^unit_resource_program_test$
resource-proof-only-declaration-refused	clang/src/resource_lowering.cpp	    if (!prefix_.empty() && name.starts_with(prefix_)) {	    if (false && !prefix_.empty() && name.starts_with(prefix_)) {	^unit_resource_program_test$
resource-statement-definition-place	clang/src/resource_statement.cpp	contract.definition = bridge::presumed_location(clang_getCursorLocation(definition));	contract.definition = function.location;	^unit_resource_program_test$
resource-summary-one-definition	compiler/driver/src/resource_contracts.cpp	if (!(first.definition == other.definition) || first.parameters != other.parameters ||	if (first.parameters != other.parameters ||	^unit_resource_contracts_derive_test$
resource-summary-one-statement	compiler/driver/src/resource_contracts.cpp	if (stated_clauses(first) != stated_clauses(other)) {	if (false && stated_clauses(first) != stated_clauses(other)) {	^unit_resource_contracts_derive_test$
termination-evidence-one-definition	compiler/driver/src/termination_evidence.cpp	} else if (!(defined_at(*found) == defined_at(function))) {	} else if (false && !(defined_at(*found) == defined_at(function))) {	^unit_termination_evidence_test$
library-summary-pin-taken	resource/models/src/container.cpp	made.pre.guarded.push_back(pin_of(parts.elements));	static_cast<void>(pin_of(parts.elements));	^unit_resource_summaries_test$
library-summary-fresh-region	resource/models/src/container.cpp	made.region = layout.fresh();	made.region = RegionVar{1};	^unit_resource_summaries_test$
library-summary-read-half	resource/models/src/container.cpp	const Fraction permission = reads_only ? kHalf : Fraction::whole();	const Fraction permission = Fraction::whole();	^unit_resource_summaries_test$
library-summary-begin-nonempty	resource/models/src/container.cpp	made.preconditions.push_back(below(integer(0), n)); // an empty vector may hold no storage	static_cast<void>(n);	^unit_resource_summaries_test$
library-summary-string-characters	resource/models/src/container.cpp	if (string && addresses_characters(key.operation)) {	if (false && string && addresses_characters(key.operation)) {	^unit_resource_summaries_test$
library-summary-pop-back-keeps	resource/models/src/container.cpp	hold(made.normal.state, rest, Fraction::whole());	replace(rest.size);	^unit_resource_summaries_test$
library-summary-unique-engaged	resource/models/src/owning.cpp	if ((key.operation == O::Dereference || key.operation == O::Arrow) && key.object != Holding::Engaged) {	if (false) {	^unit_resource_summaries_test$
library-summary-unique-destroys	resource/models/src/owning.cpp	made.pre.guarded.push_back(owning(owned, region, layout.version()));	static_cast<void>(owning(owned, region, layout.version()));	^unit_resource_summaries_test$
library-summary-unique-throwing	resource/models/src/owning.cpp	if (exit == Exit::Replaced) {	if (false) {	^unit_resource_summaries_test$
library-summary-iterator-live	resource/models/src/view.cpp	made.live.push_back(span_of(region, lo, hi));	static_cast<void>(span_of(region, lo, hi));	^unit_resource_summaries_test$
library-summary-span-live	resource/models/src/view.cpp	made.live.push_back(range_of(view)); // the element is reached only while the view is alive	static_cast<void>(range_of(view));	^unit_resource_summaries_test$
library-summary-array-leaves	resource/models/src/view.cpp	if (key.extent == 0 || key.object_leaves != key.extent) {	if (key.extent == 0) {	^unit_resource_summaries_test$
library-summary-exit-unchanged	resource/models/src/build.cpp	return statement.on_exception == OnException::Unchanged ? Exit::Unchanged : Exit::Replaced;	return false && statement.on_exception == OnException::Unchanged ? Exit::Unchanged : Exit::Replaced;	^unit_resource_summaries_test$
library-summary-namespace	resource/models/src/summaries.cpp	if (key.symbol.starts_with("c:@N@std@")) {	if (true) {	^unit_resource_summaries_test$
library-summary-zero-leaves	resource/models/src/summaries.cpp	if (key.object_leaves == 0) {	if (false) {	^unit_resource_summaries_test$
library-summary-exact-identity	resource/models/src/summaries.cpp	if (!written.has_value() || *written != implementation) {	if (!written.has_value()) {	^unit_resource_summaries_test$
library-summary-catalog-configuration	resource/models/src/summaries.cpp	if (key.configuration != *configuration) {	if (false) {	^unit_resource_summaries_test$
library-summary-catalog-component-once	resource/models/src/summaries.cpp	return count == 1 ? found : std::nullopt;	return count == 1 || true ? found : std::nullopt;	^unit_resource_summaries_test$
library-summary-guard-pointer	resource/models/src/summaries.cpp	return guard.provenance.pointer == guard.pointer && within(guard.provenance, scope) &&	return within(guard.provenance, scope) &&	^unit_resource_summaries_test$
library-model-unit-configuration-read	compiler/driver/src/profile_domain.cpp	domain.libraries.push_back(library_models(options, input));	static_cast<void>(library_models(options, input));	^e2e_library_model_configuration$
library-model-unit-refusal-reported	compiler/driver/src/profile_domain.cpp	bound.refusal = configuration.error();	static_cast<void>(configuration.error());	^e2e_library_model_configuration$
library-model-unit-binding	compiler/driver/src/profile_domain.cpp	bound.binding = resource::models::configuration_component(*configuration);	bound.binding = bound.configuration;	^e2e_library_model_configuration$
library-model-unit-own-macros	compiler/driver/src/target.cpp	"-dM", path});	"-dM", "/dev/null"});	^e2e_library_model_configuration$
linkage-one-declaration-unread	compiler/frontend/src/recognizer.cpp	if (index >= 2 && tokens[index - 1].kind == TokenKind::StringLiteral && tokens[index - 2].is_identifier("extern")) {	if (false && index >= 2 && tokens[index - 1].kind == TokenKind::StringLiteral && tokens[index - 2].is_identifier("extern")) {	^(e2e_objective_cpp_c_linkage|negative_linkage_specification)$
linkage-extension-attribute-unread	compiler/frontend/src/recognizer.cpp	return specifier ? scan - 1 : index;	return (static_cast<void>(specifier), index);	^(e2e_objective_cpp_c_linkage|negative_linkage_specification)$
linkage-before-erased-unseen	compiler/frontend/src/recognizer.cpp	if ((tokens[at].is_identifier("extern") && at + 1 < index && tokens[at + 1].kind == TokenKind::StringLiteral) ||	if ((false && tokens[at].is_identifier("extern") && at + 1 < index && tokens[at + 1].kind == TokenKind::StringLiteral) ||	^negative_linkage_specification$
linkage-before-erased-accepted	compiler/frontend/src/recognizer_scan.cpp	if (!linkage_or_attribute_before(tokens, keyword)) {	if (true || !linkage_or_attribute_before(tokens, keyword)) {	^negative_linkage_specification$
erased-prefix-specifiers	compiler/frontend/src/recognizer_scan.cpp	specifiers_start(tokens, keyword) == keyword &&	true &&	^negative_linkage_specification$
erased-prefix-template	compiler/frontend/src/recognizer_scan.cpp	&& !template_header_start(tokens, keyword)	&& true	^negative_linkage_specification$
ghost-prefix-refused	compiler/frontend/src/recognizer_settle.cpp	if (refused_prefix(written.keyword, "a ghost declaration"))	if (false && refused_prefix(written.keyword, "a ghost declaration"))	^negative_linkage_specification$
linkage-attribute-as-declarator	compiler/frontend/src/recognizer_declarators.cpp	"__attribute__", "__declspec"});	"__declspec"});	^e2e_objective_cpp_c_linkage$
objc-report-scope-unstated	compiler/driver/src/trust_report_text.cpp	for (const auto& unit : summary.objective_cpp_units) {	if (summary.objective_cpp_units.empty()) for (const auto& unit : summary.objective_cpp_units) {	^e2e_objective_cpp$
resource-certificate-plan-per-node	compiler/obligations/src/resource_certificate.cpp	        if (plan_.size() != count) {	        if (false) {	^unit_resource_certificate_test$
resource-certificate-meetings	compiler/obligations/src/resource_certificate.cpp	            meets_[node] = node == 0 || arrivals[node] > 1 ||	            meets_[node] = node == 0 ||	^unit_resource_certificate_test$
resource-certificate-every-node	compiler/obligations/src/resource_certificate.cpp	        if (!std::ranges::all_of(done, [](bool value) { return value; })) {	        if (false) {	^unit_resource_certificate_test$
resource-certificate-meeting-objects	compiler/obligations/src/resource_certificate.cpp	        if (whole_planned != whole_arriving) {	        if (false && whole_planned != whole_arriving) {	^unit_resource_certificate_test$
resource-certificate-meeting-facts	compiler/obligations/src/resource_certificate.cpp	            if (live(fact.region)) {	            if (true) {	^unit_resource_certificate_test$
resource-certificate-forget	compiler/obligations/src/resource_certificate.cpp	                    wanted->state == resource::ObjectState::Indeterminate) {	                    wanted->state == resource::ObjectState::Absent) {	^unit_resource_certificate_test$
resource-certificate-revise	compiler/obligations/src/resource_certificate.cpp	                } else if (chunks[index].version != wanted->version) {	                } else if (false) {	^unit_resource_certificate_test$
resource-saved-value-type	resource/src/check_rules.cpp	if (!(function_.logical[saved.value] == function_.logical[target.value])) {	if (false && !(function_.logical[saved.value] == function_.logical[target.value])) {	^unit_resource_erasure_test$
resource-saved-result-type	resource/src/check_call.cpp	if (!(function_.logical[saved.value] == function_.logical[result.value])) {	if (false && !(function_.logical[saved.value] == function_.logical[result.value])) {	^unit_resource_erasure_test$
resource-unhold-named-contents	resource/src/check_stored.cpp	if (contents_of(facts, stored.holder.version)) {	if (false && contents_of(facts, stored.holder.version)) {	^unit_resource_stored_rules_test$
resource-intrinsic-profile-gate	compiler/frontend/src/projection.cpp	contract_clause && options.profile != source::MemoryProfile::Ordinary, &syntax,	contract_clause, &syntax,	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
resource-intrinsic-contract-only	compiler/frontend/src/projection.cpp	{contract_clause && options.profile	{(static_cast<void>(contract_clause), true) && options.profile	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
resource-intrinsic-unqualified	compiler/frontend/src/formal_projection.cpp	(tokens[at - 1].is_punctuator("::") || tokens[at - 1].is_punctuator(".") ||	(tokens[at - 1].is_punctuator(".") ||	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
resource-intrinsic-arity	compiler/frontend/src/formal_projection.cpp	if (!operands.has_value() || operands->size() != found->arity) {	if (!operands.has_value()) {	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
resource-intrinsic-top-level-conjunct	compiler/frontend/src/formal_projection.cpp	if (states_intrinsic(left.shape) || states_intrinsic(right.shape)) {	if (false) {	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
resource-intrinsic-guarded-capability-only	compiler/frontend/src/formal_projection.cpp	if (tested && is_intrinsic(right.shape.kind)) {	if (false) {	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
resource-intrinsic-guarded-one-object	compiler/frontend/src/formal_projection.cpp	if (!(named && *named == *tested)) {	if (!named) {	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
resource-intrinsic-quantifier	compiler/frontend/src/formal_projection.cpp	if (context.intrinsics && states_intrinsic(body.shape)) {	if (false) {	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
resource-intrinsic-inside-expression	compiler/frontend/src/formal_projection.cpp	if (const std::size_t at = nested_intrinsic(tokens, begin, end); at != end) {	if (const std::size_t at = nested_intrinsic(tokens, begin, end); false && at != end) {	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
resource-intrinsic-bridge-capability-kind	clang/src/formal.cpp	if (!source::is_memory_capability(kind)) {	if (false) {	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
resource-intrinsic-bridge-capability-shape	clang/src/formal.cpp	shape.kind == source::ProjectionKind::NullableCapability || is_intrinsic(shape.kind);	shape.kind == source::ProjectionKind::NullableCapability;	^(unit_resource_intrinsics_projection_test|negative_resource_intrinsics)$
objc-unit-words-unread	compiler/driver/src/driver.cpp	request.objective_c_words = reads_objective_c(input);	request.objective_c_words = false;	^e2e_objective_cpp$
objc-unit-words-as-cpp	compiler/driver/src/pipeline.cpp	const bool objective_c = request.language == Language::ObjectiveCpp || request.objective_c_words;	const bool objective_c = request.language == Language::ObjectiveCpp;	^e2e_objective_cpp$
bind-library-digest-compared	compiler/driver/src/link_binding.cpp	recorded.library.has_value() ? library && file.digest == recorded.library->digest	recorded.library.has_value() ? library	^negative_library_binding$
bind-archive-member-named	compiler/driver/src/link_binding.cpp	if (!named) {	if (false && (!named)) {	^negative_library_binding$
bind-macho-interpose	compiler/driver/src/native_files.cpp	(flags & 0xFFU) == 0x0DU || section.starts_with	(flags & 0xFFU) == 0x0EU && section.starts_with	^negative_link_binding_formats$
bind-archive-redirect	compiler/driver/src/link_binding.cpp	const auto member_kind = native_kind(member.copy);	const std::expected<NativeKind, std::string> member_kind = NativeKind::Object;	^negative_link_binding_formats$
bind-archive-member-bound	compiler/driver/src/link_binding.cpp	if (bound == members.end()) {	if (false && (bound == members.end())) {	^negative_library_binding$
bind-archive-member-defines	compiler/driver/src/link_binding.cpp	if (defined == member_symbols[index].end() || defined->second != Definition::Strong) {	if (false && (defined == member_symbols[index].end() || defined->second != Definition::Strong)) {	^negative_library_binding$
bind-archive-member-alone	compiler/driver/src/link_binding.cpp	if (other != index && member_symbols[other].contains(entry.linkage)) {	if (false && (other != index && member_symbols[other].contains(entry.linkage))) {	^negative_library_binding$
bind-unexported-shared-only	compiler/driver/src/link_binding.cpp	if (bound.file.kind != NativeKind::SharedLibrary) {	if (false && (bound.file.kind != NativeKind::SharedLibrary)) {	^negative_library_binding$
bind-unexported-not-called	compiler/obligations/src/contracts.cpp	if (!recorded->entry.exported) {	if (false && (!recorded->entry.exported)) {	^negative_library_binding$
bind-unexported-written	compiler/artifact/src/interface.cpp	if (!entry.exported) {	if (false && (!entry.exported)) {	^unit_interface_test$|^e2e_library_binding$
bind-unexported-read	compiler/artifact/src/interface.cpp	entry.exported = !unexported->has_value();	entry.exported = true;	^unit_interface_test$|^negative_library_binding$
bind-unexported-needs-library	compiler/artifact/src/interface_binding.cpp	if (!entry.exported && !recorded.library.has_value()) {	if (false && (!entry.exported && !recorded.library.has_value())) {	^unit_interface_test$
bind-library-built	compiler/driver/src/library_binding.cpp	if (!shared && !archive) {	if (false && (!shared && !archive)) {	^negative_library_binding$
bind-library-one-kind	compiler/driver/src/library_binding.cpp	if (shared && archive) {	if (false && (shared && archive)) {	^negative_library_binding$
bind-library-imports-needed	compiler/driver/src/driver.cpp	if (!written || options.import_interfaces.empty()) {	if (!written) {	^negative_library_binding$
bind-library-unit-is-object	compiler/driver/src/library_binding.cpp	if (binding.inputs[unit.input].kind != NativeKind::Object) {	if (false && (binding.inputs[unit.input].kind != NativeKind::Object)) {	^negative_library_binding$
bind-library-has-unit	compiler/driver/src/library_binding.cpp	return std::unexpected("no interface this command imports is bound to an object the library is built from");	return found;	^negative_library_binding$
bind-library-one-configuration	compiler/driver/src/library_binding.cpp	} else if (!same_configuration(found.units.front()->recorded.configuration, unit.recorded.configuration)) {	} else if (false && (!same_configuration(found.units.front()->recorded.configuration, unit.recorded.configuration))) {	^negative_library_binding$
bind-library-one-source-content	compiler/driver/src/library_binding.cpp	if (!added && !(known->second == source.digest)) {	if (false && (!added && !(known->second == source.digest))) {	^negative_library_binding$
bind-library-export-read	compiler/driver/src/library_binding.cpp	kept.exported = exported != file->exported.end() && exported->second == Definition::Strong;	kept.exported = true; (void)exported;	^(e2e|negative)_library_binding$
bind-library-relies-internal	compiler/driver/src/library_binding.cpp	if (!held.contains({record.symbol, record.entry.to_hex()})) {	if (true) {	^e2e_library_binding$
bind-weak-unlisted	compiler/driver/src/native_files.cpp	if (!not_weak->contains(name)) {	if (false && (!not_weak->contains(name))) {	^negative_link_binding_formats$
bind-vague-linkage-dropped	compiler/driver/src/pipeline.cpp	return function != nullptr && function->vague_linkage;	return function != nullptr && false;	^negative_link_binding_formats$
bind-vague-instantiation	clang/src/bridge.cpp	clang_Cursor_isFunctionInlined(cursor) != 0 || (primary.has_value() && !explicit_specialization);	clang_Cursor_isFunctionInlined(cursor) != 0;	^negative_link_binding_formats$
bind-explicit-specialization-bound	clang/src/bridge.cpp	clang_Cursor_isFunctionInlined(cursor) != 0 || (primary.has_value() && !explicit_specialization);	clang_Cursor_isFunctionInlined(cursor) != 0 || primary.has_value();	^(e2e|negative)_cross_tu$|^negative_link_binding_formats$
archive-index-first	compiler/driver/src/archive.cpp	return first && stream.skip(length);	return (first || true) && stream.skip(length);	^unit_archive_test$
archive-name-table-first	compiler/driver/src/archive.cpp	if (!first || !names.empty() || length > kMaxNameTableBytes) {	if (!names.empty() || length > kMaxNameTableBytes) {	^unit_archive_test$
lsp-buffer-language-unread	compiler/driver/src/buffer_compile.cpp	pipeline_request.language = input.language;	pipeline_request.language = Language::Cpp;	^lsp_fixtures_test$
lsp-buffer-interface-language-unread	compiler/driver/src/buffer_compile.cpp	detail::compared_configuration(clang, request.clang_arguments, input.language)	detail::compared_configuration(clang, request.clang_arguments)	^lsp_interfaces_test$
lsp-other-language-checked-as-cpp	compiler/driver/src/buffer_compile.cpp	pipeline_request.check_ordinary_cpp_with_clang = verifiable;	pipeline_request.check_ordinary_cpp_with_clang = true;	^lsp_fixtures_test$
lsp-other-language-verified	compiler/driver/src/buffer_compile.cpp	if (!verifiable) {	if (false) {	^lsp_fixtures_test$|^lsp_compile_commands_test$
lsp-build-language-dropped	src/lsp/src/compile_commands.cpp	flags.insert(flags.end(), selection.begin(), selection.end());	static_cast<void>(selection);	^lsp_compile_commands_test$
lsp-objective-c-runtime-dropped	src/lsp/src/compile_commands.cpp	"-fbracket-depth=", "-fobjc-runtime="});	"-fbracket-depth="});	^lsp_compile_commands_test$
law-import-premise	compiler/obligations/src/law_evidence.cpp	if (candidate->goal == premise.proposition && (same == nullptr || candidate->subject == premise.name)) {	if ((same == nullptr || candidate->subject == premise.name)) {	^e2e_law_exchange$
law-import-hypothesis	compiler/obligations/src/law_evidence.cpp	const auto inner = static_cast<std::uint32_t>(std::distance(found, recorded.assumptions.end()) - 1);	const auto inner = static_cast<std::uint32_t>(std::distance(found, recorded.assumptions.end()));	^e2e_law_exchange$
law-import-kernel	compiler/obligations/src/law_evidence.cpp	            if (!accepted) {	            if (false && !accepted) {	^e2e_law_exchange$
law-premises-propagated	compiler/obligations/src/generate_written_proofs.cpp	                        rests_on(premise, false);	                        (void)premise;	^(e2e_named_laws|e2e_law_exchange)$
law-premises-exported	compiler/obligations/src/law_exchange.cpp	premises.push_back(artifact::EvidencePremise{premise.name, premise.proposition});	(void)premise;	^e2e_law_exchange$
one-step-link-object	compiler/driver/src/one_step_link.cpp	linked[index] = object.string();	linked[index] = given;	^e2e_one_step_link$
one-step-response-file	compiler/driver/src/one_step_link.cpp	if (const std::optional<std::string> file = response_file(options)) {	if (const std::optional<std::string> file = response_file(options); false && file) {	^negative_one_step_link$
one-step-saved-object	compiler/driver/src/one_step_link.cpp	return saved_objects_problem(options);	(void)saved_objects_problem(options); return std::nullopt;	^negative_one_step_link$
one-step-output-spelling	compiler/driver/src/one_step_link.cpp	if (auto problem = output_spelling_problem(options)) {	if (auto problem = output_spelling_problem(options); false && problem) {	^negative_one_step_link$
one-step-driver	compiler/driver/src/driver.cpp	const bool one_step = detail::links_in_one_step(options);	const bool one_step = false && detail::links_in_one_step(options);	^(e2e_one_step_link|negative_one_step_link)$
one-step-trust-report	compiler/driver/src/trust_report.cpp	if (summary.link.has_value() && !summary.imports.empty()) {	if (false && summary.link.has_value() && !summary.imports.empty()) {	^(e2e_one_step_link|unit_trust_report_test)$
portable-canonical	compiler/artifact/src/portable.cpp	if (!expected.has_value() || *expected != text) {	if (!expected.has_value()) {	^(unit_proof_cache_test|e2e_law_exchange)$
proof-cache-dependency-index	compiler/artifact/src/proof_cache.cpp	hasher.update_u64(index);	hasher.update_u64(index * 0);	^(unit_proof_cache_test|e2e_proof_cache)$
applied-law-requirement	compiler/obligations/src/generate_propositions.cpp	if (law.required) {	if (false && law.required) {	^e2e_applied_laws$
applied-law-as-value	compiler/obligations/src/generate_propositions.cpp	if (const auto* application = law_application(expression, program))	if (const auto* application = law_application(expression, program); false && application)	^e2e_applied_laws$
negated-law-requirement	compiler/obligations/src/generate_propositions.cpp	return Specification{detail::requiring(operand->required, truth), std::move(operand->required),	return Specification{truth, std::nullopt,	^e2e_applied_laws$
class-law-template	compiler/frontend/src/recognizer_scan.cpp	if (scope_templates.back()) {	if (false && scope_templates.back()) {	^e2e_class_laws$
class-law-visibility	compiler/frontend/src/class_laws.cpp	if (law.owner.has_value() && law.owner->body == owner->body && law.range.span.offset <= offset &&	if (law.owner.has_value() && law.owner->body == owner->body && (true || law.range.span.offset <= offset) &&	^e2e_class_laws$
class-proof-owner	compiler/elaboration/src/elaborate_statements.cpp	declaration.owner.has_value() && declaration.owner->body == owner.body	declaration.owner.has_value() && (true || declaration.owner->body == owner.body)	^e2e_class_laws$
counterexample-object-key	compiler/automation/src/model.cpp	bool agree = same_key(first, second);	bool agree = true || same_key(first, second);	^unit_counterexample_test$
counterexample-other-object	compiler/automation/src/model_objects.cpp	if (answer == settles && !is_another(variable)) {	if (answer == settles && true) {	^unit_counterexample_test$
counterexample-certain-key	compiler/automation/src/model_values.cpp	if (is_certain(*at)) {	if (true || is_certain(*at)) {	^unit_counterexample_test$
counterexample-bound-left	compiler/automation/src/model.cpp	if (right)	if (false && right)	^unit_counterexample_test$
counterexample-bound-right	compiler/automation/src/model.cpp	if (left)	if (false && left)	^unit_counterexample_test$
counterexample-bound-square	compiler/automation/src/model.cpp	try_near(index, low);	try_near(index, 0);	^unit_counterexample_test$
counterexample-bound-factor	compiler/automation/src/model.cpp	kernel::divide(target, factor)	kernel::divide(target, factor + 2 * factor)	^unit_counterexample_test$
counterexample-bound-dividend	compiler/automation/src/model.cpp	try_near(0, q * *right);	try_near(0, q);	^unit_counterexample_test$
counterexample-bound-divisor	compiler/automation/src/model.cpp	try_near(1, kernel::divide(*left, q));	try_near(1, q);	^unit_counterexample_test$
counterexample-bound-overflow	compiler/automation/src/model.cpp	product(kernel::maximum_value(operation->type));	product(0);	^unit_counterexample_test$
one-step-binding-refused	compiler/driver/src/one_step_link.cpp	if (!binding.has_value()) {	if (!binding.has_value()) { return 0;	^negative_one_step_link$
lambda-end-body	clang/src/closure_lowering.cpp	end_body_of(frame, after);	if (false) end_body_of(frame, after);	^(e2e_lambda_statements|negative_lambdas)$
lambda-leave-loop	clang/src/closure_lowering.cpp	frames.resize(std::min(frames.size(), frame.loops_outside));	if (false) frames.resize(std::min(frames.size(), frame.loops_outside));	^(e2e_lambda_statements|negative_lambdas)$
lambda-leave-switch	clang/src/closure_lowering.cpp	switch_frames.resize(std::min(switch_frames.size(), frame.switches_outside));	if (false) switch_frames.resize(std::min(switch_frames.size(), frame.switches_outside));	^(e2e_lambda_statements|negative_lambdas)$
lambda-mutable-member	clang/src/closure_lowering.cpp	if (has_mutable_member(value_type)) {	if (false && has_mutable_member(value_type)) {	^negative_lambdas$
lambda-capture-initializer	clang/src/closures.cpp	if (const CXCursor bound = capture_initializer(cursor, parent); clang_Cursor_isNull(bound) == 0) {	if (const CXCursor bound = capture_initializer(cursor, parent); false && clang_Cursor_isNull(bound) == 0) {	^(e2e_lambda_captures|negative_lambdas)$
lambda-external-name	clang/src/closures.cpp	!written_inside(declaration, state.call->lambda) || refers_outside(*state.captures, declaration);	!written_inside(declaration, state.call->lambda) || (false && refers_outside(*state.captures, declaration));	^(e2e_lambda_captures|negative_lambdas)$
lambda-external-reach	clang/src/closures.cpp	written_inside(declared, state.call->lambda) && !refers_outside(*state.captures, declared)) {	written_inside(declared, state.call->lambda)) {	^(e2e_lambda_captures|negative_lambdas)$
exception-allocation	clang/src/handlers.cpp	return thrown.allocates ? Match::Maybe : Match::Yes;	return Match::Yes;	^(negative_exceptions|negative_exception_handlers|negative_exceptional_flow)$
exception-possible-base	clang/src/handlers.cpp	(classes && !may_derive_from(object, handler) && !(thrown.allocates && library_exception(handler)))) {	(classes && (true || !may_derive_from(object, handler)) && !(thrown.allocates && library_exception(handler)))) {	^(negative_exceptions|negative_exception_handlers|negative_exceptional_flow)$
exception-library-replacement	clang/src/handlers.cpp	(classes && !may_derive_from(object, handler) && !(thrown.allocates && library_exception(handler)))) {	(classes && !may_derive_from(object, handler) && !(false && thrown.allocates && library_exception(handler)))) {	^(negative_exceptions|negative_exception_handlers|negative_exceptional_flow)$
special-member-unwind	clang/src/handlers.cpp	return frame->whole_function ? unwind_object(state, at, handle) : handle(state);	return false && frame->whole_function ? unwind_object(state, at, handle) : handle(state);	^negative_refused_twins$
special-member-dead-object	clang/src/body_entry.cpp	if (std::optional<std::string> named = names_destroyed_object(*tried)) {	if (std::optional<std::string> named = names_destroyed_object(*tried); false && named) {	^(negative_constructor_adversarial|negative_constructors|negative_refused_twins)$
special-member-handler-end	clang/src/control.cpp	if (from.rethrows != nullptr) {	if (false && from.rethrows != nullptr) {	^(negative_noexcept_bodies|negative_refused_twins)$
initializer-unwind-prefix	clang/src/construction_steps.cpp	Unwinding enclosing = std::exchange(unwinding, unwinding_at(plan, step));	Unwinding enclosing = std::exchange(unwinding, body_unwinding);	^negative_refused_twins$
exception-inert-construction	clang/src/thrown_objects.cpp	if (!runs_no_program_code(type, refinements, made, 0) || (made.holds && !made.library) ||	if ((false && !runs_no_program_code(type, refinements, made, 0)) || (made.holds && !made.library) ||	^(negative_exceptions|negative_exception_handlers|negative_exceptional_flow)$
special-member-rethrow	clang/src/noexcept_bodies.cpp	if (parts.size() < 2 || throws_again(function, statement)) {	if (parts.size() < 2 || (false && throws_again(function, statement))) {	^negative_noexcept_bodies$
whole-object-copy	clang/src/value_initialization.cpp	aggregates::user_provided_copy(clang_getCursorType(named)).has_value()) {	(false && aggregates::user_provided_copy(clang_getCursorType(named)).has_value())) {	^(negative_constructors|negative_struct_values|negative_constructor_adversarial)$
initializer-empty-member	clang/src/initializer_effects.cpp	if (const std::optional<std::string> reason = unconstructed_empty_member(step, *signature.receiver)) {	if (const std::optional<std::string> reason = unconstructed_empty_member(step, *signature.receiver); false && reason) {	^(negative_constructor_adversarial|negative_constructors|negative_refused_twins)$
initializer-may-write	clang/src/initializer_effects.cpp	const bool calls = writes_of(unwrapped(aggregates::copied_value(step.written)), unsafe_effects).has_value();	const bool calls = false && writes_of(unwrapped(aggregates::copied_value(step.written)), unsafe_effects).has_value();	^(negative_constructor_adversarial|negative_constructors|negative_refused_twins)$
initializer-default-effect	clang/src/initializer_effects.cpp	if (!events.empty() && clang_getCursorKind(step.at) == CXCursor_FieldDecl) {	if (false && !events.empty() && clang_getCursorKind(step.at) == CXCursor_FieldDecl) {	^(negative_constructor_adversarial|negative_constructors|negative_refused_twins)$
initializer-lambda-effect	clang/src/initializer_effects.cpp	[](const EffectEvent& event) { return event.kind == EffectEvent::Kind::Closure; })) {	[](const EffectEvent& event) { return false && event.kind == EffectEvent::Kind::Closure; })) {	^(negative_constructor_adversarial|negative_constructors|negative_refused_twins)$
initializer-repeated-effect	clang/src/initializer_effects.cpp	if (!step.selected.empty()) {	if (false && !step.selected.empty()) {	^(negative_constructor_adversarial|negative_constructors|negative_refused_twins)$
initializer-live-place	clang/src/initializer_effects.cpp	if (written[leaf] && (!place.has_value() || !locals[*place].assigned)) {	if (false && written[leaf] && (!place.has_value() || !locals[*place].assigned)) {	^(negative_constructor_adversarial|negative_constructors|negative_refused_twins)$
initializer-override-receiver	clang/src/unconstructed_members.cpp	if (!object.receiver || !object.path.empty() || !object.base_fields.has_value()) {	if (true || !object.receiver || !object.path.empty() || !object.base_fields.has_value()) {	^(negative_virtual_functions|negative_refused_twins)$
initializer-override-argument	clang/src/unconstructed_members.cpp	if (!signature.own_dynamic_type || !source::aliases_storage(passing_of(declared))) {	if (true || !signature.own_dynamic_type || !source::aliases_storage(passing_of(declared))) {	^(negative_virtual_functions|negative_refused_twins)$
ghost-temporary-destructor	clang/src/ghost.cpp	if (destroys_temporary(cursor)) {	if (false && destroys_temporary(cursor)) {	^(negative_ghost_state|negative_refused_twins)$
ghost-default-effects	clang/src/ghost.cpp	if (std::optional<std::string> found = ghost_effect(implied.value, depth + 1)) {	if (std::optional<std::string> found = ghost_effect(implied.value, depth + 1); false && found) {	^(negative_ghost_state|negative_refused_twins)$
ghost-default-calls	clang/src/ghost.cpp	collect_calls(implied.value, ghost, depth + 1);	if (false) collect_calls(implied.value, ghost, depth + 1);	^(negative_ghost_state|negative_refused_twins)$
ghost-impure-call	clang/src/ghost.cpp	if (!evaluates_silently(cursor)) {	if (false && !evaluates_silently(cursor)) {	^(negative_ghost_state|negative_refused_twins)$
domain-no-preprocessing	compiler/driver/src/domain_preprocessing.cpp	const auto copy = encode(text);	const auto copy = stream ? std::nullopt : encode(text);	^negative_integer_domains$
domain-marker-required	compiler/driver/src/domain_preprocessing.cpp	if (auto unprotected = unprotected_domain(*text, input))	if (auto unprotected = unprotected_domain(*text, input); false && unprotected)	^negative_integer_domains$
domain-only-spliced	compiler/frontend/src/lexer.cpp	if (rest.starts_with('\\') || rest.starts_with(R"(??/)"))	if (rest.starts_with(R"(??/)"))	^unit_lexer_test$
domain-only-spliced-trigraph	compiler/frontend/src/lexer.cpp	if (rest.starts_with('\\') || rest.starts_with(R"(??/)"))	if (rest.starts_with('\\'))	^unit_lexer_test$
lexer-longest-punctuator	compiler/frontend/src/lexer.cpp	return punctuator.size();	return std::size_t{2};	^unit_lexer_test$
lexer-raw-literal	compiler/frontend/src/lexer.cpp	constexpr std::string_view kFirst = "\"'uULR";	constexpr std::string_view kFirst = "\"'uUL";	^unit_lexer_test$
deduced-result-probe	compiler/elaboration/src/elaborate_contracts.cpp	if (agrees && declaration.deduced_result.length != 0 && stated_count > declared_count &&	if (false && agrees && declaration.deduced_result.length != 0 && stated_count > declared_count &&	^negative_deduced_results$
chosen-object-true	clang/src/selections.cpp	lower_condition(selected.condition, route(selected.when_true), route(selected.when_false), beside,	lower_condition(selected.condition, route(selected.when_false), route(selected.when_false), beside,	^negative_refused_twins$
chosen-object-false	clang/src/selections.cpp	lower_condition(selected.condition, route(selected.when_true), route(selected.when_false), beside,	lower_condition(selected.condition, route(selected.when_true), route(selected.when_true), beside,	^negative_refused_twins$
abbreviated-separate-definition	compiler/frontend/src/projection_declarations.cpp	if (defines || !defines_apart(definition, index)) {	if (defines || true || !defines_apart(definition, index)) {	^negative_refused_twins$
abbreviated-late-constraint	compiler/frontend/src/projection_placeholders.cpp	required += templates::declared_constraint(stream, placeholder.constraint, name, placeholder.pack);	(void) templates::declared_constraint(stream, placeholder.constraint, name, placeholder.pack);	^negative_refused_twins$
float-learn-equal	compiler/automation/src/float_order.cpp	if (operation.op == k::FloatOp::FEq && equality->rhs == truth(true) && !computed) {	if (false && operation.op == k::FloatOp::FEq && equality->rhs == truth(true) && !computed) {	^(e2e_floating_orders|e2e_floating_comparisons)$
float-not-nan-finite	compiler/automation/src/float_order.cpp	if (proposition == finite) {	if (false && proposition == finite) {	^(e2e_floating_orders|e2e_floating_comparisons)$
float-learn-negative-comparison	compiler/automation/src/float_order.cpp	if ((!less && operation.op != k::FloatOp::FLe) || equality->rhs != truth(false)) {	if (true || (!less && operation.op != k::FloatOp::FLe) || equality->rhs != truth(false)) {	^(e2e_floating_orders|e2e_floating_comparisons)$
float-order-restatement	compiler/automation/src/float_lemmas.cpp	if (equality == nullptr || !equality->type.is_float() || equality->lhs == equality->rhs) {	if (true || equality == nullptr || !equality->type.is_float() || equality->lhs == equality->rhs) {	^(e2e_floating_orders|e2e_floating_forms|e2e_floating_comparisons)$
float-order-true	compiler/automation/src/float_lemmas.cpp	if (equality == nullptr || equality->rhs != truth(true)) {	if (true || equality == nullptr || equality->rhs != truth(true)) {	^(e2e_floating_orders|e2e_floating_forms|e2e_floating_comparisons)$
bit-bounds-generalize	compiler/automation/src/bit_bounds.cpp	if (generalizations == 0) {	if (true || generalizations == 0) {	^(unit_bit_bounds_test|e2e_bit_bounds|e2e_bit_ranges)$
bit-bounds-top-quotient	compiler/automation/src/bit_bounds.cpp	if (primitive->op == k::PrimOp::Quotient && divisor && *divisor == power(top)) {	if (false && primitive->op == k::PrimOp::Quotient && divisor && *divisor == power(top)) {	^(unit_bit_bounds_test|e2e_bit_bounds|e2e_bit_ranges)$
bit-bounds-monomial-pair	compiler/automation/src/bit_bounds.cpp	note(primitive->type, monomial, pairs);	if (false) note(primitive->type, monomial, pairs);	^(unit_bit_bounds_test|e2e_bit_bounds|e2e_bit_ranges)$
msp-constant-evaluation	clang/src/constant_values.cpp	return value && value == refinement_indices::constant(expression);	return true || (value && value == refinement_indices::constant(expression));	^e2e_memory_safety_profile$
constant-index-read	clang/src/constant_values.cpp	return value && value == refinement_indices::constant(expression) ? value : std::nullopt;	return false && value && value == refinement_indices::constant(expression) ? value : std::nullopt;	^e2e_constant_indices$
constant-startup-order	clang/src/constants.cpp	if (!initialized_before(named)) {	if (false && !initialized_before(named)) {	^(negative_global_constants|negative_static_storage)$
constant-initializer-validation	clang/src/constants.cpp	if (const std::optional<std::string> refused = refusal(initializer, remaining, 0)) {	if (const std::optional<std::string> refused = refusal(initializer, remaining, 0); false && refused) {	^(negative_global_constants|negative_static_storage)$
numeric-limits-identity	clang/src/numeric_functions.cpp	in_std(clang_getCanonicalCursor(primary)) && library_entity(function);	true;	^(e2e_computed_constants|negative_numeric_functions|negative_own_specializations)$
numeric-classification-identity	clang/src/numeric_functions.cpp	if (standard && floating(taken) && returned.kind == CXType_Bool) {	if (floating(taken) && returned.kind == CXType_Bool) {	^negative_numeric_functions$
numeric-magnitude-clause	clang/src/numeric_functions.cpp	if (call.model == K::Magnitude && !floating(call.type)) {	if (false && call.model == K::Magnitude && !floating(call.type)) {	^negative_numeric_functions$
numeric-ordered-clause	clang/src/numeric_functions.cpp	if (floating(call.type) && (call.model == K::Clamp || call.model == K::Min || call.model == K::Max)) {	if (false && floating(call.type) && (call.model == K::Clamp || call.model == K::Min || call.model == K::Max)) {	^negative_numeric_functions$
numeric-magnitude-minimum	compiler/obligations/src/numeric_library.cpp	summary.preconditions.push_back(compared(kernel::PrimOp::Less, least, variable(1, 0)));	if (false) summary.preconditions.push_back(compared(kernel::PrimOp::Less, least, variable(1, 0)));	^negative_numeric_functions$
floating-extremum-order	compiler/obligations/src/numeric_library.cpp	for (std::size_t next = count == 1 ? 0 : 1; next < count; ++next) {	for (std::size_t next = count == 1 ? 0 : 1; false && next < count; ++next) {	^negative_numeric_functions$
floating-clamp-bounds	compiler/obligations/src/numeric_library.cpp	summary.preconditions.push_back(values.at_most(variable(3, 1), variable(3, 2)));	if (false) summary.preconditions.push_back(values.at_most(variable(3, 1), variable(3, 2)));	^negative_numeric_functions$
floating-clamp-order	compiler/obligations/src/numeric_library.cpp	summary.preconditions.push_back(values.ordered(variable(3, 0), variable(3, 1)));	if (false) summary.preconditions.push_back(values.ordered(variable(3, 0), variable(3, 1)));	^negative_numeric_functions$
numeric-classification	compiler/obligations/src/numeric_library.cpp	kernel::Term::float_primitive(nan ? kernel::FloatOp::IsNan : kernel::FloatOp::IsInf,	kernel::Term::float_primitive(!nan ? kernel::FloatOp::IsNan : kernel::FloatOp::IsInf,	^e2e_numeric_functions$
numeric-finite-positive	compiler/obligations/src/numeric_library.cpp	either(both(is(result, true), both(values.classified(kernel::FloatOp::IsFinite, value, true),	either(both(is(result, true), both(values.classified(kernel::FloatOp::IsFinite, value, false),	^e2e_numeric_functions$
constant-read-non-integral	clang/src/constants.cpp	if ((kind < CXType_Bool || kind > CXType_Int128) && kind != CXType_Enum) {	if (false && (kind < CXType_Bool || kind > CXType_Int128) && kind != CXType_Enum) {	^(negative_global_constants|negative_static_storage)$
refinement-carrier-index-refused	compiler/frontend/src/projection_refinements.cpp	if (const auto named = detail::carrier_index(stream, refinement)) {	if (const auto named = detail::carrier_index(stream, refinement); false && named) {	^conformance_grammar_productions$
refinement-probe-position	compiler/frontend/src/projection_refinements.cpp	projection.refinement_probes.size()));	index));	^unit_projection_test$
refinement-probe-of-its-type	compiler/frontend/src/projection.cpp	std::ranges::find(refinement_probes, refinement, &RefinementProbe::refinement_index);	refinement_probes.begin() + static_cast<std::ptrdiff_t>(std::min(refinement, refinement_probes.size()));	^unit_projection_test$
refinement-index-spells-a-type	compiler/frontend/src/template_headers.cpp	if (!typed || recognizer::is_type_keyword(last) || tokens[end - 2].is_punctuator("::") ||	if (!typed || tokens[end - 2].is_punctuator("::") ||	^unit_projection_test$
refinement-index-behind-a-qualifier	compiler/frontend/src/template_headers.cpp	typed = typed || !(qualifier(index) || tokens[index].is_identifier("enum") ||	typed = typed || !(tokens[index].is_identifier("enum") ||	^unit_projection_test$
refinement-index-of-an-enumeration	compiler/frontend/src/template_headers.cpp	typed = typed || !(qualifier(index) || tokens[index].is_identifier("enum") ||	typed = typed || !(qualifier(index) ||	^unit_projection_test$
refinement-index-of-a-class	compiler/frontend/src/template_headers.cpp	tokens[index].is_identifier("struct") || tokens[index].is_identifier("union"));	tokens[index].is_identifier("union"));	^unit_projection_test$
refinement-index-before-its-bounds	compiler/frontend/src/template_headers.cpp	while (begin < end && tokens[end - 1].is_punctuator("]")) {	while (false && begin < end && tokens[end - 1].is_punctuator("]")) {	^unit_projection_test$
refinement-index-counted-once	compiler/frontend/src/projection_refinements.cpp	++probe.index_count;	probe.index_count = static_cast<std::size_t>(std::ranges::count(parameters, ','));	^unit_projection_test$
refinement-index-default-of-the-alias	compiler/frontend/src/projection_refinements.cpp	written.begin, written.value)) + ", ";	written.begin, written.end)) + ", ";	^unit_projection_test$
refinement-index-of-a-wide-integer	compiler/frontend/src/recognizer.cpp	"constexpr", "__int128"};	"constexpr"};	^unit_projection_test$
refinement-index-left-out	compiler/frontend/src/indexed_binders.cpp	if (!groups || groups->size() != index_parameters(stream, family).size())	if (!groups)	^unit_projection_test$
format-binding-header-laid-out	compiler/formatter/src/format.cpp	if (overlaps_request(header.span)) {	if (false && overlaps_request(header.span)) {	^formatter_test$
format-nested-binding-laid-out	compiler/formatter/src/format_arms.cpp	header.length != 0) {	false && header.length != 0) {	^formatter_test$
format-predicate-operators-spaced	compiler/formatter/src/format_clang.cpp	"PointerAlignment: Middle, ReferenceAlignment: Middle"	"PointerAlignment: Left, ReferenceAlignment: Left"	^formatter_test$
format-definition-connectives-whole	compiler/formatter/src/format_clang.cpp	const ConnectiveScratch connectives(masked, {source::ByteSpan{0, masked.size()}}, "||");	const ConnectiveScratch connectives(masked, {}, "||");	^formatter_test$
format-arm-statement-own-line	compiler/formatter/src/format_arms.cpp	laid_out += '\n' + std::string(body_column, ' ');	laid_out += ' ';	^formatter_test$
format-dependent-type-braces	compiler/formatter/src/format_clang.cpp	laid_out[tokens[brace].span.offset] = '(';	static_cast<void>(laid_out);	^formatter_test$
format-product-no-declarator	compiler/formatter/src/format_clang.cpp	text[token.span.offset] = token.is_punctuator("*") ? '%' : '^';	text[token.span.offset] = token.is_punctuator("*") ? '*' : '^';	^formatter_test$
format-mask-no-declarator	compiler/formatter/src/format_clang.cpp	text[token.span.offset] = token.is_punctuator("*") ? '%' : '^';	text[token.span.offset] = token.is_punctuator("*") ? '%' : '&';	^formatter_test$
format-type-stars-kept	compiler/formatter/src/format_clang.cpp	if (reads_as_declarator && in_predicate && !std::ranges::contains(kAfterType, tokens[operand].text)) {	if (reads_as_declarator && in_predicate && !kAfterType.empty()) {	^formatter_test$
format-prefix-star-kept	compiler/formatter/src/format_clang.cpp	std::ranges::contains(kPrefixes, before.text)) {	kPrefixes.empty()) {	^formatter_test$
format-statement-withheld-from-keyword	compiler/formatter/src/format.cpp	statements.push_back({{keyword, nested_block(*region.statement).end() - keyword}});	statements.push_back({{nested_block(*region.statement).offset + (keyword - keyword), nested_block(*region.statement).length}});	^formatter_test$
format-insertion-before-replacement	compiler/formatter/src/format_clauses.cpp	return std::pair(lhs.span.offset, lhs.span.end()) < std::pair(rhs.span.offset, rhs.span.end());	return std::pair(lhs.span.offset, rhs.span.end()) < std::pair(rhs.span.offset, lhs.span.end());	^formatter_test$
format-one-edit-at-an-offset	compiler/formatter/src/format.cpp	if (!joined.empty() && joined.back().span.offset == edit.span.offset) {	if (!joined.empty() && joined.back().span.offset > edit.span.offset) {	^formatter_test$
format-split-header-on-one-line	compiler/formatter/src/format_arms.cpp	header += written.substr(first, written.find_last_not_of(" \t\r\n") - first + 1);	header += written.substr(first);	^formatter_test$
format-split-brace-below-line-comment	compiler/formatter/src/format_arms.cpp	if (ends_in_line_comment(text, comments, end)) {	if (ends_in_line_comment(text, comments, end) && false) {	^formatter_test$
format-nested-header-knows-comments	compiler/formatter/src/format_arms.cpp	canonical_statement_header(text, comments, statement, body_column);	canonical_statement_header(text, {}, statement, body_column);	^formatter_test$
format-long-literal-not-parted	compiler/formatter/src/format_arms.cpp	edit.span.end() <= statement.span.end() && keeps_every_byte(text, edit);	edit.span.end() <= statement.span.end();	^formatter_test$
format-directive-arm-arrow	compiler/formatter/src/format_clauses.cpp	if (at == 0 || directive[at - 1] != '<') {	if (false && (at == 0 || directive[at - 1] != '<')) {	^formatter_test$
format-directive-three-way-is-cpp	compiler/formatter/src/format_clauses.cpp	if (at == 0 || directive[at - 1] != '<') {	if (at == 0 || directive[at - 1] != '<' || true) {	^formatter_test$
format-comment-after-a-clause	compiler/formatter/src/format_clauses.cpp	lines += gap.same_line;	static_cast<void>(gap.same_line);	^formatter_test$
format-comment-after-the-clauses	compiler/formatter/src/format_clauses.cpp	block += gap.lines;	static_cast<void>(gap.lines);	^formatter_test$
format-comment-before-the-clauses	compiler/formatter/src/format_comments.cpp	begin = comment.offset;	static_cast<void>(begin);	^formatter_test$
format-comment-before-a-parenthesis	compiler/formatter/src/format_clauses.cpp	written += gap_on_line(text, comments, clause.keyword.end(), clause.expression.offset - 1, column + kIndentWidth);	written += gap_on_line(text, comments, clause.keyword.end(), clause.keyword.end(), column + kIndentWidth);	^formatter_test$
format-line-comment-ends-its-line	compiler/formatter/src/format_clauses.cpp	|| ends_in_line_comment(block, frontend::lex(block, "").comments(), block.size())) {	|| (false && ends_in_line_comment(block, frontend::lex(block, "").comments(), block.size()))) {	^formatter_test$
format-block-comment-one-comment	compiler/formatter/src/format_comments.cpp	return next != comments.begin() && offset < std::prev(next)->end();	return false && next != comments.begin() && offset < std::prev(next)->end();	^formatter_test$
format-block-comment-moves-whole	compiler/formatter/src/format_comments.cpp	if (column > written && text[cursor] != '\n' && text[cursor] != '\r') {	if (false && column > written) {	^formatter_test$
format-keeps-every-byte	compiler/formatter/src/format.cpp	return !keeps_every_byte(request.text, edit);	return false && !keeps_every_byte(request.text, edit);	^formatter_test$
format-style-knows-comments	compiler/formatter/src/format.cpp	gap_on_line(stream.text(), stream.comments(), begin, end, column + kIndentWidth);	std::string(column != 0 ? 1 : 0, ' ');	^formatter_test$
format-comment-in-a-binding-header	compiler/formatter/src/format_arms.cpp	header += gap_on_line(text, comments, cursor, offset, column + kIndentWidth);	header += gap_on_line(text, {}, cursor, offset, column + kIndentWidth);	^formatter_test$
format-comment-after-a-bindings-equals	compiler/formatter/src/format_arms.cpp	gap_begin(text, comments, statement.value.offset) - begin}	gap_begin(text, comments.empty() ? comments : std::vector<source::ByteSpan>{}, statement.value.offset) - begin}	^formatter_test$
format-comment-before-the-arrow	compiler/formatter/src/format_arms.cpp	header += gap_on_line(text, comments, binders.end(), arrow, column + kIndentWidth);	header += gap_on_line(text, comments, arrow, arrow, column + kIndentWidth);	^formatter_test$
format-comment-after-the-arrow	compiler/formatter/src/format_arms.cpp	header += gap_on_line(text, comments, arrow_end, brace, column);	header += gap_on_line(text, comments, brace, brace, column);	^formatter_test$
format-comment-among-binders	compiler/formatter/src/format_arms.cpp	if (commented) {	if (commented && false) {	^formatter_test$
format-comment-in-an-omission	compiler/formatter/src/format_arms.cpp	omission += gap_on_line(text, comments, cursor, word.offset, column + kIndentWidth);	omission += gap_on_line(text, comments, std::max(cursor, word.offset), word.offset, column + kIndentWidth);	^formatter_test$
format-comment-before-a-predicate	compiler/formatter/src/format_predicates.cpp	tail.text = gap_on_line(text, comments, tail.span.offset, stand_in.where.offset, line_break.size() - 1);	tail.text = gap_on_line(text, comments, stand_in.where.offset, stand_in.where.offset, line_break.size() - 1);	^formatter_test$
format-where-joined-where-it-fits	compiler/formatter/src/format_predicates.cpp	const bool fits = !ends_in_line_comment(text, comments, stand_in.where.offset) &&	const bool fits = scratch.empty() && !ends_in_line_comment(text, comments, stand_in.where.offset) &&	^formatter_test$
format-where-below-a-long-call	compiler/formatter/src/format_predicates.cpp	apply_expression_edits(scratch, {stand_in.joined - indented, indented}, edits) == " " &&	!apply_expression_edits(scratch, {stand_in.joined - indented, indented}, edits).empty() &&	^formatter_test$
format-where-below-a-long-predicate	compiler/formatter/src/format_predicates.cpp	return span.offset <= edit.span.offset && edit.span.end() <= span.end() && edit.replacement.contains('\n') &&	return span.offset <= edit.span.offset && edit.span.end() <= span.end() && edit.replacement.contains('\f') &&	^formatter_test$
format-where-below-a-block-comment	compiler/formatter/src/format_predicates.cpp	on_one_line(written, comments, stand_in.where) &&	!written.empty() &&	^formatter_test$
format-where-beside-a-line-comment	compiler/formatter/src/format_comments.cpp	return line.offset == lines.front().offset || text.substr(line.offset, 2) == "//" ||	return line.offset == lines.front().offset ||	^formatter_test$
format-where-beside-the-line-after-a-comment	compiler/formatter/src/format_comments.cpp	ends_in_line_comment(text, comments, line.offset);	comments.empty();	^formatter_test$
format-where-indented-by-the-configuration	compiler/formatter/src/format_predicates.cpp	const std::string line_break = above.substr(above.find('\n'));	const std::string line_break = "\n    ";	^formatter_test$
format-refinement-measured-on-one-line	compiler/formatter/src/format_predicates.cpp	.column = end_column(std::string_view(up_to_where).substr(1), 0),	.column = up_to_where.empty() ? 0 : line_start_column(text, where),	^formatter_test$
format-refinement-measured-with-its-comment	compiler/formatter/src/format_predicates.cpp	stand_in.where.length)) + stand_in.trailing + "\n\n";	stand_in.where.length)) + "\n\n";	^formatter_test$
format-refinement-comments-kept-apart	compiler/formatter/src/format_predicates.cpp	stand_in.where.length)) + stand_in.trailing + "\n\n";	stand_in.where.length)) + stand_in.trailing + "\n";	^formatter_test$
format-comment-lines-move-with-where	compiler/formatter/src/format_predicates.cpp	.line_break = '\n' + std::string(line_start_column(text, where), ' ')});	.line_break = std::string(1, '\n')});	^formatter_test$
format-predicate-lines-not-the-authors	compiler/formatter/src/format_predicates.cpp	text.begin() + static_cast<std::ptrdiff_t>(gap.end()), '\n', ' ');	text.begin() + static_cast<std::ptrdiff_t>(gap.end()), '\n', '\n');	^formatter_test$
format-refinement-off-kept	compiler/formatter/src/format_predicates.cpp	if (above.starts_with(kLineAbove)) {	if (above.empty()) {	^formatter_test$
format-unfinished-refinement-kept	compiler/formatter/src/format_predicates.cpp	if (refinement.range.span.length == 0 ||	if (end == 0 ||	^formatter_test$
format-quantified-refinement-kept	compiler/formatter/src/format_predicates.cpp	if (has_cppl_only_syntax(text.substr(stand_in.predicate.offset, stand_in.predicate.length))) {	if (text.empty()) {	^formatter_test$
math-finite-congruence-value	compiler/artifact/src/evidence_scalar.cpp	value(N{"value", 0, {right}})	value(N{"value", 0, {left}})	^(unit_math_domain_test|e2e_math_domains)$
math-finite-congruence-kind	compiler/artifact/src/evidence_scalar.cpp	if (signature[j].tag != "fin") {	if (signature[j].tag == "fin") {	^(unit_math_domain_test|e2e_math_domains)$
math-subtype-carrier	compiler/artifact/src/evidence_schema_types.cpp	require(ordinary(t.parts.front()), "expected an ordinary subtype carrier");	require(t.tag == "subtype", "expected an ordinary subtype carrier");	^(unit_math_domain_test|e2e_math_domains)$
format-connective-kept-whole	compiler/formatter/src/format_clauses.cpp	return edit.span.offset <= joint && joint <= edit.span.end(); });	return false && edit.span.offset <= joint && joint <= edit.span.end(); });	^format_check$
format-quantified-refinement-by-its-words	compiler/formatter/src/format_predicates.cpp	kept.push_back(words_of(stream, stand_in.predicate));	kept.push_back(words_of(stream, stand_in.predicate).length == 0 ? source::ByteSpan{} : stand_in.predicate);	^formatter_test$
format-premises-beside-a-quantified-one	compiler/formatter/src/format_predicates.cpp	if (has_cppl_only_syntax(text.substr(proposition.offset, proposition.length))) {	if (has_cppl_only_syntax(text.substr(predicate.offset, predicate.length))) {	^formatter_test$
format-quantified-proposition-kept	compiler/formatter/src/format_predicates.cpp	if (has_cppl_only_syntax(text.substr(proposition.offset, proposition.length))) {	if (given.empty()) {	^formatter_test$
format-quantified-proposition-over-its-lines	compiler/formatter/src/format_predicates.cpp	[](char byte) { return byte != '\n'; }, 'x');	[](char byte) { return byte != '\0'; }, 'x');	^formatter_test$
format-quantified-proposition-stands-as-a-name	compiler/formatter/src/format_predicates.cpp	given.replace(predicate.offset, predicate.length, predicate.length, 'x');	given.replace(predicate.offset, 0, 0, 'x');	^formatter_test$
format-premise-name-beside-a-quantifier	compiler/formatter/src/format_predicates.cpp	if (name->is(frontend::TokenKind::Identifier) && std::next(name)->is_punctuator(":") &&	if (premise.expression.length == 0 && std::next(name)->is_punctuator(":") &&	^formatter_test$
format-premises-that-compare	compiler/formatter/src/format_predicates.cpp	given[less] = '>';	given[less] = '<';	^formatter_test$
format-comparison-beside-a-connective	compiler/formatter/src/format_predicates.cpp	} else if (std::ranges::binary_search(joints, token->span.end())) {	} else if (joints.empty() && std::ranges::binary_search(joints, token->span.end())) {	^formatter_test$
format-comparison-within-its-brackets	compiler/formatter/src/format_predicates.cpp	open[depth].push_back(token->span.offset);	open[0].push_back(token->span.offset);	^formatter_test$
format-comparison-of-a-refinement	compiler/formatter/src/format_predicates.cpp	hide_comparisons(given, stream, joints, stand_in.predicate);	hide_comparisons(given, stream, joints, {stand_in.predicate.offset, 0});	^formatter_test$
format-comparison-of-a-clause	compiler/formatter/src/format_predicates.cpp	hide_comparisons(given, stream, joints, proposition);	hide_comparisons(given, stream, joints, {proposition.offset, 0});	^formatter_test$
format-predicate-as-an-expression	compiler/formatter/src/format_predicates.cpp	for (const std::string_view word : {"if ", "typeof"}) {	for (const std::string_view word : {"operator", "typeof"}) {	^formatter_test$
format-quantified-refinement-kept-in-place	compiler/formatter/src/format_predicates.cpp	moved.replacement.clear();	static_cast<void>(moved);	^formatter_test$
format-clause-measured-with-its-name	compiler/formatter/src/format_predicates.cpp	end_column(canonical_clause_head(text, comments, clause, placed.column), placed.column);	end_column("", placed.column);	^formatter_test$
format-clause-measured-where-it-comes-to-stand	compiler/formatter/src/format.cpp	clauses.push_back({clause, region.declaration_column + kIndentWidth});	clauses.push_back({clause, line_start_column(request.text, clause->keyword.offset)});	^formatter_test$
format-clause-indented-from-its-column	compiler/formatter/src/format_predicates.cpp	const std::size_t blocks = placed.column / kIndentWidth;	const std::size_t blocks = 1;	^formatter_test$
format-clause-given-where-it-is-written	compiler/formatter/src/format_predicates.cpp	scratch.append(line_start_column(text, predicate.offset - 1), ' ');	scratch.append(0, ' ');	^formatter_test$
format-specifier-behind-a-clause-measured	compiler/formatter/src/format_predicates.cpp	return std::string(std::string_view(" = ").size() + std::next(next)->text.size(), '#') + ';';	return ";";	^formatter_test$
format-semicolon-behind-a-clause-measured	compiler/formatter/src/format_predicates.cpp	return next->is_punctuator(";") ? ";" : "";	return next->is_punctuator(";") ? "" : "";	^formatter_test$
format-off-holds-for-a-predicate	compiler/formatter/src/format_predicates.cpp	if (written.contains("clang-format")) {	if (written.empty()) {	^formatter_test$
format-predicates-in-the-order-of-the-unit	compiler/formatter/src/format_predicates.cpp	std::ranges::sort(clauses, {}, [](const PlacedClause& placed) { return placed.clause->keyword.offset; });	static_cast<void>(clauses.size());	^formatter_test$
format-word-too-long-stands-behind-the-parenthesis	compiler/formatter/src/format_predicates.cpp	if (predicate.substr(0, predicate.find_first_not_of(" \t\r\n")).contains('\n')) {	if (predicate.empty()) {	^formatter_test$
format-break-behind-the-parenthesis-seen	compiler/formatter/src/format_predicates.cpp	if (edit.span.offset < at || at + span.length < edit.span.end()) {	if (edit.span.offset <= at || at + span.length < edit.span.end()) {	^formatter_test$
format-comment-lines-move-with-their-predicate	compiler/formatter/src/format_comments.cpp	moved += moved_line(text, *written, end_column(moved, column));	moved += text.substr(written->offset, column == 0 ? 0 : written->length);	^formatter_test$
format-comments-of-the-predicate-moved	compiler/formatter/src/format_comments.cpp	std::ranges::lower_bound(comments, span.offset, {}, [](source::ByteSpan comment) { return comment.offset; });	std::ranges::lower_bound(comments, span.end(), {}, [](source::ByteSpan comment) { return comment.offset; });	^formatter_test$
format-comment-lines-move-from-the-parenthesis	compiler/formatter/src/format_clauses.cpp	predicate_text(text, clause.expression, reformatted), end_column(written, column));	predicate_text(text, clause.expression, reformatted), column);	^formatter_test$
format-clauses-of-the-range-alone	compiler/formatter/src/format.cpp	std::erase_if(all_regions, [&](const ClauseRegion& region) { return !overlaps_request(region.span); });	std::erase_if(all_regions, [&](const ClauseRegion& region) { return region.clauses.empty(); });	^formatter_test$
format-proves-of-the-range-alone	compiler/formatter/src/format.cpp	std::erase_if(all_proof_regions, [&](const ProofRegion& region) { return !overlaps_request(region.span); });	std::erase_if(all_proof_regions, [&](const ProofRegion& region) { return region.span.length == 0; });	^formatter_test$
format-check-names-each-file	tools/cppl-format/main.cpp	std::cerr << "cppl-format: '" + path + "' is not formatted\n";	static_cast<void>(path);	^format_check$
format-closing-angle-brackets-kept-apart	compiler/formatter/src/format_clang.cpp	(before.ends_with('>') && after.starts_with('>'))	(before.ends_with('>') && after.starts_with(">>"))	^formatter_test$
format-global-name-kept-off-an-angle-bracket	compiler/formatter/src/format_clang.cpp	(before.ends_with('<') && after.starts_with("::"))	(before.ends_with("<<") && after.starts_with("::"))	^formatter_test$
format-space-between-angle-brackets-there	compiler/formatter/src/format_clang.cpp	if (edit.replacement != given && changes_white_space_alone(text, tokens, edit)) {	if ((edit.replacement != given || !given.empty()) && changes_white_space_alone(text, tokens, edit)) {	^formatter_test$
format-string-literals-as-written	compiler/formatter/src/format_clang.cpp	BreakStringLiterals: false, EnumTrailingComma	EnumTrailingComma	^formatter_test$
format-enumerators-commas-as-written	compiler/formatter/src/format_clang.cpp	EnumTrailingComma: Leave, FixNamespaceComments	FixNamespaceComments	^formatter_test$
format-namespace-comments-as-written	compiler/formatter/src/format_clang.cpp	FixNamespaceComments: false, InsertBraces	InsertBraces	^formatter_test$
format-no-braces-written	compiler/formatter/src/format_clang.cpp	FixNamespaceComments: false, InsertBraces: false, "	FixNamespaceComments: false, "	^formatter_test$
format-integer-separators-as-written	compiler/formatter/src/format_clang.cpp	"IntegerLiteralSeparator: {Binary: 0, Decimal: 0, Hex: 0}, "	""	^formatter_test$
format-literals-case-as-written	compiler/formatter/src/format_clang.cpp	"NumericLiteralCase: {ExponentLetter: Leave, HexDigit: Leave, Prefix: Leave, Suffix: Leave}, "	""	^formatter_test$
format-qualifiers-as-written	compiler/formatter/src/format_clang.cpp	QualifierAlignment: Leave, ReflowComments	ReflowComments	^formatter_test$
format-comments-as-written	compiler/formatter/src/format_clang.cpp	ReflowComments: IndentOnly, RemoveBracesLLVM	RemoveBracesLLVM	^formatter_test$
format-no-braces-dropped	compiler/formatter/src/format_clang.cpp	RemoveBracesLLVM: false, RemoveParentheses	RemoveParentheses	^formatter_test$
format-no-parentheses-dropped	compiler/formatter/src/format_clang.cpp	RemoveBracesLLVM: false, RemoveParentheses: Leave, "	RemoveBracesLLVM: false, "	^formatter_test$
format-no-semicolons-dropped	compiler/formatter/src/format_clang.cpp	RemoveSemicolon: false, SortIncludes	SortIncludes	^formatter_test$
format-includes-as-written	compiler/formatter/src/format_clang.cpp	SortIncludes: Never, SortUsingDeclarations	SortUsingDeclarations	^formatter_test$
format-using-declarations-as-written	compiler/formatter/src/format_clang.cpp	SortIncludes: Never, SortUsingDeclarations: Never, "	SortIncludes: Never, "	^formatter_test$
format-comment-prefixes-as-written	compiler/formatter/src/format_clang.cpp	"SpacesInLineCommentPrefix: {Minimum: 0, Maximum: -1}"	"DisableFormat: false"	^formatter_test$
format-line-ends-of-the-document	compiler/formatter/src/format_clang.cpp	"LineEnding: LF"	"DisableFormat: false"	^formatter_test$
format-answers-keep-tokens	compiler/formatter/src/format_clang.cpp	return (token == tokens.end() || token->offset >= edit.span.end()) &&	return (token == tokens.end() || token->offset >= edit.span.end() || true) &&	^formatter_test$
format-answers-keep-characters	compiler/formatter/src/format_clang.cpp	without_white_space(edit.replacement);	without_white_space(text.substr(edit.span.offset, edit.span.length));	^formatter_test$
format-answers-keep-a-directives-tokens	compiler/formatter/src/format_clang.cpp	directive.span.offset + begin + token.span.offset, token.span.length}	directive.span.offset + begin + token.span.offset, 0 * token.span.length}	^formatter_test$
format-answers-take-a-backslash	compiler/formatter/src/format_clang.cpp	std::erase_if(spans, [&](const source::ByteSpan& span) { return text.substr(	std::erase_if(spans, [&](const source::ByteSpan& span) { return false && text.substr(	^formatter_test$
format-answers-continue-a-line	compiler/formatter/src/format_clang.cpp	const bool continues = next != std::string_view::npos && text[next] == '\n';	const bool continues = false && next != std::string_view::npos && text[next] == '\n';	^formatter_test$
format-answers-within-the-text	compiler/formatter/src/format_clang.cpp	if (edit.span.offset > text.size() || edit.span.length > text.size() - edit.span.offset) {	if (edit.span.offset > text.size() + 1) {	^formatter_test$
format-style-cannot-be-read	compiler/formatter/src/format_clang.cpp	style = style_of(style_config, tool, source);	style = style_of(style_config, tool, source).value_or(std::string{kCanonicalStyle});	^formatter_test$
format-style-with-what-it-inherits	compiler/formatter/src/format_clang.cpp	style = style_of(style_config, tool, source);	style = style_config == tool ? style_of(style_config, tool, source) : read_file(style_config);	^formatter_test$
format-definition-body-kept	compiler/formatter/src/format.cpp	cppl_spans.push_back(body.span);	static_cast<void>(body);	^formatter_test$
format-definition-of-one-quantifier-laid-out	compiler/formatter/src/format_clauses.cpp	if ((quantified && outside > 1) ||	if ((quantified && outside > 0) ||	^formatter_test$
format-definition-quantifier-within-another	compiler/formatter/src/format_clauses.cpp	const std::size_t rest = quantified ? first.end() : first.offset;	const std::size_t rest = quantified ? tokens[index].span.offset : first.offset;	^formatter_test$
format-definition-measured-by-its-first-line	compiler/formatter/src/format_clang.cpp	std::string line(std::min(text.find('\n', span.offset), last) - span.offset, 'x');	std::string line(1, 'x');	^formatter_test$
format-equals-joined-to-a-type	compiler/formatter/src/format_clang.cpp	joined = frontend::joined_equals(tokens, index)) {	joined = frontend::joined_equals(tokens, index + tokens.size())) {	^formatter_test$
joined-equals-follow-a-type-word	compiler/frontend/src/type_arguments.cpp	tokens[at - 2].is_punctuator("@") && tokens[at - 2].span.end() == tokens[at - 1].span.offset;	!tokens[at - 2].is(TokenKind::EndOfFile);	^unit_recognizer_test$
joined-equals-word-beside-its-sign	compiler/frontend/src/type_arguments.cpp	tokens[at - 2].span.end() == tokens[at - 1].span.offset;	tokens[at - 2].span.end() <= tokens[at - 1].span.offset;	^unit_recognizer_test$
joined-equals-nested-lists	compiler/frontend/src/type_arguments.cpp	++lists;	static_cast<void>(lists);	^unit_recognizer_test$
joined-equals-skip-brackets	compiler/frontend/src/type_arguments.cpp	at = *past - 1;	static_cast<void>(*past);	^unit_recognizer_test$
joined-equals-close-two-lists	compiler/frontend/src/type_arguments.cpp	? std::size_t{2} : 1);	? std::size_t{1} : 1);	^unit_recognizer_test$
joined-equals-stop-at-the-statement	compiler/frontend/src/type_arguments.cpp	} else if (token.is_punctuator(";") ||	} else if (token.is_punctuator("?") ||	^unit_recognizer_test$
joined-equals-stop-at-a-bracket	compiler/frontend/src/type_arguments.cpp	token.is_punctuator(")") ||	token.is_punctuator("?") ||	^formatter_test$
let-annotation-ends-at-a-joined-equals	compiler/frontend/src/recognizer_proofs.cpp	return {joined->token, joined->closing};	return {equals, 0 * joined->closing};	^unit_recognizer_test$
let-annotation-skips-brackets	compiler/frontend/src/recognizer_proofs.cpp	at = detail::templates::bracket_end(tokens, at).value_or(equals) - 1;	static_cast<void>(detail::templates::bracket_end(tokens, at));	^unit_recognizer_test$
format-long-literal-in-a-predicate-kept	compiler/formatter/src/format_predicates.cpp	if (keeps_every_byte(text, moved) && 	if (	^formatter_test$
format-line-ends-before-a-lower-where	compiler/formatter/src/format_predicates.cpp	statements.push_back({{tail.span.offset, 1}, CpplStatement::Form::End});	static_cast<void>(statements);	^formatter_test$
format-comment-behind-a-lower-where	compiler/formatter/src/format_predicates.cpp	width -= std::min(width, line_break + tail.column);	width -= std::min(width, tail.column);	^formatter_test$
format-word-stands-for-where	compiler/formatter/src/format_clang.cpp	copy.replace(span.offset, span.length, std::string(span.length - 1, 'x') + ';');	copy.replace(span.offset, span.length, std::string(span.length - 1, ' ') + ';');	^formatter_test$
format-refinement-out-of-reach-kept	compiler/formatter/src/format.cpp	const std::string_view laid_out = overlaps_request(tail.span) ? tail.text : written;	const std::string_view laid_out = overlaps_request(tail.span) || !written.empty() ? tail.text : written;	^formatter_test$
format-comment-after-an-opening-brace	compiler/formatter/src/format_arms.cpp	laid_out += gap.same_line;	laid_out += '\n' + gap.same_line;	^formatter_test$
format-comment-after-a-nested-brace	compiler/formatter/src/format_arms.cpp	block += gap.same_line;	block += '\n' + gap.same_line;	^formatter_test$
format-loop-stands-for-a-split	compiler/formatter/src/format_clang.cpp	copy.replace(span.offset, kLoop.size(), kLoop);	copy.replace(span.offset, 0, kLoop, 0, 0);	^formatter_test$
format-assignment-stands-for-a-binding	compiler/formatter/src/format_clang.cpp	fill(span.offset, detail::gap_begin(text, comments, last), 'x');	fill(span.offset, detail::gap_begin(text, comments, last), ' ');	^formatter_test$
format-comment-beside-a-bindings-name	compiler/formatter/src/format_clang.cpp	if (detail::spans_overlap(comment, span)) {	if (false && detail::spans_overlap(comment, span)) {	^formatter_test$
format-split-line-from-clang-format	compiler/formatter/src/format.cpp	region.declaration_column = columns[keyword];	region.declaration_column = line_start_column(request.text, keyword);	^formatter_test$
format-declaration-line-from-clang-format	compiler/formatter/src/format.cpp	return columns[declaration_line(request.text, declaration)];	return line_start_column(request.text, declaration_line(request.text, declaration));	^formatter_test$
format-whitespace-beside-a-statement	compiler/formatter/src/format_clang.cpp	return excluded || (!in_range && !beside);	return excluded || (!in_range && (!beside || true));	^formatter_test$
format-style-measures-from-the-line	compiler/formatter/src/format_clauses.cpp	return text.find_first_not_of(' ', line) - line;	return 0 * (text.find_first_not_of(' ', line) - line);	^formatter_test$
format-lines-end-as-most-do	compiler/formatter/src/format_lines.cpp	crlf_ = returns_.size() > lines - returns_.size();	crlf_ = !returns_.empty() && lines != 0;	^formatter_test$
format-lines-written-with-cr-lf	compiler/formatter/src/format_lines.cpp	if (crlf_) {	if (false && crlf_) {	^formatter_test$
format-lines-no-edit-parts-cr-lf	compiler/formatter/src/format_lines.cpp	std::ranges::lower_bound(returns_, at)	std::ranges::upper_bound(returns_, at)	^formatter_test$
format-lines-of-a-range	compiler/formatter/src/format_lines.cpp	returns_[dropped] + dropped < at) {	false && returns_[dropped] + dropped < at) {	^formatter_test$
format-lines-no-edit-reaches	compiler/formatter/src/format_lines.cpp	if (std::ranges::binary_search(returns_, at) != crlf_ &&	if (false && std::ranges::binary_search(returns_, at) != crlf_ &&	^formatter_test$
format-lines-outside-the-range	compiler/formatter/src/format_lines.cpp	(ranges.empty() || std::ranges::any_of(ranges, reaches)) &&	(true || std::ranges::any_of(ranges, reaches)) &&	^formatter_test$
format-lines-of-a-keystroke	compiler/formatter/src/format.cpp	endings.in_text({position, 0}).offset, trigger_character);	position, trigger_character);	^formatter_test$
format-lines-of-a-typed-unit	compiler/formatter/src/format.cpp	return format_ranges(request, {endings.in_document(*unit)});	return format_ranges(request, {*unit});	^formatter_test$
format-style-knows-cr-lf	compiler/formatter/src/format.cpp	return LineEndings(stream.text().substr(begin, end - begin)).text() ==	return stream.text().substr(begin, end - begin) ==	^formatter_test$
format-block-comment-in-an-arm-whole	compiler/formatter/src/format_comments.cpp	gap.same_line += moved_line(text, line, end + 1);	gap.same_line += moved_line(text, line, end);	^formatter_test$
format-comment-after-the-last-statement	compiler/formatter/src/format_arms.cpp	laid_out += trailing.same_line;	laid_out += '\n' + trailing.same_line;	^formatter_test$
format-arm-statement-laid-out	compiler/formatter/src/format_arms.cpp	laid_out += laid_out_from(text, statement, statement.span.offset, cpp_edits);	laid_out += text.substr(statement.span.offset, statement.span.length);	^formatter_test$
format-nested-right-hand-side-laid-out	compiler/formatter/src/format_arms.cpp	laid_out_from(text, statement, header.end() - 1, cpp_edits).substr(1);	laid_out_from(text, statement, header.end() - 1, {}).substr(1);	^formatter_test$
format-block-stands-for-an-arm	compiler/formatter/src/format_arms.cpp	statements.push_back({arm.body_span, Form::Block});	static_cast<void>(arm.body_span);	^formatter_test$
format-block-stands-for-a-nested-one	compiler/formatter/src/format_arms.cpp	statements.push_back({nested_block(nested), Form::Block});	static_cast<void>(nested_block(nested));	^formatter_test$
format-assignment-stands-for-a-nested-binding	compiler/formatter/src/format_arms.cpp	statements.push_back(header);	static_cast<void>(header);	^formatter_test$
format-nested-right-hand-side-given	compiler/formatter/src/format_arms.cpp	statements.push_back({{rest, nested.span.end() - rest}, Form::Written});	if (header.span.length == 0) { statements.push_back({{rest, nested.span.end() - rest}, Form::Written}); }	^formatter_test$
format-arm-statement-given	compiler/formatter/src/format_arms.cpp	statements.push_back({{rest, nested.span.end() - rest}, Form::Written});	if (header.span.length != 0) { statements.push_back({{rest, nested.span.end() - rest}, Form::Written}); }	^formatter_test$
format-short-induction-in-an-arm-given	compiler/formatter/src/format_arms.cpp	statements.push_back({{rest, nested.span.end() - rest}, Form::Written});	if (nested.kind != frontend::ProofStatementKind::Induction) { statements.push_back({{rest, nested.span.end() - rest}, Form::Written}); }	^formatter_test$
format-assumption-laid-out	compiler/formatter/src/format_arms.cpp	if (statement.kind == frontend::ProofStatementKind::Assume) {	if (false && statement.kind == frontend::ProofStatementKind::Assume) {	^formatter_test$
format-no-space-before-an-assumptions-end	compiler/formatter/src/format_arms.cpp	header.pop_back();	static_cast<void>(header);	^formatter_test$
format-assumptions-end-below-a-line-comment	compiler/formatter/src/format_arms.cpp	if (!ends_in_line_comment(text, comments, last)) {	if (true) {	^formatter_test$
format-name-as-wide-as-its-last-line	compiler/formatter/src/format_clang.cpp	fill(line > span.offset ? behind : span.offset, last, 'x');	fill(behind > last ? behind : span.offset, last, 'x');	^formatter_test$
format-pure-specifier-after-the-clauses	compiler/formatter/src/format_clauses.cpp	return next == ';' ? "" : " ";	return next == ';' || next == '=' ? "" : " ";	^formatter_test$
format-mem-initializers-begin-a-line	compiler/formatter/src/format_clauses.cpp	if (next == ':' || ends_in_line_comment(	if (ends_in_line_comment(	^formatter_test$
format-mem-initializers-measured-from-their-line	compiler/formatter/src/format.cpp	statements.push_back({block, CpplStatement::Form::Clauses});	static_cast<void>(block);	^formatter_test$
format-mem-initializers-below-no-empty-line	compiler/formatter/src/format_clang.cpp	copy.replace(span.offset, span.length, std::string(span.length, ' '));	fill(span.offset, span.end(), ' ');	^formatter_test$
format-constructor-body-begins-a-line	compiler/formatter/src/format.cpp	begin_line(*space, region.declaration_column);	static_cast<void>(space);	^formatter_test$
format-constructor-body-with-its-clauses	compiler/formatter/src/format.cpp	if (overlaps_request(region.span) || overlaps_request(*space)) {	if (overlaps_request(*space)) {	^formatter_test$
format-constructor-body-reached-by-its-brace	compiler/formatter/src/format.cpp	if (overlaps_request(region.span) || overlaps_request(*space)) {	if (overlaps_request(region.span)) {	^formatter_test$
format-constructor-body-laid-out-once	compiler/formatter/src/format.cpp	return edit.span.end() == space->end(); });	return edit.span.end() == space->end() && false; });	^formatter_test$
format-constructor-body-empty	compiler/formatter/src/format.cpp	if (!empty) {	if (true || !empty) {	^formatter_test$
format-comments-by-a-constructors-brace	compiler/formatter/src/format_clang.cpp	copy.replace(last - 1, 2, "{}");	static_cast<void>(last);	^formatter_test$
format-comment-before-a-constructors-brace	compiler/formatter/src/format_clang.cpp	if (std::string_view(copy).substr(span.offset, span.length).ends_with("  ")) {	if (span.length > 0) {	^formatter_test$
clause-word-without-parenthesis	compiler/frontend/src/recognizer_declarators.cpp	is_specification_clause(token)) {	is_specification_clause(token) && tokens[cursor + 1].is_punctuator("(")) {	^conformance_grammar_productions$
pure-verified-order	compiler/frontend/src/recognizer_scan.cpp	if (is_specifier(tokens, index + 1, "verified") && specifier_introduces_declaration(tokens, index + 1)) {	if (false && is_specifier(tokens, index + 1, "verified") && specifier_introduces_declaration(tokens, index + 1)) {	^conformance_grammar_productions$
math-declaration-without-law	compiler/driver/src/pipeline.cpp	(!syntax.laws.empty() || frontend::writes_mathematics(stream))	(!syntax.laws.empty())	^conformance_grammar_productions$
math-dependent-observation-identity	compiler/artifact/src/evidence_scalar.cpp	if (const auto it = dependents.find(identity); it != dependents.end())	if (const auto it = dependents.begin(); it != dependents.end())	^e2e_math_types$
math-quotient-call-same-function	compiler/artifact/src/evidence_scalar.cpp	if (left.parts[0] != right.parts[0])	if (false && left.parts[0] != right.parts[0])	^e2e_math_types$
math-quotient-call-same-argument	compiler/artifact/src/evidence_scalar.cpp	if (left.parts[j] != right.parts[j])	if (false && left.parts[j] != right.parts[j])	^e2e_math_types$
math-congruence-same-function	compiler/artifact/src/evidence_relations.cpp	x.tag != y.tag || x.slot != y.slot ||	x.tag != y.tag ||	^e2e_math_types$
math-congruence-every-argument	compiler/artifact/src/evidence_relations.cpp	for (std::size_t i = projection ? 1 : 0; i < x.parts.size() - (witnessed_read(x) ? 1 : 0); ++i) {	for (std::size_t i = x.parts.size(); i < x.parts.size() - (witnessed_read(x) ? 1 : 0); ++i) {	^e2e_math_types$
math-conversion-partial-natural	compiler/driver/src/math_scalar.cpp	check(from == "natural", n,	check(true, n,	^e2e_math_types$
math-conversion-integer-embedding	compiler/driver/src/math_scalar.cpp	? N{"toInt", 0, {std::move(inner)}} : inner;	? inner : inner;	^e2e_math_types$
collection-witness-exact	compiler/driver/src/math_encode.cpp	(fact->second == bound || fact->second == member)	(true || fact->second == bound || fact->second == member)	^e2e_collection_notation$
collection-witness-negated-arm	compiler/driver/src/math_encode.cpp	otherwise.facts.insert_or_assign(args[1].text, N{"imp", 0, {guard, N{"bottom"}}});	otherwise.facts.insert_or_assign(args[1].text, guard);	^e2e_collection_notation$
collection-member-known	compiler/driver/src/math_expressions.cpp	check(name == "size" || name == "contains" || name == "at", member,	check(true || name == "size" || name == "contains" || name == "at", member,	^e2e_collection_notation$
collection-member-dictionary	compiler/driver/src/math_encode.cpp	(n.form == Form::Member && (n.text.empty() || !dictionaries.contains(n.text)))	(n.form == Form::Member)	^e2e_collection_notation$
connective-equivalence-chain	compiler/frontend/src/formal_projection.cpp	other != left && other != kUnbalanced)	false && other != left && other != kUnbalanced)	^unit_connective_test$
connective-loose-operand	compiler/frontend/src/formal_projection.cpp	loose != last) {	loose == kUnbalanced) {	^unit_connective_test$
connective-malformed-category	compiler/frontend/src/projection.cpp	formula.malformed ? diagnostics::Category::CpplSyntax : diagnostics::Category::UnsupportedSemantics;	diagnostics::Category::UnsupportedSemantics;	^(unit_connective_test|negative_connectives)$
math-equivalence-chain	compiler/driver/src/math_parser.cpp	if (equivalence && equivalent)	if (false && equivalence && equivalent)	^unit_math_parser_test$
contract-repeated-ensures-conjoined	compiler/elaboration/src/elaborate_contracts.cpp	ensured = conjoin(std::move(ensured), std::move(parts[index].first));	static_cast<void>(parts[index]);	^e2e_repeated_clauses$
contract-repeated-premises-conjoined	compiler/elaboration/src/elaborate_contracts.cpp	premise = std::move(both);	static_cast<void>(both);	^(e2e_repeated_clauses|e2e_applied_laws)$
contract-single-invariant	compiler/frontend/src/recognizer.cpp	kind == ClauseKind::Expects || kind == ClauseKind::Ensures;	kind == ClauseKind::Expects || kind == ClauseKind::Ensures || kind == ClauseKind::Invariant;	^(e2e_repeated_clauses|negative_written_proofs|unit_recognizer_test)$
law-premise-defined-before-assumed	compiler/obligations/src/generate.cpp	program.obligations.push_back(std::move(defined));	static_cast<void>(defined);	^e2e_repeated_clauses$
owed-clause-premise-recorded	compiler/obligations/src/generate_cases.cpp	if (unproven != nullptr)	if (false && unproven != nullptr)	^e2e_repeated_clauses$
owed-clause-is-the-premise	compiler/obligations/src/law_evidence.cpp	if (premises.empty() || !(whole_premise(premises) == unproven)) {	if (premises.empty() || (false && !(whole_premise(premises) == unproven))) {	^e2e_repeated_clauses$
owed-clause-not-established	compiler/obligations/src/law_evidence.cpp	!scoped_evidence(context, clause, binders, standing, automation, unrecorded).has_value();	!scoped_evidence(context, clause, binders, standing, automation, unrecorded).has_value() || true;	^e2e_repeated_clauses$
owed-clause-applied-not-standing	compiler/obligations/src/law_evidence.cpp	return premises.size() == 1 || !std::ranges::contains(body.assumptions, clause, &Assumed::second);	return premises.size() == 1 || std::ranges::contains(body.assumptions, clause, &Assumed::second);	^e2e_repeated_clauses$
owed-clause-applied-alone	compiler/obligations/src/law_evidence.cpp	return premises.size() == 1 || !std::ranges::contains(body.assumptions, clause, &Assumed::second);	return !std::ranges::contains(body.assumptions, clause, &Assumed::second);	^e2e_repeated_clauses$
owed-clause-not-supposed	compiler/obligations/src/law_evidence.cpp	return !std::ranges::contains(supposed, clause);	return !std::ranges::contains(supposed, clause) || true;	^e2e_repeated_clauses$
owed-clause-same-conclusion	compiler/obligations/src/law_evidence.cpp	if (supposes && *offered == *concluded) {	if (supposes) {	^e2e_repeated_clauses$
owed-clause-of-a-trusted-law	compiler/obligations/src/law_evidence.cpp	law = trusted->law;	static_cast<void>(trusted);	^e2e_repeated_clauses$
owed-clause-of-a-discharging-proof	compiler/obligations/src/law_evidence.cpp	law = proof->law;	law = std::nullopt;	^e2e_repeated_clauses$
law-body-stands-at-its-law	compiler/obligations/src/status.cpp	return stated != obligations.end() && stated->range.begin == written;	return stated != obligations.end();	^unit_trust_closure_test$
law-body-of-an-unknown-place	compiler/obligations/src/status.cpp	if (!law.has_value() || !written.is_valid()) {	if (!law.has_value()) {	^unit_trust_closure_test$
law-body-where-the-law-is-stated	compiler/obligations/src/status.cpp	return obligation.origin == Origin::LawProposition && obligation.law == law;	return obligation.law == law;	^unit_trust_closure_test$
law-body-declared-as-a-law	compiler/obligations/src/law_evidence.cpp	return (program.law_body(proof.law, proof.range.begin) ? "law '" : "proof '") + proof.name + "'";	return (false && program.law_body(proof.law, proof.range.begin) ? "law '" : "proof '") + proof.name + "'";	^(e2e_repeated_clauses|negative_named_laws)$
law-body-named-as-a-law	compiler/obligations/src/law_evidence.cpp	written != program.proofs.end() && program.law_body(written->law, written->range.begin));	false && written != program.proofs.end() && program.law_body(written->law, written->range.begin));	^negative_named_laws$
law-body-not-accepted	compiler/automation/src/evidence.cpp	} else if (written != nullptr && program.law_body(written->law, written->range.begin)) {	} else if (false && written != nullptr && program.law_body(written->law, written->range.begin)) {	^negative_refused_twins$
law-body-omits-a-case	compiler/obligations/src/generate_cases.cpp	arm.label + "' of " + declared_as(body.proof, body.program);	arm.label + "' of proof '" + body.proof.name + "'";	^e2e_trust_closure$
law-body-left-unread	compiler/elaboration/src/elaborate_proofs.cpp	if (claimed == nullptr || !admitted_laws.contains(claimed->usr)) {	if (claimed == nullptr) {	^negative_named_laws$
inferred-law-body-keeps-its-premise	compiler/elaboration/src/inferred_bindings.cpp	.inline_law; written.has_value()) {	.inline_law; false && written.has_value()) {	^(e2e_proof_bindings|negative_proof_bindings)$
inferred-law-body-named-as-a-law	compiler/elaboration/src/inferred_bindings.cpp	cited->law_body = true;	cited->law_body = false;	^negative_proof_bindings$
proof-without-a-goal-is-refused	compiler/obligations/src/generate_written_proofs.cpp	!has_goal || refused.contains(named->proof.value)) {	refused.contains(named->proof.value)) {	^negative_named_laws$
proof-behind-a-cycle	compiler/obligations/src/generate_written_proofs.cpp	const std::string message = start == path.begin() || start == path.end()	const std::string message = start == path.begin() || true	^negative_named_laws$
collection-member-index-is-at	clang/src/domains.cpp	observation->name == "operator[]" && observation->member ? "at" : observation->name;	observation->name;	^e2e_collection_member_calls$
collection-member-only-observations	clang/src/domains.cpp	if (count != 2 || (name != "contains" && name != "at"))	if (count != 2)	^e2e_collection_member_calls$
existential-defined-every-value	compiler/obligations/src/generate_propositions.cpp	required = named ? std::move(*some) : kernel::Proposition::disjunction(std::move(*every), std::move(*some));	required = named ? std::move(*some) : std::move(*some);	^e2e_repeated_clauses$
builtin-expect-value-is-operand	clang/src/expectations.cpp	return clang_Cursor_getArgument(cursor, 0);	return clang_Cursor_getArgument(cursor, 1);	^e2e_builtin_expect$
builtin-expect-names-the-builtin	clang/src/expectations.cpp	return symbol_of(callee) == "c:@F@__builtin_expect";	return symbol_of(callee).starts_with("c:@F@__builtin_expect");	^negative_builtin_expect$
builtin-expect-constant-asked	clang/src/expectations.cpp	if (unit.has_value() && !unit->has_errors && !noted.written.empty()) {	if (unit.has_value() && !unit->has_errors && false) {	^unit_expectations_test$|^negative_builtin_expect$
builtin-expect-text-kept-in-place	clang/src/expectations.cpp	text += resumed_at(expectation.closing);	text += resumed_at({});	^unit_expectations_test$
builtin-expect-error-elsewhere	clang/src/expectations.cpp	const bool unanswered = !errors || std::ranges::any_of(	const bool unanswered = !errors && std::ranges::any_of(	^unit_expectations_test$
builtin-expect-begun-by-macro	clang/src/expectations.cpp	if (noted == nullptr || clang_Location_isFromMainFile(first) == 0 || clang_Location_isFromMainFile(past) == 0) {	if (noted == nullptr) {	^unit_expectations_test$
builtin-expect-closed-by-macro	clang/src/expectations.cpp	if (bytes == nullptr || begin >= end || end > size || bytes[end - 1] != ')') {	if (bytes == nullptr || begin >= end || end > size) {	^unit_expectations_test$
builtin-expect-followed	clang/src/expectations.cpp	if (const std::optional<std::string> reason = evaluated_apart(expectation)) {	if (const std::optional<std::string> reason = evaluated_apart(expectation); reason && false) {	^negative_builtin_expect$
builtin-expect-named-constructs	clang/src/expectations.cpp	if (std::optional<std::string> reason = shown_apart(cursor, parts)) {	if (std::optional<std::string> reason = shown_apart(cursor, parts); reason && false) {	^negative_builtin_expect$
builtin-expect-consteval-branch	clang/src/expectations.cpp	if (parts.empty() || clang_getCursorKind(parts.front()) == CXCursor_CompoundStmt) {	if (parts.empty()) {	^negative_builtin_expect$
builtin-expect-listed-object	clang/src/expectations.cpp	return object_made(clang_getCursorType(cursor));	return std::nullopt;	^negative_builtin_expect$
builtin-expect-listed-array	clang/src/expectations.cpp	while (made.kind == CXType_ConstantArray) {	while (made.kind == CXType_ConstantArray && false) {	^negative_builtin_expect$
builtin-expect-unnamed-node	clang/src/expectations.cpp	if (is_wrapper(cursor, parts)) {	if (is_wrapper(cursor, parts) || true) {	^negative_builtin_expect$
builtin-expect-property	clang/src/expectations.cpp	if (clang_Cursor_isNull(clang_getCursorReferenced(cursor)) == 0) {	if (clang_Cursor_isNull(clang_getCursorReferenced(cursor)) >= 0) {	^unit_expectations_test$
builtin-expect-rounded	clang/src/expectations.cpp	return may_be_rounded(clang_getCursorType(part)); })) {	return may_be_rounded(clang_getCursorType(part)) && false; })) {	^negative_builtin_expect$
builtin-expect-rounded-in-a-vector	clang/src/expectations.cpp	return floating_type(type) || kind == CXType_Complex || kind == CXType_Vector || kind == CXType_ExtVector;	return floating_type(type) || kind == CXType_Half;	^unit_expectations_test$
builtin-expect-write-in-order	clang/src/expectations.cpp	(!in_order || parts.empty() || !names_a_value(parts.front()))) {	((!in_order && false) || parts.empty() || !names_a_value(parts.front()))) {	^negative_builtin_expect$
builtin-expect-write-by-reference	clang/src/expectations.cpp	clang_equalTypes(type, clang_getNonReferenceType(type)) != 0;	clang_equalTypes(type, clang_getNonReferenceType(type)) >= 0;	^negative_builtin_expect$
builtin-expect-write-to-an-element	clang/src/expectations.cpp	return clang_getCursorKind(named) == CXCursor_DeclRefExpr &&	return clang_getCursorKind(named) >= 0 &&	^negative_builtin_expect$
builtin-expect-callee-returned	clang/src/expectations.cpp	value_type(clang_getCursorType(cursor))) == 0) {	value_type(clang_getCursorType(cursor))) < 0) {	^negative_builtin_expect$
builtin-expect-conversion	clang/src/expectations.cpp	if ((kind != CXCursor_FunctionDecl && kind != CXCursor_CXXMethod) ||	if ((kind != CXCursor_FunctionDecl && kind != CXCursor_CXXMethod && kind != CXCursor_ConversionFunction) ||	^negative_builtin_expect$
builtin-expect-undefined-callee	clang/src/expectations.cpp	if (clang_Cursor_isNull(definition) != 0) {	if (clang_Cursor_isNull(definition) > 1) {	^negative_builtin_expect$
builtin-expect-virtual-callee	clang/src/expectations.cpp	if (clang_CXXMethod_isVirtual(callee) != 0) {	if (clang_CXXMethod_isVirtual(callee) > 1) {	^negative_builtin_expect$
builtin-expect-default-argument	clang/src/expectations.cpp	if (is_default_argument(clang_Cursor_getArgument(cursor, static_cast<unsigned>(index)))) {	if (is_default_argument(clang_Cursor_getArgument(cursor, static_cast<unsigned>(index))) && false) {	^negative_builtin_expect$
builtin-expect-followed-to-a-bound	clang/src/expectations.cpp	if (met >= kMaxConstructs) {	if (met >= kMaxConstructs && false) {	^unit_expectations_test$
array-parameter-refused	clang/src/passed_objects.cpp	return refused;	return std::nullopt;	^negative_pointer_spellings$
array-binder-of-a-law	clang/src/passed_objects.cpp	if (projected || std::ranges::contains(selection.law_offsets, offset)) {	if (projected) {	^negative_pointer_spellings$
array-binder-of-a-proof	clang/src/passed_objects.cpp	take(clang_getCursorSpelling(function)).starts_with(selection.specification_prefix);	false;	^negative_pointer_spellings$
array-parameter-nothing-names	clang/src/passed_objects.cpp	if (!in_code &&	if (!in_code && false &&	^negative_(struct_values|pointer_spellings)$
array-parameter-the-code-names	clang/src/passed_objects.cpp	const bool in_code = clang_Cursor_isNull(code) == 0 && names_parameter(code, at);	const bool in_code = clang_Cursor_isNull(code) == 0 && false;	^negative_pointer_spellings$
array-parameter-a-clause-names	clang/src/passed_objects.cpp	return stated_of_it(probe) && names_it(probe); })) {	return stated_of_it(probe) && names_it(probe) && false; })) {	^negative_pointer_spellings$
array-parameter-expects-names	compiler/analysis/src/analyze.cpp	std::ranges::for_each(contract.precondition_names, state);	static_cast<void>(0);	^negative_pointer_spellings$
array-parameter-another-ensures-names	compiler/analysis/src/analyze.cpp	std::ranges::for_each(contract.further_postcondition_names, state);	static_cast<void>(0);	^negative_pointer_spellings$
array-parameter-decreases-names	compiler/analysis/src/analyze.cpp	std::ranges::for_each(contract.measure_names, state);	static_cast<void>(0);	^negative_pointer_spellings$
array-parameter-an-index-names	compiler/analysis/src/analyze.cpp	std::ranges::for_each(contract.dependent_parameters, state, &frontend::MembershipProbe::name);	static_cast<void>(0);	^negative_pointer_spellings$
array-parameter-a-result-index-names	compiler/analysis/src/analyze.cpp	state(contract.dependent_result.name);	static_cast<void>(0);	^negative_pointer_spellings$
array-parameter-a-proposition-names	compiler/analysis/src/analyze.cpp	if (clause != stated.end())	if (clause != stated.end() && false)	^negative_pointer_spellings$
spelled-element-of-an-alias-template	clang/src/written_types.cpp	if (family && clang_getCursorKind(*family) == CXCursor_TypeAliasTemplateDecl) {	if (family && false) {	^(unit_written_types_test|negative_element_spellings)$
spelled-element-by-its-argument	clang/src/written_types.cpp	return clang_Type_getTemplateArgumentAsType(written, at);	return clang_Type_getTemplateArgumentAsType(written, at & 0U);	^(unit_written_types_test|negative_element_spellings)$
spelled-element-behind-other-parameters	clang/src/written_types.cpp	} else if (kind != CXCursor_NonTypeTemplateParameter && kind != CXCursor_TemplateTemplateParameter) {	} else {	^unit_written_types_test$
spelled-element-of-a-pack	clang/src/written_types.cpp	if (spelling == own || spelling == own + "...")	if (spelling == own)	^(unit_written_types_test|negative_element_spellings)$
spelled-element-volatile	clang/src/written_types.cpp	return clang_isVolatileQualifiedType(canonical) == clang_isVolatileQualifiedType(element) &&	return true &&	^unit_written_types_test$
spelled-element-formed-by-a-pattern	clang/src/written_types.cpp	clang_equalTypes(clang_getUnqualifiedType(canonical), clang_getUnqualifiedType(element)) != 0;	true;	^unit_written_types_test$
spelled-element-of-the-class-named	clang/src/written_types.cpp	if (family && template_name(written) == take(clang_getCursorSpelling(declaration)) && spells(argument, element))	if (family && spells(argument, element))	^unit_written_types_test$
spelled-element-of-no-declaration	clang/src/written_types.cpp	return spelled_canonically(written) ? canonical : kUnfollowed;	return canonical;	^unit_written_types_test$
spelled-element-by-decltype	clang/src/written_types.cpp	if (!take(clang_getTypeSpelling(clang_getUnqualifiedType(written))).starts_with("decltype("))	if (true || !take(clang_getTypeSpelling(clang_getUnqualifiedType(written))).starts_with("decltype("))	^(unit_written_types_test|negative_element_spellings)$
spelled-element-by-auto	clang/src/written_types.cpp	if (written.kind == CXType_Auto) {	if (written.kind == CXType_Auto && owner.data[0] == nullptr) {	^(unit_written_types_test|negative_element_spellings)$
spelled-element-of-a-scoped-name	clang/src/written_types.cpp	if (const auto object = named_object(value))	if (const auto object = named_object(value); object && written.kind == CXType_Invalid)	^(unit_written_types_test|negative_element_spellings)$
spelled-element-by-a-construction	clang/src/written_types.cpp	return WrittenType{value, clang_getCursorType(value)};	return std::nullopt;	^unit_written_types_test$
spelled-element-made-by-the-library	clang/src/written_types.cpp	return in_std(callee) ? made_by_library(value, written)	return !in_std(callee) && in_std(callee) ? made_by_library(value, written)	^unit_written_types_test$
spelled-element-taken-by-the-library	clang/src/written_types.cpp	clang_getCanonicalType(clang_getCursorType(operand)).kind == CXType_Record)	clang_getCanonicalType(clang_getCursorType(operand)).kind == CXType_Invalid)	^unit_written_types_test$
spelled-element-of-a-moved-object	clang/src/written_types.cpp	return named_object(bridge::strip_parens(moved_operand_of(copied).value_or(copied)));	return named_object(bridge::strip_parens(copied));	^negative_element_spellings$
spelled-element-unfollowed-beside-a-refinement	clang/src/refinements.cpp	if (element.type.kind == CXType_Invalid && (known == nullptr || known->empty())) {	if (element.type.kind == CXType_Invalid) {	^negative_element_spellings$
spelled-element-unfollowed-without-one	clang/src/refinements.cpp	if (element.type.kind == CXType_Invalid && (known == nullptr || known->empty())) {	if (element.type.kind == CXType_Invalid && known == nullptr) {	^negative_element_spellings$
spelled-element-of-an-array-without-one	clang/src/refinements.cpp	if (known.empty()) {	if (known.empty() && false) {	^negative_element_spellings$
spelled-element-given-to-an-alias-template	clang/src/refinements.cpp	stated.push_back(clang_Type_getTemplateArgumentAsType(array, static_cast<unsigned>(at)));	static_cast<void>(clang_Type_getTemplateArgumentAsType(array, static_cast<unsigned>(at)));	^negative_element_spellings$
spelled-element-hidden-by-a-pattern	clang/src/library_arguments.cpp	refined_library_argument(alias, refused, known, nested || pattern, depth + 1)	refined_library_argument(alias, refused, known, nested, depth + 1)	^negative_element_spellings$
spelled-component-behind-a-pointer	clang/src/library_arguments.cpp	designates ? LibraryTemplates::Every : LibraryTemplates::Sums	designates ? LibraryTemplates::Contents : LibraryTemplates::Sums	^negative_element_spellings$
container-refinement-of-the-root	clang/src/sequence_statements.cpp	root.type.refinements = std::move(*resolved);	static_cast<void>(std::move(*resolved));	^negative_container_refinements$
container-refinement-where-it-is-made	clang/src/sequence_statements.cpp	                declaration, root.type);	                declaration, type);	^negative_container_refinements$
container-refinement-by-decltype	clang/src/refinements.cpp	if (const auto origin = reading.computed ? computed_from(written.owner, written.type) : std::nullopt) {	if (const auto origin = reading.computed && step > 64 ? computed_from(written.owner, written.type) : std::nullopt) {	^(unit_written_types_test|negative_container_refinements)$
computed-type-of-another-object-refused	clang/src/refinements.cpp	return named_refinements({declared, written}, known, {}, applications);	return named_refinements({declared, written}, known, {.computed = true}, applications);	^unit_written_types_test$
index-of-another-application	clang/src/refinements.cpp	: !names.empty() && names.front() == offset;	: !names.empty();	^negative_index_spellings$
index-of-another-argument	clang/src/refinements.cpp	argument ? names.size() == 2 && names.back() == offset	argument ? names.size() >= 2	^unit_written_types_test$
index-behind-a-scope	clang/src/refinements.cpp	if (next < tokens.size() && tokens[next].spelling == "::")	if (next < tokens.size() && tokens[next].spelling == "::" && scope > tokens[next].begin)	^negative_index_spellings$
index-behind-the-arguments-of-a-scope	clang/src/refinements.cpp	open += token == "<" ? 1 : token == ">" ? -1 : token == ">>" ? -2 : 0;	open += token == "<" ? 1 : token == ">" ? -1 : 0;	^negative_index_spellings$
index-behind-an-alias-of-a-reference	clang/src/refinements.cpp	return named_refinements({declaration, clang_getCursorType(declaration)}, known, {.referred = true});	return named_refinements({declaration, clang_getNonReferenceType(clang_getCursorType(declaration))}, known, {});	^negative_index_spellings$
index-of-an-element-in-the-pattern	clang/src/refinements.cpp	WrittenType element = written_element_type(declared, written);	WrittenType element{declared, written_element_type(declared, written).type};	^negative_index_spellings$
refinement-hidden-by-an-attribute	clang/src/refinements.cpp	if (!hidden && !is_reference(clang_getCanonicalType(own)))	if (!is_reference(clang_getCanonicalType(own)))	^negative_index_spellings$
refinement-of-a-reference	clang/src/refinements.cpp	if (!hidden && !is_reference(clang_getCanonicalType(own)))	if (!hidden)	^negative_index_spellings$
comma-proposition-refused	clang/src/bridge.cpp	refuse(detail::stated_comma_refusals(collector));	static_cast<void>(detail::stated_comma_refusals(collector));	^negative_comma_propositions$
comma-proposition-enclosed	clang/src/stated_commas.cpp	(clang_getCursorKind(cursor) != CXCursor_ParenExpr &&	(true &&	^negative_comma_propositions$
comma-proposition-converted	clang/src/stated_commas.cpp	clang_equalRanges(clang_getCursorExtent(cursor), clang_getCursorExtent(parts.front())) == 0)) {	true)) {	^negative_comma_propositions$
comma-proposition-place	clang/src/stated_commas.cpp	at = clang_getTokenLocation(unit, tokens[index]);	static_cast<void>(at);	^negative_comma_propositions$
comma-proposition-quantifier-body	clang/src/stated_commas.cpp	read(*body, shape.children.front(), true);	read(*body, shape.children.front(), false);	^negative_comma_propositions$
comma-proposition-indexed-binder	clang/src/stated_commas.cpp	if (body && !shape.dependent_refinement.empty()) {	if (body && !shape.dependent_refinement.empty() && false) {	^negative_comma_propositions$
comma-proposition-negated-body	compiler/frontend/src/formal_projection.cpp	.negated = true}	.negated = false}	^negative_comma_propositions$
comma-proposition-operand	clang/src/stated_commas.cpp	read(operands[index], shape.children[index], false);	read(operands[index], shape.children[index], true);	^negative_comma_propositions$
comma-proposition-once	clang/src/stated_commas.cpp	if (!std::ranges::contains(refusals, refusal.location, &Diagnostic::location)) {	if (true) {	^negative_comma_propositions$
comma-proposition-of-a-law	clang/src/stated_commas.cpp	if (std::ranges::contains(selection.law_offsets, physical_offset(function))) {	if (std::ranges::contains(selection.law_offsets, physical_offset(function)) && false) {	^negative_comma_propositions$
comma-proposition-of-a-clause	clang/src/stated_commas.cpp	(clang_getCursorResultType(function).kind == CXType_Bool ||	(false ||	^negative_comma_propositions$
comma-proposition-of-a-proof	clang/src/stated_commas.cpp	name.starts_with(selection.specification_prefix + "assumption_"));	false);	^negative_comma_propositions$
comma-proposition-of-a-loop	clang/src/stated_commas.cpp	found.selection->specification_prefix + "invariant_"	found.selection->specification_prefix + "variant_"	^negative_comma_propositions$
comma-proposition-loop-form	clang/src/stated_commas.cpp	form == forms.end() ? source::ProjectionShape{} : form->shape, true);	form == forms.end() || true ? source::ProjectionShape{} : form->shape, true);	^negative_comma_propositions$
existential-defined-some-value	compiler/obligations/src/generate_propositions.cpp	required = named ? std::move(*some) : kernel::Proposition::disjunction(std::move(*every), std::move(*some));	required = named ? std::move(*some) : std::move(*every);	^e2e_repeated_clauses$
clause-read-drops-qualifiers	clang/src/conversions.cpp	clang_equalTypes(clang_getUnqualifiedType(outer), clang_getUnqualifiedType(inner)) != 0);	false);	^e2e_pointer_clauses$
volatile-read-refused	clang/src/conversions.cpp	(clang_isVolatileQualifiedType(inner) == 0 &&	(true &&	^negative_(volatile_storage|global_constants)$
volatile-sample-type	clang/src/static_storage.cpp	clang_equalTypes(*value, clang_getUnqualifiedType(clang_getCanonicalType(destination)))	clang_getCanonicalType(destination).kind != CXType_Invalid	^negative_volatile_storage$
volatile-sample-effect	clang/src/static_storage.cpp	volatile_input(clang_getCursorType(clang_getCursorReferenced(body)))	false	^negative_volatile_storage$
volatile-sample-refinement	clang/src/declarations.cpp	!runs_unsafe && type.refinements.empty() &&	!runs_unsafe &&	^negative_volatile_storage$
volatile-sample-entry	clang/src/static_storage.cpp	verified ? volatile_input(written).value_or(written)	verified ? written	^scenario_concurrency_shared_values$
volatile-sample-cast	clang/src/refused_casts.cpp	operand && clang_isVolatileQualifiedType(clang_getCanonicalType(clang_getCursorType(*operand))) &&	false && operand && clang_isVolatileQualifiedType(clang_getCanonicalType(clang_getCursorType(*operand))) &&	^negative_volatile_storage$
volatile-read-without-a-node-refused	clang/src/expressions.cpp	refused = volatile_read_refusal(cursor)) {	refused = std::optional<std::string>{}) {	^negative_volatile_storage$
volatile-update-refused	clang/src/writes.cpp	refused = volatile_read_refusal(target)) {	refused = std::optional<std::string>{}) {	^negative_volatile_storage$
volatile-by-its-access	clang/src/conversions.cpp	clang_getCanonicalType(clang_getCursorType(expression));	clang_getCanonicalType(clang_getCursorType(clang_getCursorReferenced(expression)));	^negative_volatile_storage$
typed-index-value-path	compiler/artifact/src/evidence_schema.cpp	relations.path(N{"value", 0, {a}}, N{"value", 0, {b}})	relations.path(N{"value", 0, {a}}, N{"value", 0, {a}})	^(unit_evidence_test|e2e_typed_laws)$
typed-law-strict-order-numeric	compiler/driver/src/math_typed.cpp	n.tag == "le" || n.tag == "lt" ||	n.tag == "le" ||	^e2e_typed_laws$
typed-law-boolean-cases	compiler/artifact/src/evidence_inductive.cpp	for (const auto* truth : {"top", "bottom"})	for (const auto* truth : {"top", "top"})	^(unit_evidence_test|e2e_typed_laws)$
law-premise-list-not-comma	compiler/driver/src/math_mode.cpp	(booleans && position != 1)) && listed_premises(stream, decl)	(booleans && position != 1)) && false && listed_premises(stream, decl)	^e2e_typed_laws$
proof-binding-name-is-new	compiler/elaboration/src/elaborate_statements.cpp	if (std::ranges::find(assumed, statement.reference) != assumed.end() ||	if (false ||	^negative_proof_bindings$
proof-binding-body-states-proposition	compiler/frontend/src/recognizer_proofs.cpp	if (!annotated) {	if (false) {	^(negative_proof_bindings|unit_recognizer_test)$
proof-binding-proposition-needs-evidence	compiler/elaboration/src/elaborate_statements.cpp	if (statement.evidence.empty() && statement.body_span.length == 0) {	if (false) {	^negative_proof_bindings$
proof-binding-equivalence-delimiter	compiler/frontend/src/recognizer_proofs.cpp	return at > 0 &&	return false && at > 0 &&	^(e2e_proof_bindings|unit_recognizer_test)$
inferred-premise-left-to-scope	compiler/elaboration/src/inferred_bindings.cpp	arguments.size() >= cited.parameters.size()	arguments.size() > cited.parameters.size()	^(e2e_proof_bindings|negative_proof_bindings)$
inferred-binder-moves-in	compiler/elaboration/src/inferred_bindings.cpp	at -= 1U;	at -= 0U;	^e2e_proof_bindings$
inferred-parameters-moved	compiler/elaboration/src/inferred_bindings.cpp	at += by;	at += 0U;	^e2e_proof_bindings$
inferred-restated-zero-arm	compiler/elaboration/src/inferred_bindings.cpp	return subject < original;	return subject + 1U < original;	^e2e_proof_bindings$
inferred-premise-makes-a-proposition	compiler/elaboration/src/inferred_bindings.cpp	implication.type = vir::Type::proposition();	implication.type = stated.type;	^e2e_proof_bindings$
inferred-quantifier-makes-a-proposition	compiler/elaboration/src/inferred_bindings.cpp	closed.type = vir::Type::proposition();	closed.type = quantified.body.front().type;	^e2e_proof_bindings$
value-binding-name-is-new	compiler/elaboration/src/elaborate_statements.cpp	std::ranges::find(values_from, value_names.end(), statement.reference) != value_names.end()) {	(false && std::ranges::find(values_from, value_names.end(), statement.reference) != value_names.end())) {	^negative_proof_bindings$
value-binding-type-written	compiler/elaboration/src/elaborate_statements.cpp	if (!declared.has_value() || !(*declared == value->type)) {	if (!declared.has_value()) {	^negative_proof_bindings$
value-binding-scope-ends-with-block	compiler/elaboration/src/elaborate_statements.cpp	aliases.resize(block_aliases);	static_cast<void>(block_aliases);	^e2e_proof_bindings$
complementary-order-converts	compiler/obligations/src/generate_evidence.cpp	order_lemma(from, *to).has_value());	false);	^e2e_complementary_orders$
complementary-order-is-the-same-order	compiler/obligations/src/generate_evidence.cpp	if (!stated || !wanted || stated->type != wanted->type || stated->op != wanted->op)	if (!stated || !wanted || stated->type != wanted->type)	^e2e_complementary_orders$
complementary-order-of-the-same-operands	compiler/obligations/src/generate_evidence.cpp	if (!same && !(symmetric && stated->left == wanted->right && stated->right == wanted->left))	if (false && !same && !symmetric)	^e2e_complementary_orders$
bool-case-true-holds-the-subject	compiler/decomposition/src/boolean.cpp	sum.cases.push_back(CaseDescriptor{CaseLabel{"true", false}, subject.expression, {}});	sum.cases.push_back(CaseDescriptor{CaseLabel{"true", false}, negated, {}});	^e2e_bool_cases$
bool-case-labels-reserved	compiler/decomposition/include/cppl/decomposition/labels.hpp	"components", "true", "false",	"components",	^e2e_bool_cases$
trusted-proof-refused	compiler/frontend/src/recognizer_proofs.cpp	const bool trusted = index > 0 && tokens[index - 1].is_identifier("trusted");	const bool trusted = false;	^negative_written_proofs$
proof-expects-refused	compiler/frontend/src/recognizer_proofs.cpp	(trusted || (is_specification_clause(tokens[close + 1]) && !tokens[close + 1].is_identifier("proves")))) {	trusted) {	^negative_written_proofs$
proof-later-clause-refused	compiler/frontend/src/recognizer_proofs.cpp	const bool clause = body_open < tokens.size() && is_specification_clause(tokens[body_open]);	const bool clause = body_open < tokens.size() && is_specification_clause(tokens[body_open]) && close == 0;	^(unit_recognizer_test|negative_written_proofs)$
law-invariant-read	compiler/frontend/src/recognizer_laws.cpp	return tokens[at].is_identifier("invariant") ? std::optional{ClauseKind::Invariant} : clause_kind(tokens[at]);	return clause_kind(tokens[at]);	^(unit_recognizer_test|negative_written_proofs)$
law-invariant-refused	compiler/frontend/src/recognizer_laws.cpp	if (*kind == ClauseKind::Decreases || *kind == ClauseKind::Invariant) {	if (*kind == ClauseKind::Decreases) {	^(unit_recognizer_test|negative_written_proofs)$
class-law-evidence-object-supplied	compiler/elaboration/src/elaborate_statements.cpp	if (evidence.has_value() && law_owner != nullptr && law_owner->has_value() &&	if (false && evidence.has_value() && law_owner != nullptr && law_owner->has_value() &&	^e2e_class_law_evidence$
math-binding-term-domain	compiler/driver/src/math_proofs.cpp	check(reading.types.at(i) == result.parts[0], law,	check(true || reading.types.at(i) == result.parts[0], law,	^e2e_math_proof_bindings$
math-binding-named-witness	compiler/driver/src/math_proofs.cpp	if (!premises.at(i).name.empty() && facts.parts[i] == condition)	if (facts.parts[i] == condition)	^e2e_math_proof_bindings$
math-binding-case-witness	compiler/driver/src/math_proofs.cpp	if (cases[i] == condition)	if (false && cases[i] == condition)	^e2e_math_proof_bindings$
math-binding-scope-kept	compiler/driver/src/math_typed.cpp	auto restated = artifact::rebase_schema(*premise.established, premise.scope, sequent.binders.size());	auto restated = artifact::rebase_schema(*premise.established, premise.scope, premise.scope);	^e2e_math_proof_bindings$
collection-guard-disjunction	compiler/artifact/src/evidence_definitions.cpp	enter(n.tag == "or" ? negated : first);	enter(first);	^e2e_collection_notation$
collection-guard-second-arm	compiler/artifact/src/evidence_definitions.cpp	enter(negated);	enter(first);	^e2e_collection_notation$
math-application-closed-law	compiler/driver/src/math_typed.cpp	if (std::ranges::any_of(prior.statement.parts.at(0).parts, value))	if (true)	^e2e_math_proof_bindings$
math-value-type-checked	compiler/driver/src/math_proofs.cpp	check(reading.types.at(0) == reading.sorts.at(0), law,	check(true || reading.types.at(0) == reading.sorts.at(0), law,	^e2e_math_value_bindings$
math-value-capture-avoided	compiler/driver/src/math_proofs.cpp	if (uses(value, binder))	if (false && uses(value, binder))	^e2e_math_value_bindings$
math-value-name-fresh	compiler/driver/src/math_proofs.cpp	std::ranges::any_of(definitions, [&](const auto& definition) { return definition.first == name; });	false;	^e2e_math_value_bindings$
math-value-annotation-kind	compiler/driver/src/math_proofs.cpp	(**binder)[0].text == (applied ? "@Family" : "@Type");	true;	^e2e_math_value_bindings$
math-value-scope-ended	compiler/driver/src/math_proofs.cpp	definitions.erase(definitions.begin() + static_cast<std::ptrdiff_t>(mark), definitions.end());	(void)mark;	^e2e_math_value_bindings$
math-binding-guard-witness	compiler/driver/src/math_proofs.cpp	if (guards[i] == condition)	if (false && guards[i] == condition)	^e2e_math_proof_bindings$
math-binding-guard-negated	compiler/driver/src/math_proofs.cpp	const N guard = n.tag != "or" ? first	const N guard = true ? first	^e2e_math_proof_bindings$
math-statement-owed-antecedent	compiler/driver/src/math_proof_statements.cpp	while (!wanted(result) && binary(result, "==>")) {	while (false && !wanted(result) && binary(result, "==>")) {	^e2e_math_proof_statements$
math-statement-rewrite-occurs	compiler/driver/src/math_proof_statements.cpp	check(count != 0, law,	check(true, law,	^e2e_math_proof_statements$
math-statement-transport-antecedent	compiler/driver/src/math_proof_statements.cpp	if (to && from) {	if (false && to && from) {	^e2e_math_proof_statements$
math-statement-case-twice	compiler/driver/src/math_proof_statements.cpp	check(slot == nullptr, law,	check(true, law,	^e2e_math_proof_statements$
math-statement-case-missing	compiler/driver/src/math_proof_statements.cpp	check(arms[k] != nullptr, law,	check(true, law,	^e2e_math_proof_statements$
math-statement-case-arity	compiler/driver/src/math_proof_statements.cpp	check(arm.omitted || arm.binders.size() == fields, law,	check(true, law,	^e2e_math_proof_statements$
math-statement-components-count	compiler/driver/src/math_proof_statements.cpp	check(arm.binders.size() == count, law,	check(true, law,	^e2e_math_proof_statements$
math-induction-chain	compiler/driver/src/math_proof_induction.cpp	check(natural || chain != nullptr || enumeration != nullptr, law,	check(true, law,	^e2e_math_proof_induction$
math-induction-arm-twice	compiler/driver/src/math_proof_induction.cpp	check(taken == nullptr, law,	check(true, law,	^e2e_math_proof_induction$
math-induction-arm-missing	compiler/driver/src/math_proof_induction.cpp	check(arms.at(k) != nullptr, law,	check(true, law,	^e2e_math_proof_induction$
math-induction-arity	compiler/driver/src/math_proof_induction.cpp	check(arms.at(k)->binders.size() == k, law,	check(true, law,	^e2e_math_proof_induction$
math-induction-generalised	compiler/driver/src/math_proof_induction.cpp	if (!about)	if (true || !about)	^e2e_math_proof_induction$
math-instance-fallback	compiler/driver/src/math_proofs.cpp	return instantiated(frame, *index, arguments, std::move(whole), *antecedents == 0, range);	return std::nullopt;	^e2e_math_proof_induction$
math-instance-restated	compiler/driver/src/math_proofs.cpp	restated.apply(whole);	(void)restated;	^e2e_math_proof_induction$
math-instance-within	compiler/driver/src/math_proofs.cpp	(n.tag == "imp" || n.tag == "within" || n.tag == "and" || n.tag == "or")) {	(n.tag == "imp" || n.tag == "and" || n.tag == "or")) {	^e2e_collection_terms$
math-instance-computed	compiler/driver/src/math_proofs.cpp	if (!antecedents && !arguments.empty())	if (false && !antecedents && !arguments.empty())	^e2e_collection_terms$
math-instance-settled	compiler/driver/src/math_proofs.cpp	settle(direct.owed);	(void)direct;	^e2e_collection_terms$
math-instance-accepted	compiler/driver/src/math_proof_statements.cpp	if (!proposed || !proposed->acceptance)	if (!proposed)	^e2e_collection_terms$
math-rewrite-law-typed	compiler/driver/src/math_proofs.cpp	if (uses(earlier[2], binder.text))	if (false && uses(earlier[2], binder.text))	^e2e_math_proof_induction$
math-case-subject-read	compiler/driver/src/math_typed.cpp	const bool inductive = subject("data");	const bool inductive = !inductives.empty();	^e2e_math_proof_induction$
math-case-subject-leading	compiler/driver/src/math_typed.cpp	if (leading->parts[0].tag == tag)	if (false)	^(e2e_math_proof_statements|e2e_math_proof_induction)$
math-case-match-opaque	compiler/driver/src/math_typed.cpp	const bool arithmetic = !product && !opaque && numeric(statement)	const bool arithmetic = !product && numeric(statement)	^e2e_math_proof_induction$
math-case-automatic	compiler/driver/src/math_proofs.cpp	statement.kind = frontend::ProofStatementKind::Induction;	statement.kind = frontend::ProofStatementKind::Reflexivity;	^e2e_math_proof_induction$
math-case-enumeration	compiler/driver/src/math_proof_induction.cpp	else if (statement.keyword.length == 0 &&	else if (false &&	^e2e_math_proof_induction$
math-binder-shadow	compiler/driver/src/math_elaboration.cpp	if (!scope.emplace(name.text, std::move(value)).second)	if (scope.insert_or_assign(name.text, std::move(value)).second && false)	^negative_math_declaration_errors$
math-binder-shadow-position	compiler/driver/src/math_elaboration.cpp	name.offset);	std::string_view::npos);	^negative_math_declaration_errors$
math-unused-judged	compiler/driver/src/math_elaboration.cpp	if (laws_reach->contains(projection->size() - 1))	if (!laws_reach->empty() || projection->empty())	^negative_math_schemas$
math-unused-place	compiler/driver/src/math_elaboration.cpp	projection->resize(place + 1);	(void)place;	^negative_math_schemas$
math-unused-beside-concrete	compiler/driver/src/math_mode.cpp	indices, !checked.untyped.empty());	indices, false);	^negative_math_schemas$
math-unused-quotient	compiler/driver/src/math_elaboration.cpp	(instantiated && used_.contains(node.text)))	used_.contains(node.text))	^negative_math_schemas$
math-carriers-of-a-goal	compiler/driver/src/math_carriers.cpp	observed |= observes_quotient(goal, context);	static_cast<void>(observes_quotient(goal, context));	^e2e_typed_quotients$
math-carriers-of-a-premise	compiler/driver/src/math_carriers.cpp	observed |= observes_quotient(given.parts[i], context);	static_cast<void>(observes_quotient(given.parts[i], context));	^e2e_typed_quotients$
math-carriers-of-a-call	compiler/driver/src/math_carriers.cpp	return ((n.tag == "ref" || n.tag == "call") && n.slot < context.parts.size() &&	return (n.tag == "ref" && n.slot < context.parts.size() &&	^e2e_typed_quotients$
math-carriers-goal-place	compiler/driver/src/math_carriers.cpp	computed.insert(premises.size());	computed.insert(premises.size() + 1);	^e2e_typed_quotients$
math-carriers-premise-place	compiler/driver/src/math_carriers.cpp	computed.insert(i);	computed.insert(i + 1);	^e2e_typed_quotients$
math-carriers-context	compiler/driver/src/math_carriers.cpp	context = reading->statement.parts[0];	static_cast<void>(reading->statement.parts[0]);	^e2e_typed_quotients$
math-carriers-premise-witness	compiler/driver/src/math_carriers.cpp	given.parts[i] = stated_beside(facts, premises, facts.parts[i]);	given.parts[i] = facts.parts[i];	^e2e_typed_quotients$
math-carriers-goal-witness	compiler/driver/src/math_carriers.cpp	goal = stated_beside(facts, premises, reading->statement.parts[2]);	goal = reading->statement.parts[2];	^e2e_typed_quotients$
math-carriers-named-premise	compiler/driver/src/math_carriers.cpp	if (!premises[i].name.empty())	if (premises[i].name.empty())	^e2e_typed_quotients$
math-carriers-definitions-kept	compiler/driver/src/math_carriers.cpp	if (used[i]) {	if (used[i] || i != 0) {	^e2e_typed_quotients$
math-carriers-definitions-within	compiler/driver/src/math_carriers.cpp	self(self, definitions[n.slot]);	static_cast<void>(definitions[n.slot]);	^e2e_typed_quotients$
math-carriers-definitions-of-terms	compiler/driver/src/math_carriers.cpp	visit(visit, term);	static_cast<void>(term);	^e2e_typed_quotients$
math-carriers-definitions-numbered	compiler/driver/src/math_carriers.cpp	each(renumber);	static_cast<void>(renumber);	^e2e_typed_quotients$
math-carriers-definitions-numbered-within	compiler/driver/src/math_carriers.cpp	renumber(renumber, definition);	static_cast<void>(definition);	^e2e_typed_quotients$
math-carriers-law-as-written	compiler/driver/src/math_proofs.cpp	return frame.goal && over_quotient ? laws.conclude	return false && frame.goal && over_quotient ? laws.conclude	^e2e_typed_quotients$
math-carriers-law-once	compiler/driver/src/math_proofs.cpp	return frame.goal && over_quotient ? laws.conclude	return over_quotient ? laws.conclude	^e2e_typed_quotients$
math-recovery-each	compiler/driver/src/math_mode.cpp	++refused;	throw error;	^negative_math_declaration_errors$
math-recovery-stop	compiler/driver/src/math_mode.cpp	if (refused != 0)	if (false)	^negative_math_declaration_errors$
math-recovery-auxiliary	compiler/driver/src/math_mode.cpp	        i = end;	        throw Error(1, "stop");	^negative_math_declaration_errors$
math-cases-bool	compiler/driver/src/math_proof_statements.cpp	read(frame, {subject}).types.at(0).tag == "boolean")	read(frame, {subject}).types.at(0).tag == "bool")	^e2e_math_proof_bool_cases$
math-open-goal-location	compiler/driver/src/math_proofs.cpp	location = range.begin;	(void)range.begin;	^e2e_math_proof_grammar$
math-case-expansion-unresolved	compiler/driver/src/math_typed.cpp	reason == "constructor case expansion limit";	reason == "";	^e2e_math_proof_induction$
math-qualified-evidence	compiler/driver/src/math_proofs.cpp	check(scope.empty(), law, "a qualified name is not evidence in the proof of a mathematical Law");	(void)scope;	^e2e_math_proof_grammar$
math-let-evidence	compiler/driver/src/math_proofs.cpp	check(proved || !statement.evidence.empty(), law,	check(true, law,	^e2e_math_proof_grammar$
math-refl-sides	compiler/driver/src/math_proofs.cpp	check((goal.tag == "eq" || goal.tag == "heq") && goal.parts.at(0) == goal.parts.at(1), law,	check(!goal.tag.empty(), law,	^e2e_math_proof_grammar$
math-definition-arity	compiler/driver/src/math_proofs.cpp	value[0].parts.size() == out[0].parts.size(),	true,	^e2e_math_proof_grammar$
math-name-fresh	compiler/driver/src/math_proofs.cpp	check(!name.empty() && !bound, law, "the name '" + name + "' is already bound in this proof");	check(!name.empty() || bound, law, "the name '" + name + "' is already bound in this proof");	^(e2e_math_proof_induction|negative_math_declaration_errors)$
math-decompose-arm	compiler/driver/src/math_proof_statements.cpp	check(statement.arms.size() == 1 && statement.arms[0].spelling == "components", law,	check(statement.arms.size() == 1, law,	^e2e_math_proof_grammar$
math-induction-generalises-binder	compiler/driver/src/math_proof_induction.cpp	check(!uses((**later)[0], name), law,	check(true, law,	^e2e_math_proof_induction$
math-selection-stated	compiler/driver/src/math_proof_selection.cpp	if (stated(chosen)) {	if (true) {	^e2e_math_selected_facts$
math-selection-settled	compiler/driver/src/math_proof_selection.cpp	body.settle(owed);	(void)owed;	^e2e_math_selected_facts$
math-selection-facts-first	compiler/driver/src/math_proof_selection.cpp	chosen.goal = nullptr;	(void)chosen;	^e2e_math_selected_facts$
math-selection-whole-fact	compiler/driver/src/math_proof_selection.cpp	if (facts.parts[i].tag != "all" || offer(frame.premises[i], facts.parts[i]))	if (facts.parts[i].tag != "all")	^e2e_math_selected_facts$
math-selection-natural-zero	compiler/driver/src/math_proof_selection.cpp	if (domain.tag == "natural")	if (false)	^e2e_math_selected_facts$
math-selection-integer-zero	compiler/driver/src/math_proof_selection.cpp	else if (domain.tag == "integer")	else if (false)	^e2e_math_selected_facts$
math-selection-instance-fact	compiler/driver/src/math_proof_selection.cpp	const TypedLaws::Terminal edge{"instance", index, {}, std::move(instance.terms)};	const TypedLaws::Terminal edge{"instance", 0, {}, std::move(instance.terms)};	^e2e_math_selected_facts$
math-selection-binders	compiler/driver/src/math_typed.cpp	edge.parts.push_back({"ref", binder});	edge.parts.push_back({"ref", 0});	^e2e_math_selected_facts$
math-selection-instance-terms	compiler/driver/src/math_typed.cpp	closing.parts.push_back(term);	(void)term;	^e2e_math_selected_facts$
math-selection-body-claim	compiler/driver/src/math_proofs.cpp	if (const auto position = selected(claim, part))	if (const auto position = std::optional<std::size_t>{})	^e2e_math_selected_facts$
math-selection-statement	compiler/driver/src/math_proofs.cpp	const auto position = proof::Body{*this, stream, law, location, obligations}.selected(sequent, range);	const std::optional<std::size_t> position{};	^e2e_math_selected_facts$
math-cited-fact-closes	compiler/driver/src/math_proofs.cpp	if (arguments.empty()) {	if (arguments.empty() && frame.binders.empty()) {	^e2e_math_stated_equations$
math-selection-scope	compiler/driver/src/math_proof_selection.cpp	if (context[i] == domain)	if (true)	^e2e_math_selected_facts$
math-selection-antecedent-named	compiler/driver/src/math_proof_selection.cpp	frame.premises.push_back({"antecedent " + std::to_string(frame.premises.size()), split->first});	frame.premises.push_back({{}, split->first});	^e2e_math_selected_facts$
math-citation-earlier	compiler/driver/src/math_citation.cpp	if (entry->second.span.offset < horizon) {	if (true) {	^e2e_math_cited_laws$
math-citation-one-name	compiler/driver/src/math_citation.cpp	if (count != 1)	if (count == 0)	^e2e_math_cited_laws$
math-citation-refusal	compiler/driver/src/math_citation.cpp	if (!found->refusal.empty())	if (false)	^e2e_math_cited_laws$
math-citation-directive	compiler/driver/src/math_citation.cpp	if (text.contains('#'))	if (false)	^e2e_math_cited_laws$
math-citation-body	compiler/driver/src/math_citation.cpp	if (body && !found->proof)	if (body)	^e2e_math_cited_laws$
math-citation-named-clause	compiler/driver/src/math_citation.cpp	found->proof != nullptr	false	^e2e_math_cited_laws$
math-citation-settled	compiler/driver/src/math_citation.cpp	proof::Body{*this, stream, *law, location, obligations}.settle(attempt.owed);	(void)attempt;	^e2e_math_cited_laws$
math-citation-undone	compiler/driver/src/math_citation.cpp	attempt.undo();	(void)attempt;	^e2e_math_cited_laws$
math-citation-trusted	compiler/driver/src/math_mode.cpp	if (decl.trusted)	if (false)	^e2e_math_cited_laws$
math-citation-member	compiler/driver/src/math_mode.cpp	if (decl.owner)	if (false)	^e2e_math_cited_laws$
math-citation-parameter	compiler/driver/src/math_mode.cpp	if (type && !it->is_punctuator("@") && !it->is_identifier("bool"))	if (type && !it->is_punctuator("@") && it->is_identifier("bool"))	^e2e_math_cited_laws$
math-citation-scalar-binders	compiler/driver/src/math_scalar.cpp	std::ranges::all_of(n[0].parts, bound)	(std::ranges::all_of(n[0].parts, bound) || true)	^e2e_math_cited_laws$
math-citation-scalar-facts	compiler/driver/src/math_scalar.cpp	!beyond(beyond, n[1])	true	^e2e_math_cited_laws$
math-concrete-quotient	compiler/driver/src/math_concrete.cpp	(natural ? "natDiv" : "truncDiv")	(natural ? "natDiv" : "euclidDiv")	^e2e_math_cited_laws$
math-concrete-remainder	compiler/driver/src/math_concrete.cpp	(natural ? "natMod" : "truncMod")	(natural ? "natMod" : "euclidMod")	^e2e_math_cited_laws$
math-concrete-difference	compiler/driver/src/math_concrete.cpp	(n.text == "-" && !natural)	(n.text == "-")	^e2e_math_cited_laws$
math-concrete-bound	compiler/driver/src/math_concrete.cpp	owed.push_back(std::move(bound));	(void)bound;	^e2e_math_cited_laws$
math-concrete-divided	compiler/driver/src/math_concrete.cpp	divided = choice;	(void)divided;	^e2e_math_cited_laws$
math-concrete-order	compiler/driver/src/math_concrete.cpp	const bool swapped = n.text.starts_with('>');	const bool swapped = true;	^e2e_math_cited_laws$
math-concrete-strict-order	compiler/driver/src/math_concrete.cpp	return proposition(n.text.ends_with('=') ?	return proposition(true ?	^e2e_math_cited_laws$
math-concrete-literal	compiler/driver/src/math_concrete.cpp	if ((literal.text == "true") == (n.text == "=="))	if ((literal.text == "true") != (n.text == "=="))	^e2e_math_cited_laws$
math-concrete-hidden	compiler/driver/src/math_concrete.cpp	if (scope.contains(binder.text))	if (false)	^e2e_math_cited_laws$
math-concrete-integers	compiler/driver/src/math_concrete.cpp	const auto domain = type ? type : std::optional{scalar("@Z", n)};	const auto domain = type;	^e2e_math_cited_laws$
math-reading-claim	compiler/driver/src/math_mode.cpp	if (named.empty()) {	if (named.empty() || true) {	^e2e_math_law_reading$
math-reading-claimed	compiler/driver/src/math_mode.cpp	return place != places.end() && indices.contains(place->second);	return place != places.end();	^e2e_math_law_reading$
math-reading-evidence	compiler/driver/src/math_mode.cpp	use.reference = step.kind == Kind::Let ? step.evidence : step.reference;	use.reference = step.reference;	^e2e_math_law_reading$
math-reading-bound	compiler/driver/src/math_mode.cpp	|| bound.contains(use.reference))	)	^e2e_math_law_reading$
math-reading-binding	compiler/driver/src/math_mode.cpp	self(self, step.body);	(void)step;	^e2e_math_law_reading$
math-reading-arm	compiler/driver/src/math_mode.cpp	self(self, arm.statements);	(void)arm;	^e2e_math_law_reading$
math-reading-proof	compiler/driver/src/math_mode.cpp	std::ranges::all_of(visible.proofs, body))	(std::ranges::all_of(visible.proofs, body) || true))	^e2e_math_law_reading$
math-reading-refusal	compiler/driver/src/math_mode.cpp	if (const auto reason = uncited(stream, *current.law); !reason.empty())	if (const auto reason = uncited(stream, *current.law); false && !reason.empty())	^e2e_math_law_reading$
math-reading-native	compiler/driver/src/math_mode.cpp	mathematical(stream, syntax, *current.law, seen.names, seen.types, prefix, current.proof);	(void)prefix;	^e2e_math_law_reading$
math-reading-inner-type	compiler/driver/src/math_mode.cpp	if (types.contains(it->text) &&	if (false && types.contains(it->text) &&	^e2e_math_law_reading$
math-reading-kept	compiler/driver/src/math_elaboration.cpp	if (node.form == Form::List)	if (false)	^e2e_math_law_reading$
math-reading-quotient	compiler/driver/src/math_elaboration.cpp	check(d == declarations_.end() || d->second->form != Form::Quotient, node,	check(true, node,	^e2e_math_law_reading$
math-reading-numeral	compiler/driver/src/math_encode.cpp	check(n.form != Form::Number, n,	check(true, n,	^e2e_math_law_reading$
math-reading-scalar-numeral	compiler/driver/src/math_scalar.cpp	check(n.form != Form::Number, n,	check(true, n,	^e2e_math_law_reading$
math-reading-division	compiler/driver/src/math_parser.cpp	if (!concrete && division(input))	if (false && !concrete && division(input))	^e2e_math_law_reading$
math-scope-in-a-namespace	compiler/driver/src/math_mode.cpp	(token.is_punctuator("{") && (depth || !frontend::keeps_namespace_scope(tokens, i))))	token.is_punctuator("{"))	^e2e_math_scopes$
math-scope-first-in-a-namespace	compiler/driver/src/math_mode.cpp	tokens[i - 1].is_punctuator("{");	tokens[i - 1].is_punctuator("}");	^e2e_math_scopes$
math-scope-of-a-class	compiler/frontend/src/namespaces.cpp	scope_kind_before(tokens, brace) == detail::recognizer::ScopeKind::Namespace;	scope_kind_before(tokens, brace) != detail::recognizer::ScopeKind::Block;	^e2e_math_scopes$
math-scope-unnamed-and-inline	compiler/frontend/src/namespaces.cpp	return std::all_of(parted.in2, other.end(), [](const NamespaceStep& step) { return step.transparent; });	return parted.in2 == other.end();	^e2e_math_scopes$
math-scope-of-a-statement	compiler/driver/src/math_mode.cpp	detail::check_scope(part, seen.hidden);	(void)part;	^e2e_math_scopes$
math-scope-of-a-proof	compiler/driver/src/math_proofs.cpp	detail::check_scope(node, laws.hidden);	(void)node;	^e2e_math_scopes$
math-scope-of-a-scalar-proof	compiler/driver/src/math_scalar.cpp	detail::check_scope(actual, hidden);	(void)actual;	^e2e_math_scopes$
math-scope-refused	compiler/driver/src/math_elaboration.cpp	if (hidden.contains(node.text)) {	if (false && hidden.contains(node.text)) {	^e2e_math_scopes$
math-scope-binder	compiler/driver/src/math_elaboration.cpp	reject(node, "ambiguous binder");	(void)node;	^e2e_math_scopes$
math-scope-own-term	compiler/driver/src/math_mode.cpp	names.erase(statement.reference);	(void)statement;	^e2e_math_scopes$
math-scope-own-term-inside	compiler/driver/src/math_mode.cpp	drop_own(statement.body, names);	(void)statement;	^e2e_math_scopes$
math-scope-own-binder	compiler/driver/src/math_mode.cpp	names.erase(binder);	(void)binder;	^e2e_math_scopes$
math-scope-own-term-in-an-arm	compiler/driver/src/math_mode.cpp	drop_own(arm.statements, names);	(void)arm;	^e2e_math_scopes$
math-exchange-parameters	compiler/driver/src/math_exchange.cpp	std::equal(reading.begin(), reading.begin() + 3, claims.at(*position).statement.parts.begin())	std::equal(reading.begin() + 1, reading.begin() + 3, claims.at(*position).statement.parts.begin() + 1)	^e2e_typed_law_exchange$
math-exchange-premises	compiler/driver/src/math_exchange.cpp	std::equal(reading.begin(), reading.begin() + 3, claims.at(*position).statement.parts.begin())	reading[0] == claims.at(*position).statement.parts[0] && reading[2] == claims.at(*position).statement.parts[2]	^e2e_typed_law_exchange$
math-exchange-conclusion	compiler/driver/src/math_exchange.cpp	reading.begin() + 3, claims.at(*position)	reading.begin() + 2, claims.at(*position)	^e2e_typed_law_exchange$
math-exchange-identity	compiler/driver/src/math_exchange.cpp	certificate_identity(entry.schema) != record.record.statement ||	false ||	^e2e_typed_law_exchange$
math-exchange-goal	compiler/driver/src/math_exchange.cpp	if (reduced->goal != claim.goal ||	if (false ||	^e2e_typed_law_exchange$
math-exchange-unnamed	compiler/driver/src/math_exchange.cpp	if ((first != last || !left_out.empty()) && unnamed(source_syntax, range.span.offset)) {	if ((first != last || !left_out.empty()) && unnamed(source_syntax, 0)) {	^e2e_typed_law_exchange$
math-exchange-renumbered	compiler/driver/src/math_exchange.cpp	names.emplace(place, artifact::NamedClaim{*here,	names.emplace(place, artifact::NamedClaim{place,	^e2e_typed_law_exchange$
math-exchange-place	compiler/artifact/src/evidence_claims.cpp	certificate.slot = *first;	(void)first;	^e2e_typed_law_exchange$
math-exchange-shared	compiler/driver/src/math_exchange.cpp	if (!last)	if (last)	^e2e_typed_law_exchange$
math-exchange-undone	compiler/driver/src/math_exchange.cpp	attempt.undo();	(void)attempt;	^e2e_typed_law_exchange$
math-exchange-citation	compiler/driver/src/math_exchange.cpp	typed.try_emplace(entry->second->origin, true).first->second &= claim;	typed.try_emplace(entry->second->origin, true).first->second |= claim;	^e2e_typed_law_exchange$
math-exchange-published	compiler/driver/src/math_exchange.cpp	publish(law, *position);	(void)position;	^e2e_typed_law_exchange$
math-exchange-scalar	compiler/driver/src/math_mode.cpp	if (taken())	if (false && taken())	^e2e_typed_law_exchange$
math-exchange-concrete	compiler/driver/src/math_mode.cpp	} else if (!taken())	} else if (!current.proof || !taken())	^e2e_typed_law_exchange$
math-exchange-note	compiler/driver/src/math_exchange.cpp	!unused.empty() && unproven(claim))	false && unproven(claim))	^e2e_typed_law_exchange$
math-exchange-scalar-note	compiler/driver/src/math_scalar.cpp	!claim.empty() && unproven(law))	claim.empty() && unproven(law))	^e2e_typed_law_exchange$
math-exchange-concrete-note	compiler/obligations/src/law_evidence.cpp	unstated.push_back(untaken_claim(imports, law.subject));	unstated.emplace_back();	^e2e_typed_law_exchange$
math-exchange-note-unproven	compiler/obligations/src/law_evidence.cpp	if (scoped_evidence(program.context, law.goal, {}, {}, &automation).has_value()) {	if (!candidates.empty() && scoped_evidence(program.context, law.goal, {}, {}, &automation).has_value()) {	^e2e_typed_law_exchange$
math-exchange-own-first	compiler/obligations/src/law_exchange.cpp	for (const bool own : {true, false}) {	for (const bool own : {false, true}) {	^e2e_typed_law_exchange$
math-exchange-together	compiler/obligations/src/law_exchange.cpp	law.needs.push_back(needed);	(void)needed;	^e2e_typed_law_exchange$
math-exchange-step-alone	compiler/obligations/src/law_exchange.cpp	if (laws[law].own == own && !laws[law].step && !taken[law]) {	if (laws[law].own == own && !taken[law]) {	^unit_law_exchange_test$
math-exchange-room	compiler/artifact/include/cppl/artifact/interface.hpp	kMaxLawEvidenceBytes = std::size_t{16} << 20U;	kMaxLawEvidenceBytes = std::size_t{2} << 20U;	^unit_law_exchange_test$
math-exchange-room-last-byte	compiler/artifact/src/interface_laws.cpp	|| names > kMaxLaws || held > kMaxLawEvidenceBytes) {	|| names > kMaxLaws || held >= kMaxLawEvidenceBytes) {	^unit_law_exchange_test$
math-exchange-room-bytes	compiler/artifact/src/interface_laws.cpp	|| names > kMaxLaws || held > kMaxLawEvidenceBytes) {	|| names > kMaxLaws || held > kMaxBytes) {	^unit_law_exchange_test$
math-exchange-room-claims	compiler/artifact/src/interface_laws.cpp	|| names > kMaxLaws || held > kMaxLawEvidenceBytes) {	|| names > kMaxLaws + 1 || held > kMaxLawEvidenceBytes) {	^unit_law_exchange_test$
math-exchange-room-evidence	compiler/artifact/src/interface_laws.cpp	if ((added && law->evidence.empty()) ||	if (false ||	^unit_interface_test$
math-exchange-room-whole	compiler/artifact/src/interface_laws.cpp	laws.resize(before);	(void)before;	^unit_law_exchange_test$
math-exchange-room-bytes-written	compiler/artifact/src/interface_laws.cpp	if (names > kMaxLaws || held > kMaxLawEvidenceBytes) {	if (names > kMaxLaws || held > kMaxBytes) {	^unit_interface_test$
math-exchange-room-claims-written	compiler/artifact/src/interface_laws.cpp	if (names > kMaxLaws || held > kMaxLawEvidenceBytes) {	if (names > kMaxLaws + 1 || held > kMaxLawEvidenceBytes) {	^unit_interface_test$
math-exchange-room-bytes-read	compiler/artifact/src/interface_laws.cpp	if (held > kMaxLawEvidenceBytes) {	if (held > kMaxBytes) {	^unit_interface_test$
math-exchange-room-claims-read	compiler/artifact/src/interface_laws.cpp	if (names == kMaxLaws) {	if (false) {	^unit_interface_test$
math-exchange-names-recorded	compiler/artifact/src/interface_laws.cpp	: !claim_of(*known, name);	: false;	^unit_interface_test$
math-exchange-names-added	compiler/artifact/src/interface_laws.cpp	added ? law->name != name : 	added ? false : 	^unit_interface_test$
math-exchange-names-once	compiler/artifact/src/interface_laws.cpp	|| std::ranges::contains(record.aliases, name);	;	^unit_interface_test$
math-exchange-names-undone	compiler/artifact/src/interface_laws.cpp	laws[record].aliases.pop_back();	(void)record;	^unit_interface_test$
math-exchange-names-counted	compiler/artifact/src/interface_laws.cpp	(added ? 1U : 0U) + (another ? 1U : 0U);	(added ? 1U : 0U);	^unit_interface_test$
math-exchange-names-held	compiler/artifact/src/interface_laws.cpp	names += 1 + known.aliases.size();	++names;	^unit_interface_test$
math-exchange-names-written	compiler/artifact/src/interface_laws.cpp	names += 1 + law.aliases.size();	++names;	^unit_interface_test$
math-exchange-names-empty	compiler/artifact/src/interface_laws.cpp	if (name.empty()) {	if (false) {	^unit_interface_test$
math-exchange-names-own	compiler/artifact/src/interface_laws.cpp	if (!aliases || std::ranges::contains(law->aliases, law->name)) {	if (!aliases) {	^unit_interface_test$
math-exchange-names-own-read	compiler/artifact/src/interface_laws.cpp	if (std::ranges::contains(*aliases, law.name)) {	if (false) {	^unit_interface_test$
math-exchange-names-bound-read	compiler/artifact/src/interface_laws.cpp	take_names(parser, "also", kMaxLaws - names,	take_names(parser, "also", kMaxLaws,	^unit_interface_test$
math-exchange-names-counted-read	compiler/artifact/src/interface_laws.cpp	names += aliases->size();	(void)names;	^unit_interface_test$
math-exchange-names-read	compiler/artifact/src/interface_laws.cpp	law.aliases = std::move(*aliases);	(void)aliases;	^unit_interface_test$
math-exchange-names-asked	compiler/driver/src/math_typed.cpp	recorded.emplace(name, &candidate);	(void)name;	^e2e_typed_law_exchange$
math-exchange-names-reported	compiler/driver/src/math_exchange.cpp	artifact::claim_of(claim.record->record, law) ? law : claim.record->record.name;	claim.record->record.name;	^e2e_typed_law_exchange$
math-exchange-names-told	compiler/driver/src/math_exchange.cpp	about(law.text, *claim.record,	about(claim.record->record.name, *claim.record,	^e2e_typed_law_exchange$
math-exchange-names-noted	compiler/obligations/src/law_exchange.cpp	if (!artifact::claim_of(law.record, name)) {	if (law.record.name != name) {	^unit_law_exchange_test$
math-exchange-names-step	compiler/obligations/src/law_exchange.cpp	if (laws[known->second].claim.name == law.claim.name) {	if (true) {	^unit_law_exchange_test$
math-exchange-names-needed	compiler/obligations/src/law_exchange.cpp	needed = known->second;	(void)needed;	^unit_law_exchange_test$
math-exchange-names-joined	compiler/obligations/src/law_exchange.cpp	std::ranges::for_each(record.aliases, add);	(void)add;	^unit_law_exchange_test$
math-exchange-names-part	compiler/obligations/src/law_exchange.cpp	if (!omitted.contains(name)) {	if (true) {	^unit_law_exchange_test$
math-exchange-omitted	compiler/obligations/src/law_exchange.cpp	exported.omitted.push_back({std::string(laws[law].claim.name), laws[law].location, laws[law].own});	(void)law;	^unit_law_exchange_test$
math-exchange-omitted-recorded	compiler/obligations/src/law_exchange.cpp	recorded.omitted.push_back(std::move(law.name));	(void)law;	^unit_law_exchange_test$
math-exchange-omitted-encoded	compiler/artifact/src/interface_laws.cpp	+ detail::encode(name) + "\n");	+ name + "\n");	^unit_interface_test$
math-exchange-omitted-sorted	compiler/artifact/src/interface_laws.cpp	std::ranges::sort(lines);	(void)names;	^unit_interface_test$
math-exchange-omitted-once	compiler/artifact/src/interface_laws.cpp	lines.erase(repeated.begin(), repeated.end());	(void)repeated;	^unit_interface_test$
math-exchange-omitted-bound	compiler/artifact/src/interface_laws.cpp	if (lines->size() > list.most) {	if (lines->size() > list.most + 1) {	^unit_interface_test$
math-exchange-omitted-bound-read	compiler/artifact/src/interface_laws.cpp	if (names.size() == room) {	if (names.size() > room) {	^unit_interface_test$
math-exchange-omitted-order-read	compiler/artifact/src/interface_laws.cpp	if (auto ordered = detail::in_order(previous, named, what); !ordered) {	if (auto ordered = detail::in_order(previous, named, what); false && !ordered) {	^unit_interface_test$
math-exchange-omitted-read	compiler/artifact/src/interface_laws.cpp	recorded.*list.names = std::move(*listed);	(void)listed;	^unit_interface_test$
math-exchange-omitted-imported	compiler/driver/src/interface_io.cpp	imports.omitted.push_back(obligations::OmittedLaw{path, name});	(void)name;	^e2e_typed_law_exchange$
math-exchange-omitted-alone	compiler/driver/src/math_exchange.cpp	if (recorded.empty() && left_out.empty())	if (recorded.empty())	^e2e_typed_law_exchange$
math-exchange-omitted-unnamed	compiler/driver/src/math_exchange.cpp	if ((first != last || !left_out.empty()) && unnamed(source_syntax, range.span.offset)) {	if (first != last && unnamed(source_syntax, range.span.offset)) {	^e2e_typed_law_exchange$
math-exchange-omitted-reason	compiler/driver/src/math_exchange.cpp	unused = left_out;	(void)left_out;	^e2e_typed_law_exchange$
math-exchange-omitted-concrete	compiler/obligations/src/law_evidence.cpp	if (imports.laws.empty() && imports.omitted.empty()) {	if (imports.laws.empty()) {	^e2e_typed_law_exchange$
math-exchange-omitted-told	compiler/obligations/src/law_exchange.cpp	return omitted_law(imports, name);	return {};	^unit_law_exchange_test$
math-exchange-omitted-shown	compiler/obligations/src/law_exchange.cpp	artifact::displayed(omitted->origin)	omitted->origin	^unit_law_exchange_test$
math-exchange-omitted-unit	compiler/driver/src/driver.cpp	obligations::record_exported(recorded, std::move(laws));	recorded.laws = std::move(laws.recorded);	^e2e_typed_law_exchange$
math-exchange-omitted-library	compiler/driver/src/library_binding.cpp	obligations::record_exported(recorded, std::move(laws));	recorded.laws = std::move(laws.recorded);	^e2e_typed_law_exchange$
math-exchange-omitted-held	compiler/obligations/src/law_exchange.cpp	if (!held.contains(name)) {	if (!held.empty()) {	^unit_law_exchange_test$
math-exchange-library-claims	compiler/obligations/src/law_exchange.cpp	name_claims(laws, law->second, needed, claims);	(void)needed;	^unit_law_exchange_test$
math-exchange-library-own	compiler/obligations/src/law_exchange.cpp	laws.push_back({{records.at(identity), name}, {}, own.contains(name)});	laws.push_back({{records.at(identity), name}, {}, false});	^unit_law_exchange_test$
math-exchange-library-own-omitted	compiler/obligations/src/law_exchange.cpp	joined.omitted.push_back({name, {}, own.contains(name)});	joined.omitted.push_back({name, {}, false});	^unit_law_exchange_test$
math-exchange-library-own-named	compiler/obligations/src/law_exchange.cpp	joined.own.assign(own.begin(), own.end());	(void)own;	^unit_law_exchange_test$
math-exchange-library-kept	compiler/obligations/src/law_exchange.cpp	if (!first && preferred(record, *kept->second)) {	if (!first && !preferred(record, *kept->second)) {	^unit_law_exchange_test$
math-exchange-library-kept-premises	compiler/obligations/src/law_exchange.cpp	return std::tuple(supposed_by(law), law.evidence.size(),	return std::tuple(supposed_by(law) * 0, law.evidence.size(),	^unit_law_exchange_test$
math-exchange-library-kept-unread	compiler/obligations/src/law_exchange.cpp	: std::numeric_limits<std::size_t>::max();	: std::numeric_limits<std::size_t>::min();	^unit_law_exchange_test$
math-exchange-library-kept-size	compiler/obligations/src/law_exchange.cpp	law.evidence.size(), std::string_view(law.evidence));	std::string_view(law.evidence));	^unit_law_exchange_test$
math-exchange-library-kept-text	compiler/obligations/src/law_exchange.cpp	law.evidence.size(), std::string_view(law.evidence));	law.evidence.size());	^unit_law_exchange_test$
math-exchange-library-kept-name	compiler/obligations/src/law_exchange.cpp	return record.name < other.name;	return false;	^unit_law_exchange_test$
math-exchange-library-omitted-order	compiler/obligations/src/law_exchange.cpp	std::ranges::sort(joined.omitted, {}, &LeftOutLaw::name);	(void)joined;	^unit_law_exchange_test$
math-exchange-library-omitted-once	compiler/obligations/src/law_exchange.cpp	joined.omitted.erase(repeated.begin(), repeated.end());	(void)repeated;	^unit_law_exchange_test$
math-exchange-library-warned	compiler/driver/src/library_binding.cpp	bound.omitted = laws.omitted;	(void)laws;	^e2e_typed_law_exchange$
math-exchange-library-warned-own	compiler/driver/src/library_binding.cpp	if (!omitted.empty() && !silences_warnings(options.arguments)) {	if (!silences_warnings(options.arguments)) {	^e2e_typed_law_exchange$
math-exchange-library-warned-silenced	compiler/driver/src/library_binding.cpp	if (!omitted.empty() && !silences_warnings(options.arguments)) {	if (!omitted.empty()) {	^e2e_typed_law_exchange$
math-exchange-own-unit	compiler/obligations/src/law_exchange.cpp	if (law.own) {	if (!law.own) {	^e2e_typed_law_exchange$
math-exchange-own-recorded	compiler/obligations/src/law_exchange.cpp	recorded.own = std::move(laws.own);	(void)laws;	^unit_law_exchange_test$
math-exchange-own-bound	compiler/artifact/include/cppl/artifact/interface.hpp	kMaxOwnLaws = kMaxLaws + kMaxOmittedLaws;	kMaxOwnLaws = kMaxOmittedLaws;	^unit_interface_test$
math-exchange-warned	compiler/driver/src/driver.cpp	detail::warn_omitted_laws(outcome.laws.omitted, engine);	(void)engine;	^e2e_typed_law_exchange$
math-exchange-warned-own	compiler/driver/src/pipeline_diagnostics.cpp	std::ranges::find_if(omitted, &obligations::LeftOutLaw::own);	omitted.begin();	^unit_law_exchange_test$
math-exchange-warned-others	compiler/driver/src/pipeline_diagnostics.cpp	[](const auto& law) { return law.own; });	[](const auto&) { return true; });	^unit_law_exchange_test$
collection-guard-exact	compiler/driver/src/math_encode.cpp	if (guards[i] == bound || guards[i] == member)	if (true)	^e2e_collection_notation$
typed-conversion-natural-only	compiler/driver/src/math_encode.cpp	check(domain == "natural", n,	check(true || domain == "natural", n,	^e2e_typed_conversions$
typed-conversion-widens	compiler/driver/src/math_encode.cpp	return domain == "natural" ? N{"toInt", 0, {std::move(value)}} : value;	return value;	^e2e_typed_conversions$
construction-witness-encloses	compiler/driver/src/math_constructions.cpp	const bool inner_guard = witness.tag == "guard_witness" && witness.slot >= base;	const bool inner_guard = false && witness.slot >= base;	^e2e_collection_constructions$
construction-concat-second-guard	compiler/driver/src/math_constructions.cpp	index(d), length(d)), guard_witness(base + 2));	index(d), length(d)), guard_witness(base + 1));	^e2e_collection_constructions$
construction-segment-reverse	compiler/driver/src/math_constructions.cpp	source->tag == "reverse" || source->tag == "update"	source->tag == "update"	^e2e_math_sequence_algebra$
construction-segment-update	compiler/driver/src/math_constructions.cpp	source->tag == "update" || source->tag == "transform"	source->tag == "transform"	^e2e_math_sequence_algebra$
construction-segment-guard	compiler/driver/src/math_constructions.cpp	return segment_read(operand, at, within.slot, n);	return segment_read(operand, at, base, n);	^e2e_math_sequence_algebra$
construction-segment-size	compiler/artifact/src/evidence_schema.cpp	substitution.lengths.emplace(index, detail::sequence_total(value));	substitution.lengths.emplace(index, N{"nat_lit"});	^e2e_math_sequence_algebra$
construction-extensional-sizes	compiler/driver/src/math_constructions.cpp	auto lengths = lift(binary("eq", size_of(written_a, n), size_of(written_b, n)), from, n);	auto lengths = lift(binary("eq", size_of(written_a, n), size_of(written_a, n)), from, n);	^e2e_collection_constructions$
construction-difference-negates	compiler/driver/src/math_constructions.cpp	second = negated(second);	(void)0;	^e2e_collection_constructions$
construction-put-member	compiler/driver/src/math_constructions.cpp	if (tag == "insert" || tag == "put") {	if (tag == "insert") {	^e2e_collection_constructions$
boolean-literal-decided	compiler/driver/src/math_encode.cpp	if (value == N{"top"} || value == N{"bottom"})	if (false)	^e2e_typed_conversions$
construction-read-nested	compiler/driver/src/math_constructions.cpp	check(fact.has_value(), n,	check(true, n,	^e2e_collection_constructions$
construction-classifies-typed	compiler/driver/src/math_mode.cpp	if (next.is_punctuator("(") && construction_name(it->text) && !names.contains(it->text) &&	if (next.is_punctuator("{") && construction_name(it->text) && !names.contains(it->text) &&	^e2e_collection_constructions$
construction-term-position	compiler/driver/src/math_collection_values.cpp	check(!reads_construction(value), n,	check(true, n,	^e2e_collection_constructions$
construction-slice-defined	compiler/driver/src/math_constructions.cpp	(defined(args[2], size_of(args[0], n)) || defined(args[2], size_of(args[0], n, true)))	true	^e2e_collection_constructions$
construction-conjoined-bound	compiler/driver/src/math_encode.cpp	bound.tag == "and" && !guards.empty()	bound.tag == "and" && guards.empty()	^e2e_collection_constructions$
construction-slice-offset	compiler/driver/src/math_constructions.cpp	return args[1] == N{"nat_lit"} ? index(by) : binary("add", move(args[1], by), index(by));	return index(by);	^e2e_collection_constructions$
sequence-membership-bound	compiler/driver/src/math_constructions.cpp	auto bound = binary("lt", j, size_of(shifted(sequence_under, from, depth, n), n));	auto bound = binary("le", j, size_of(shifted(sequence_under, from, depth, n), n));	^e2e_collection_constructions$
construction-nested-inside	compiler/driver/src/math_constructions.cpp	check(!inner && guarded_below(bound) <= limit, n,	check(!inner || guarded_below(bound) <= limit, n,	^e2e_collection_constructions$
construction-term-budget	compiler/driver/src/math_collection_values.cpp	check(fits(term, budget), n,	check(fits(term, budget) || budget == 0, n,	^e2e_collection_constructions$
collection-literal-size	compiler/driver/src/math_constructions.cpp	return {"nat_lit", collection.parts.size() - 1};	return {"nat_lit", collection.parts.size()};	^e2e_collection_literals$
collection-literal-position	compiler/driver/src/math_constructions.cpp	arm(binary("eq", index(k - 1), N{"nat_lit", k - 1}),	arm(binary("eq", index(k - 1), N{"nat_lit", k}),	^e2e_collection_literals$
collection-literal-element-type	compiler/driver/src/math_constructions.cpp	check(type_of(value) == element, written_element,	check(true, written_element,	^e2e_collection_literals$
collection-literal-empty-membership	compiler/driver/src/math_constructions.cpp	return args.size() < 2 ? N{"bottom"} : element(element, 1, depth);	return args.size() < 2 ? N{"top"} : element(element, 1, depth);	^e2e_collection_literals$
collection-literal-untyped	compiler/driver/src/math_constructions.cpp	check(n.tag != "{}" || n.slot, at,	check(n.tag != "{}" || !n.slot, at,	^e2e_collection_literals$
collection-literal-evident-numeral	compiler/driver/src/math_encode.cpp	if (index.tag == "nat_lit" && index.slot < bound.parts[1].slot)	if (index.tag == "nat_lit" && index.slot <= bound.parts[1].slot)	^e2e_collection_literals$
collection-literal-evident-finite	compiler/driver/src/math_encode.cpp	type_of(index.parts[0]) == N{"fin", 0, {bound.parts[1]}})	type_of(index.parts[0]).tag == "fin")	^e2e_collection_literals$
collection-literal-set-value	compiler/driver/src/math_collection_values.cpp	check(value.parts.size() == 1 || scalar(element), n,	check(true, n,	^e2e_collection_literals$
collection-literal-scalar-path	compiler/driver/src/math_scalar.cpp	a.form != Form::Match && !collection_literal(a) &&	a.form != Form::Match &&	^e2e_collection_literals$
collection-literal-scalar-certificate	compiler/driver/src/math_scalar.cpp	refuse_literals(n);	(void)0;	^e2e_collection_literals$
collterm-parameter-type	compiler/artifact/src/evidence_collection_terms.cpp	function.parts[0].parts[0] != parameter)	(function.parts[0].parts[0] != parameter && parameter.tag.empty()))	^unit_collection_terms_test$
collterm-segment-limit	compiler/artifact/src/evidence_collection_terms.cpp	require(term.parts.size() - 1 <= kMaxCollectionSegments,	require(term.parts.size() - 1 <= kMaxCollectionSegments + 1,	^unit_collection_terms_test$
collterm-segment-length	compiler/artifact/src/evidence_collection_terms.cpp	require(infer_type(*segment.length, context).tag == "natural",	require(!infer_type(*segment.length, context).tag.empty(),	^unit_collection_terms_test$
collterm-segment-bound	compiler/artifact/src/evidence_collection_terms.cpp	require(*segment.guard == N{"lt", 0, {N{"ref", slot}, rebase(*segment.length, slot, slot + 1)}},	require(segment.guard->tag == "lt",	^unit_collection_terms_test$
collterm-segment-element	compiler/artifact/src/evidence_collection_terms.cpp	require(infer_type(*segment.body, inner) == element,	require(!infer_type(*segment.body, inner).tag.empty(),	^unit_collection_terms_test$
collterm-set-decidable	compiler/artifact/src/evidence_collection_terms.cpp	(void)choice_type(N{"choice", 0, {p, N{"nat_lit"}, N{"nat_lit"}}}, context);	(void)infer_type(p, context);	^unit_collection_terms_test$
collterm-set-bounded	compiler/artifact/src/evidence_collection_terms.cpp	require(bounded_predicate(*set.predicate, slot),	require(true || bounded_predicate(*set.predicate, slot),	^unit_collection_terms_test$
collterm-bounded-union	compiler/artifact/src/evidence_collection_terms.cpp	bounded_predicate(p.parts[0], slot) && bounded_predicate(p.parts[1], slot)	bounded_predicate(p.parts[0], slot) || bounded_predicate(p.parts[1], slot)	^unit_collection_terms_test$
collterm-bounded-member	compiler/artifact/src/evidence_collection_terms.cpp	return p.parts[1] == binder && !mentions_slot(p.parts[0], slot);	return p.parts[1] == binder;	^unit_collection_terms_test$
collterm-bounded-equation	compiler/artifact/src/evidence_collection_terms.cpp	return (p.parts[0] == binder && !mentions_slot(p.parts[1], slot)) ||	return p.parts[0] == binder ||	^unit_collection_terms_test$
collterm-map-bounded	compiler/artifact/src/evidence_collection_terms.cpp	require(bounded_predicate(*map.domain, slot),	require(true || bounded_predicate(*map.domain, slot),	^unit_collection_terms_test$
collterm-map-guard	compiler/artifact/src/evidence_collection_terms.cpp	require(*map.guard == *map.domain,	require(!map.guard->tag.empty(),	^unit_collection_terms_test$
collterm-map-value	compiler/artifact/src/evidence_collection_terms.cpp	require(infer_type(*map.body, inner) == *map.value,	require(!infer_type(*map.body, inner).tag.empty(),	^unit_collection_terms_test$
collterm-read-bound	compiler/artifact/src/evidence_collection_terms_rules.cpp	if (n.parts[2] != binary("lt", index, sequence_total(whole)) && !canonical(n))	if (n.parts[2].tag != "lt" && !canonical(n))	^unit_collection_terms_test$
collterm-read-index	compiler/artifact/src/evidence_collection_terms_rules.cpp	require(infer_type(index, context_).tag == "natural",	require(!infer_type(index, context_).tag.empty(),	^unit_collection_terms_test$
collterm-lift-witness	compiler/artifact/src/evidence_collection_terms_rules.cpp	n.parts[0].parts.size() > 2 && canonical(n);	n.parts[0].parts.size() > 2;	^unit_collection_terms_test$
collterm-lift-arm	compiler/artifact/src/evidence_collection_terms_rules.cpp	if (size == 3 && (n.tag == "at" || n.tag == "transport"))	if (size == 3 && (n.tag == "at" || n.tag == "transport" || n.tag == "choice"))	^unit_collection_terms_test$
collterm-lift-value	compiler/artifact/src/evidence_collection_terms_rules.cpp	if (!found || (application(n) && infer_type(n, context_).tag != "prop"))	if (!found)	^unit_collection_terms_test$
collterm-lift-predicate	compiler/artifact/src/evidence_collection_terms_rules.cpp	if (!found || (application(n) && infer_type(n, context_).tag != "prop"))	if (!found || application(n))	^unit_collection_terms_test$
collterm-lift-both	compiler/artifact/src/evidence_collection_terms_rules.cpp	rewrite(n, binary("and", binary("imp", first, replaced(n, read, head)),	rewrite(n, binary("or", binary("imp", first, replaced(n, read, head)),	^unit_collection_terms_test$
collterm-lift-shift	compiler/artifact/src/evidence_collection_terms_rules.cpp	const auto shifted = binary("natSub", index, length);	const auto shifted = binary("natSub", index, N{"nat_lit"});	^unit_collection_terms_test$
collterm-lift-rest	compiler/artifact/src/evidence_collection_terms_rules.cpp	binary("lt", shifted, sequence_total(rest))	binary("lt", shifted, length)	^unit_collection_terms_test$
collterm-normal-length	compiler/artifact/src/evidence_collection_terms_rules.cpp	if (*segments[i].length == N{"nat_lit"}) {	if (segments[i].length->tag == "nat_lit") {	^unit_collection_terms_test$
collterm-normal-index	compiler/artifact/src/evidence_collection_terms_rules.cpp	if (mentions_slot(whole, slot_) || mentions_slot(replaced(*segment.body, *read, N{"top"}), slot_))	if (mentions_slot(whole, slot_))	^unit_collection_terms_test$
collterm-normal-type	compiler/artifact/src/evidence_collection_terms_rules.cpp	if (*segment.length != size_of(whole) || infer_type(whole, context_) != N{"seq", 0, {element}})	if (*segment.length != size_of(whole) || element.tag.empty())	^unit_collection_terms_test$
collterm-lookup-domain	compiler/artifact/src/evidence_collection_terms_rules.cpp	if (n.parts[2] != domain)	if (n.parts[2].tag.empty())	^unit_collection_terms_test$
collterm-lookup-key	compiler/artifact/src/evidence_collection_terms_rules.cpp	require(infer_type(key, context_) == *map.key,	require(!infer_type(key, context_).tag.empty(),	^unit_collection_terms_test$
collterm-member-key	compiler/artifact/src/evidence_collection_terms_rules.cpp	require(infer_type(key, context_) == *type,	require(type && !infer_type(key, context_).tag.empty(),	^unit_collection_terms_test$
collterm-equality-type	compiler/artifact/src/evidence_collection_terms_rules.cpp	require(type == infer_type(n.parts[1], context_),	require(!infer_type(n.parts[1], context_).tag.empty(),	^unit_collection_terms_test$
collterm-equality-size	compiler/artifact/src/evidence_collection_terms_rules.cpp	return rewrite(n, binary("and", binary("eq", size_of(n.parts[0]), size_of(n.parts[1])), reads));	return rewrite(n, reads);	^unit_collection_terms_test$
collterm-equality-domain	compiler/artifact/src/evidence_collection_terms_rules.cpp	body = binary("and", body, binary("imp", binary("and", in_a, in_b), values));	body = binary("imp", binary("and", in_a, in_b), values);	^unit_collection_terms_test$
collterm-work-bound	compiler/artifact/src/evidence_collection_terms_host.cpp	definitions_.charge(node, 0);	(void)node;	^unit_collection_terms_test$
collterm-rigid-decision	compiler/artifact/src/evidence_collection_terms_host.cpp	definitions_.decision(node, scope, true);	definitions_.decision(node, scope, false);	^unit_collection_terms_test$
collterm-guard-scope	compiler/artifact/src/evidence_definitions.cpp	n.tag == "or" || n.tag == "within";	n.tag == "or";	^unit_collection_terms_test$
collterm-wire-width	compiler/artifact/src/evidence_schema_io.cpp	return kSlots + 1;	return kSlots + 2;	^unit_collection_terms_test$
collterm-encoder-position	compiler/artifact/src/evidence_collection_terms_builder.cpp	const auto position = before ? binary("add", inside(*before, 1), parameter()) : parameter();	const auto position = parameter();	^unit_collection_terms_test$
collterm-encoder-guards	compiler/artifact/src/evidence_collection_terms_builder.cpp	require(by < detail::kDepth && n.slot < detail::kDepth - by,	require(by < detail::kDepth,	^unit_collection_terms_test$
collterm-concat-size	compiler/driver/src/math_constructions.cpp	if (!as_written)	if (as_written)	^e2e_collection_terms$
collterm-concat-read	compiler/driver/src/math_constructions.cpp	const auto joined = regroup(original.parts[0]);	const auto joined = std::optional<N>{};	^e2e_collection_terms$
collterm-concat-witness	compiler/driver/src/math_encode.cpp	fact->second == bound_of(node.parts[0], node.parts[1], n, true)	true	^e2e_collection_terms$
typed-law-actual-equality-domain	compiler/artifact/src/evidence_quantifiers.cpp	if (infer_type(actual, context) == domain)	if (true)	^unit_evidence_test$
terminal-edge-dispatch	compiler/artifact/src/evidence_schema.cpp	const bool terminal = detail::terminal_edge(law.parts[3]);	const bool terminal = false;	^unit_evidence_test$
terminal-induction-edge-shape	compiler/artifact/src/evidence_terminal.cpp	require(!edge.slot && edge.parts.empty(), "malformed induction edge");	require(true, "malformed induction edge");	^unit_evidence_test$
terminal-instance-edge-shape	compiler/artifact/src/evidence_terminal.cpp	require(!edge.parts.empty() && edge.parts.size() <= kTerms, "malformed premise instance");	require(edge.parts.size() <= kTerms, "malformed premise instance");	^unit_evidence_test$
terminal-induction-goal	compiler/artifact/src/evidence_terminal.cpp	require(shape(goal, "all", 2), "induction needs a universally quantified goal");	require(goal.parts.size() == 2, "induction needs a universally quantified goal");	^unit_evidence_test$
terminal-induction-natural	compiler/artifact/src/evidence_terminal.cpp	if (shape(type, "natural", 0)) {	if (false) {	^unit_evidence_test$
terminal-induction-chain	compiler/artifact/src/evidence_terminal.cpp	require(chain(type, zero, successor, context), kChain);	require(true || chain(type, zero, successor, context), kChain);	^unit_evidence_test$
terminal-induction-successor-field	compiler/artifact/src/evidence_terminal.cpp	return infer_type(zero, context) == type && infer_type(successor, inner) == type;	return infer_type(zero, context) == type && (true || infer_type(successor, inner) == type);	^unit_evidence_test$
terminal-induction-step-scope	compiler/artifact/src/evidence_terminal.cpp	auto next = rebase(motive, c, c + 1, &successor);	auto next = rebase(motive, c, c, &successor);	^unit_evidence_test$
terminal-induction-expanded	compiler/artifact/src/evidence_terminal.cpp	definitions.expand(claim, context);	(void)definitions;	^unit_evidence_test$
terminal-induction-base	compiler/artifact/src/evidence_terminal.cpp	require(present(std::move(base)), "induction base case is not among the premises");	require(true, "induction base case is not among the premises");	^unit_evidence_test$
terminal-induction-step	compiler/artifact/src/evidence_terminal.cpp	require(present(std::move(step)), "induction step is not among the premises");	require(true, "induction step is not among the premises");	^unit_evidence_test$
terminal-instance-premise	compiler/artifact/src/evidence_terminal.cpp	require(edge.slot < given.size(), "premise instance names no premise in force");	require(edge.slot <= given.size(), "premise instance names no premise in force");	^unit_evidence_test$
terminal-instance-binders	compiler/artifact/src/evidence_terminal.cpp	require(shape(fact, "all", 2), "premise instance has more terms than its premise has binders");	require(fact.parts.size() == 2, "premise instance has more terms than its premise has binders");	^unit_evidence_test$
terminal-instance-type	compiler/artifact/src/evidence_terminal.cpp	require(infer_type(term, context) == fact.parts[0], "premise instance term has another type than its binder");	require(true, "premise instance term has another type than its binder");	^unit_evidence_test$
terminal-instance-expanded	compiler/artifact/src/evidence_terminal.cpp	definitions.expand(fact, context);	(void)definitions;	^(unit_evidence_test|unit_collection_terms_test)$
terminal-instance-goal	compiler/artifact/src/evidence_terminal.cpp	require(fact == goal, "premise instance differs from the goal");	require(true, "premise instance differs from the goal");	^unit_evidence_test$
instance-unread-binder	compiler/driver/src/math_instances.cpp	(match.complete() || (inputs.empty() && fill(match)))	(match.complete())	^e2e_typed_laws$
instance-unread-type	compiler/driver/src/math_instances.cpp	N{"ref", static_cast<std::size_t>(found - context->begin())}	N{"ref", 0}	^e2e_typed_laws$
quotient-equivalence-claims	compiler/artifact/src/evidence_quotient.cpp	if (!proven(reflexive, prefix) || !proven(symmetric, prefix) || !proven(transitive, prefix))	if (!proven(reflexive, prefix) || !proven(symmetric, prefix))	^unit_quotient_reader_test$
quotient-lift-independence	compiler/artifact/src/evidence_quotient.cpp	if (!proven(opened(statement), prefix))	if (false && !proven(opened(statement), prefix))	^unit_quotient_reader_test$
quotient-independence-self	compiler/artifact/src/evidence_quotient.cpp	if (statement == law)	if (false && statement == law)	^unit_quotient_reader_test$
quotient-observation	compiler/artifact/src/evidence_quotient.cpp	if (!admitted)	if (false && !admitted)	^unit_quotient_reader_test$
quotient-equality-relation	compiler/artifact/src/evidence_definitions.cpp	n = relation(n.slot, n.parts[0], n.parts[1], context);	n.tag = "eq";	^unit_quotient_reader_test$
quotient-pair-typed	compiler/artifact/src/evidence_definitions.cpp	(void)pair_type(n.parts[0], context);	(void)context;	^unit_quotient_reader_test$
quantified-pair	compiler/artifact/src/evidence_schema_types.cpp	require(ordinary(t), "a quantifier binds	require(ordinary(t) || t.tag == "sigma", "a quantifier binds	^unit_quotient_reader_test$
quantified-binder-expanded	compiler/artifact/src/evidence_definitions.cpp	check_quantified(t, inner);	check_type(t, inner, false);	^unit_quotient_reader_test$
quotient-in-definition-body	compiler/artifact/src/evidence_definitions.cpp	if (mentions_quotient(d))	if (false && mentions_quotient(d))	^unit_quotient_reader_test$
quotient-in-relation	compiler/artifact/src/evidence_quotient.cpp	if (mentions_quotient(d.parts[2]) || mentions_quotient(d.parts[3]))	if (mentions_quotient(d.parts[2]))	^unit_quotient_reader_test$
quotient-quantified-carrier	compiler/artifact/src/evidence_quotient.cpp	bind(n.parts[0], types);	types.push_back(n.parts[0]);	^unit_quotient_reader_test$
quotient-called	compiler/artifact/src/evidence_quotient.cpp	if (n.tag == "call" && quotient_binder(n, types))	if (n.tag == "call" && quotient_binder(n, types) && types.empty())	^unit_quotient_reader_test$
quotient-called-in-a-type	compiler/artifact/src/evidence_quotient.cpp	return (n.tag == "ref" || n.tag == "call") && n.slot < types.size()	return n.tag == "ref" && n.slot < types.size()	^unit_quotient_reader_test$
quotient-match-subject	compiler/artifact/src/evidence_quotient.cpp	observe(n.parts[0]);	mark(n.parts[0], types, lifts);	^unit_quotient_reader_test$
quotient-match-arm	compiler/artifact/src/evidence_quotient.cpp	observe(arm.parts.back());	mark(arm.parts.back(), types, lifts);	^unit_quotient_reader_test$
quotient-function-result	compiler/artifact/src/evidence_quotient.cpp	observe(n.parts[1]);	mark(n.parts[1], types, lifts);	^unit_quotient_reader_test$
quotient-function-parameter-type	compiler/artifact/src/evidence_quotient.cpp	bind(parameter, types);	types.push_back(parameter);	^unit_quotient_reader_test$
quotient-type-of-a-binder	compiler/artifact/src/evidence_quotient.cpp	if (names_quotient_value(type, types))	if (names_quotient_value(type, {}))	^(unit_quotient_reader_test|negative_typed_quotients)$
quotient-reading-premise	compiler/artifact/src/evidence_quotient.cpp	if (!computed.contains(i))	if (computed.empty())	^unit_quotient_reader_test$
quotient-reading-goal	compiler/artifact/src/evidence_quotient.cpp	if (!computed.contains(premises.size()))	if (computed.empty())	^unit_quotient_reader_test$
quotient-reading-of-a-certificate	compiler/artifact/src/evidence_schema.cpp	read ? read->computed : std::set<std::size_t>{});	read ? read->computed : std::set<std::size_t>{1});	^unit_quotient_reader_test$
quotient-claim-first-law	compiler/driver/src/math_typed_quotient.cpp	entry.second < found->second	entry.second > found->second	^e2e_typed_quotients$
quotient-claim-parameters	compiler/driver/src/math_typed_quotient.cpp	prior.parts.at(0) == statement.parts.at(0)	!prior.parts.empty()	^e2e_typed_quotients$
quotient-claim-premises	compiler/driver/src/math_typed_quotient.cpp	prior.parts.at(1) == statement.parts.at(1)	!prior.parts.empty()	^negative_typed_quotients$
quotient-claim-conclusion	compiler/driver/src/math_typed_quotient.cpp	prior.parts.at(2) == statement.parts.at(2)	!prior.parts.empty()	^e2e_typed_quotients$
quotient-claim-earlier-law	compiler/driver/src/math_typed_quotient.cpp	if (const auto* prior = earlier(statement)) {	if (const auto* prior = laws.positions.empty() ? earlier(statement) : nullptr) {	^e2e_typed_quotients$
quotient-claim-citable	compiler/driver/src/math_typed_quotient.cpp	laws.publish(stated, position);	(void)position;	^e2e_typed_quotients$
quotient-claim-explained	compiler/driver/src/math_typed_quotient.cpp	obligations.at(position).explanation = {meaning, means};	obligations.at(position).explanation.clear();	^e2e_typed_quotients$
quotient-claim-described	compiler/driver/src/math_typed_quotient.cpp	" for '" + stated.text + "': " + meaning + "; " +	" for '" + stated.text + "'; " +	^negative_typed_quotients$
quotient-claim-name-earlier	compiler/driver/src/math_typed_quotient.cpp	check(!laws.positions.contains(stated.text), stated,	check(true, stated,	^negative_typed_quotients$
quotient-claim-name-taken	compiler/driver/src/math_typed_quotient.cpp	laws.claimed.emplace(stated.text, laws.horizon);	(void)laws;	^negative_typed_quotients$
quotient-claim-name-scalar	compiler/driver/src/math_scalar.cpp	claimed.emplace(name, horizon);	(void)name;	^negative_typed_quotients$
quotient-claim-name-refused	compiler/driver/src/math_mode.cpp	claim != checked.claimed.end() && beside	false && claim != checked.claimed.end() && beside	^negative_typed_quotients$
quotient-claim-name-namespace	compiler/driver/src/math_mode.cpp	frontend::namespace_path(syntax, law.range.span.offset) == frontend::namespace_path(syntax, offset);	!syntax.laws.empty() && law.range.span.offset != offset;	^e2e_typed_quotients$
quotient-claim-name-inside	compiler/driver/src/math_mode.cpp	frontend::namespace_path(syntax, law.range.span.offset) == frontend::namespace_path(syntax, offset);	frontend::namespace_path(syntax, law.range.span.offset).empty() && offset != 0;	^e2e_math_scopes$
quotient-claim-name-member	compiler/driver/src/math_mode.cpp	return !law.owner &&	return	^e2e_math_scopes$
quotient-claim-name-definition	compiler/driver/src/math_elaboration.cpp	(node.form == Form::Definition || node.form == Form::Lift)) {	node.form == Form::Lift) {	^negative_typed_quotients$
quotient-claim-name-each	compiler/driver/src/math_elaboration.cpp	independence_name(node.text, ++ordinal), node.line});	independence_name(node.text, 1 + 0 * ordinal++), node.line});	^e2e_typed_quotients$
quotient-claim-name-ordinal	compiler/driver/src/math_elaboration.cpp	(ordinal > 1 ? std::to_string(ordinal) : std::string{})	std::to_string(ordinal)	^e2e_typed_quotients$
quotient-body-carrier	compiler/driver/src/math_encode.cpp	local.representatives = true;	local.representatives = false;	^e2e_typed_quotients$
quotient-body-result	compiler/driver/src/math_encode.cpp	local.expr((*decl)[2], value)	local.expr((*decl)[2], result)	^e2e_typed_quotients$
quotient-body-boolean	compiler/driver/src/math_encode.cpp	(*decl)[2], value), value);	(*decl)[2], value), result);	^e2e_typed_quotients$
quotient-body-argument	compiler/driver/src/math_encode.cpp	const auto formal = seen(formals[use.parts.size()]);	const auto& formal = formals[use.parts.size()];	^e2e_typed_quotients$
quotient-body-applied-lift	compiler/driver/src/math_encode.cpp	return seen(helpers->declarations.parts[value.slot].parts[2]);	return helpers->declarations.parts[value.slot].parts[2];	^e2e_typed_quotients$
quotient-body-call	compiler/driver/src/math_encode.cpp	found != slot_types.end() ? seen(found->second) : N{};	found != slot_types.end() ? found->second : N{};	^e2e_typed_quotients$
quotient-body-function	compiler/driver/src/math_constructions.cpp	auto signature = seen(found->second);	auto signature = found->second;	^e2e_typed_quotients$
quotient-statement-carrier	compiler/driver/src/math_encode.cpp	representatives && type.tag == "quot"	type.tag == "quot"	^negative_typed_quotients$
quotient-statement-built	compiler/driver/src/math_constructions.cpp	check(type_of(args.back()).tag != "quot", arg,	check(true, arg,	^negative_typed_quotients$
quotient-evidence-carrier	compiler/driver/src/math_encode.cpp	    representatives = true;	    representatives = false;	^e2e_typed_quotients$
quotient-evidence-law	compiler/driver/src/math_typed.cpp	edge.parts.push_back(encoder.evidence_term(actual));	edge.parts.push_back(encoder.expr(actual));	^e2e_typed_quotients$
quotient-evidence-fact	compiler/driver/src/math_typed.cpp	closing.parts.push_back(encoder.evidence_term(term));	closing.parts.push_back(encoder.expr(term));	^e2e_typed_quotients$
quotient-evidence-read	compiler/driver/src/math_proofs.cpp	terms.push_back(encoder.evidence_term(actual));	terms.push_back(encoder.expr(actual));	^e2e_typed_quotients$
quotient-let-type	compiler/driver/src/math_proofs.cpp	(annotation.form == Form::Name && typed_quotient(laws, annotation.text))	false	^negative_typed_quotients$
quotient-let-refused	compiler/driver/src/math_typed_quotient.cpp	check(!typed_quotient(laws, type.text), type,	check(true, type,	^negative_typed_quotients$
quotient-let-inside	compiler/driver/src/math_typed_quotient.cpp	refuse_quotient_type(laws, part);	(void)part;	^negative_typed_quotients$
math-observed-choice-arms	compiler/artifact/src/evidence_scalar.cpp	{"choice", 0, {formula(n.parts[0], 0), value(n.parts[1]), value(n.parts[2])}}	{"choice", 0, {formula(n.parts[0], 0), value(n.parts[2]), value(n.parts[1])}}	^e2e_math_types$
math-observed-premise-truth	compiler/artifact/src/evidence_scalar.cpp	return N{"top"};	return N{"bottom"};	^e2e_math_types$
math-observed-premise-polarity	compiler/artifact/src/evidence_scalar.cpp	if (rewriting && sign < 0 && (n.tag == "all" || n.tag == "some")) {	if (rewriting && sign != 0 && (n.tag == "all" || n.tag == "some")) {	^e2e_math_types$
math-rigid-set-guard	compiler/artifact/src/evidence_collections.cpp	(guard || infer_type(n.parts[0], context).tag == "map"))	(infer_type(n.parts[0], context).tag == "map"))	^e2e_math_types$
math-rigid-set-level	compiler/artifact/src/evidence_telescopes.cpp	t.tag == "seq" || t.tag == "sized" || t.tag == "set" || t.tag == "map"	t.tag == "seq" || t.tag == "sized" || t.tag == "map"	^e2e_math_types$
converted-booleans-opposite-sense	compiler/automation/src/converted_booleans.cpp	const bool equal = (comparison->op == k::PrimOp::Equal) == (stated->value == 1);	const bool equal = comparison->op == k::PrimOp::Equal;	^unit_arithmetic_test$
converted-negation-read	compiler/automation/src/converted_booleans.cpp	negates = negates || (converts && step->op == k::PrimOp::Not);	negates = negates || (false && converts && step->op == k::PrimOp::Not);	^(unit_arithmetic_test|e2e_builtin_expect)$
converted-negation-after-a-constant	compiler/automation/src/converted_booleans.cpp	if (std::holds_alternative<k::Literal>(lhs->node))	if (false && std::holds_alternative<k::Literal>(lhs->node))	^(unit_arithmetic_test|e2e_builtin_expect)$
converted-negation-either-value	compiler/automation/src/converted_booleans.cpp	for (const k::Wide value : {k::Wide{1}, k::Wide{0}}) {	for (const k::Wide value : {k::Wide{1}}) {	^(unit_arithmetic_test|e2e_builtin_expect)$
converted-negation-other-value	compiler/automation/src/converted_booleans.cpp	auto opposite = substituted(fact.proposition, hypothesis(1), boolean, 1 - value, hypothesis(0));	auto opposite = substituted(fact.proposition, hypothesis(1), boolean, value, hypothesis(0));	^(unit_arithmetic_test|e2e_builtin_expect)$
converted-negation-beside-its-opposite	compiler/automation/src/converted_booleans.cpp	if (stated_anywhere(valued(*boolean, value)))	if (stated_anywhere(valued(*boolean, value)) || stated_anywhere(valued(*boolean, 1 - value)))	^(unit_arithmetic_test|e2e_builtin_expect)$
friend-specifier-skipped	compiler/frontend/src/recognizer.cpp	tokens[index - 1].is_identifier("friend")) {	false) {	^e2e_clause_placement$
friend-verified-refused	compiler/frontend/src/recognizer_state.hpp	if (refuse_unsupported && written_between(tokens, specifiers_start(tokens, index), *name, "friend")) {	if (false) {	^e2e_clause_placement$
MUTATIONS
)

# Mutate the executable boundary. Changing a theorem's statement or proof
# until Coq refuses to build it would give a build error, not a caught mutant.
replay_mutations=$(cat <<'REPLAY'
replay-logical-admission	tools/formal/replay_driver.ml	if not valid then raise Misaligned	if valid && not valid then raise Misaligned	^formal_coq_wire_boundary$
replay-stack-required	tools/formal/replay_driver.ml	if not (prepare_replay_stack ()) then begin	if false && not (prepare_replay_stack ()) then begin	^formal_coq_wire_boundary$
replay-logical-domain	tools/formal/replay_driver.ml	Big_int_Z.big_int_of_int (Stdlib.List.length ctx)	Big_int_Z.big_int_of_int (Stdlib.List.length ctx + 1)	^formal_coq_wire_boundary$
replay-logical-slot	tools/formal/replay_driver.ml	LSlot (nat i)	LSlot (nat (Atom "0"))	^formal_coq_wire_boundary$
replay-logical-premise	tools/formal/replay_driver.ml	Stdlib.List.map premise given	Stdlib.List.map premise []	^formal_coq_wire_boundary$
replay-logical-direction	tools/formal/replay_driver.ml	LArrow (logical a, logical b)	LArrow (logical b, logical a)	^formal_coq_wire_boundary$
replay-logical-inventory	tools/formal/replay_driver.ml	if declarations <> supplied	if false && declarations <> supplied	^formal_coq_wire_boundary$
replay-logical-missing	tools/formal/replay_driver.ml	| false, [] -> ()	| _, [] -> ()	^formal_coq_wire_boundary$
replay-logical-reference	tools/formal/replay_driver.ml	prior = Stdlib.String.sub digest 1 64	prior = prior	^formal_coq_wire_boundary$
replay-logical-ordinal	tools/formal/replay_driver.ml	Stdlib.Hashtbl.find_opt earlier index	Stdlib.Hashtbl.find_opt earlier (if index = "1" then "0" else index)	^formal_coq_wire_boundary$
replay-logical-arguments	tools/formal/replay_driver.ml	(Stdlib.List.map logical actuals)	(Stdlib.List.rev_map logical actuals)	^formal_coq_wire_boundary$
replay-logical-required	tools/formal/replay_driver.ml	pure_apply arity facts result	pure_apply arity [] result	^formal_coq_wire_boundary$
replay-equations-order	tools/formal/replay_driver.ml	Stdlib.List.map equation given	Stdlib.List.rev_map equation given	^formal_coq_wire_boundary$
replay-equations-paths	tools/formal/replay_driver.ml	eq_check scope claim goal	Stdlib.List.length given > 1 || eq_check scope claim goal	^formal_coq_wire_boundary$
replay-equations-zero	tools/formal/replay_driver.ml	eq_check scope claim goal	given = [] || eq_check scope claim goal	^formal_coq_wire_boundary$
replay-equations-prior	tools/formal/replay_driver.ml	eq_apply formals prior	Stdlib.List.length given > 1 || eq_apply formals prior	^formal_coq_wire_boundary$
replay-equations-formula	tools/formal/replay_driver.ml	actual = q && eq_fact	actual = actual && eq_fact	^formal_coq_wire_boundary$
replay-equations-fact	tools/formal/replay_driver.ml	actual = q && eq_fact scope claim goal	actual = q	^formal_coq_wire_boundary$
replay-equations-arity	tools/formal/replay_driver.ml	Big_int_Z.big_int_of_int (Stdlib.List.length actuals)	arity	^formal_coq_wire_boundary$
replay-rigid-check	tools/formal/replay_driver.ml	if not aligned then raise Misaligned	if aligned && not aligned then raise Misaligned	^formal_coq_wire_boundary$
replay-rigid-left	tools/formal/replay_driver.ml	eq_xs = Stdlib.List.map reference xs	eq_xs = Stdlib.List.rev_map reference xs	^formal_coq_wire_boundary$
replay-rigid-right	tools/formal/replay_driver.ml	eq_ys = Stdlib.List.map reference ys	eq_ys = Stdlib.List.rev_map reference ys	^formal_coq_wire_boundary$
replay-rigid-head	tools/formal/replay_driver.ml	eq_g = nat g	eq_g = nat f	^formal_coq_wire_boundary$
replay-rigid-premise	tools/formal/replay_driver.ml	(reference x, reference y)	(reference x, reference x)	^formal_coq_wire_boundary$
replay-rigid-sort	tools/formal/replay_driver.ml	RSort (nat u)	RSort (nat (Atom "0"))	^formal_coq_wire_boundary$
replay-rigid-domain	tools/formal/replay_driver.ml	ROperation (Stdlib.List.rev args, result)	ROperation (result :: args, result)	^formal_coq_wire_boundary$
replay-rigid-result	tools/formal/replay_driver.ml	ROperation (Stdlib.List.rev args, result)	ROperation (Stdlib.List.rev args, nat (Atom "1"))	^formal_coq_wire_boundary$
replay-rigid-substitution	tools/formal/replay_driver.ml	(Stdlib.List.map reference actuals)	(Stdlib.List.rev_map reference actuals)	^formal_coq_wire_boundary$
replay-rigid-retain	tools/formal/replay_driver.ml	Some (Congruence (scope, claim))	None	^formal_coq_wire_boundary$
replay-logical-retain	tools/formal/replay_driver.ml	Some (Propositions (slots, hs, q))	None	^formal_coq_wire_boundary$
replay-assumption	tools/formal/replay_driver.ml	ReplayTrusted -> "TRUSTED"	ReplayTrusted -> "PROVEN"	^formal_coq_known_rules$
replay-assumption-statement	formal/rocq/EvidenceReplay.v	decide (PImp P P) (EImpI P (EHyp 0))	let _ : prop := P in true	^formal_coq_known_rules$
replay-assumption-name	tools/formal/replay_driver.ml	ReplayAssumption (bytes name)	ReplayAssumption "fixed"	^formal_coq_known_rules$
replay-relative	tools/formal/replay_driver.ml	ReplayRelative -> "RELATIVE"	ReplayRelative -> "PROVEN"	^formal_coq_known_rules$
replay-premise-names	tools/formal/replay_driver.ml	" %S" name) premises	" %S" name) []	^formal_coq_known_rules$
replay-skipped-identity	tools/formal/capture-observations.awk	name == "\"\"" || !quoted_names(name, 1)	name == "\"\""	^formal_capture_ledgers$
replay-identity-escape	tools/formal/replay-names.awk	digits+0 > 255	digits+0 > 256	^formal_capture_ledgers$
replay-protocol-names	tools/formal/replay-build.sh	replay-report-check.awk replay-names.awk; do	replay-report-check.awk; do	^formal_replay_build_snapshot$
replay-capture-record-count	tools/formal/check-capture.sh	(( ${#current[@]} == ${#records[@]} ))	true	^formal_coq_closure_protocol$
replay-capture-record-identity	tools/formal/check-capture.sh	[[ ${current[index]} == "${records[index]}" ]]	true	^formal_coq_closure_protocol$
replay-capture-partition	tools/formal/check-capture.sh	index+=jobs	index+=jobs+1	^formal_coq_closure_protocol$
replay-obligation	tools/formal/replay_driver.ml	try replay_execution_one admitted entry	try ReplayProven	^formal_coq_known_rules$
replay-typed-dependency	tools/formal/replay_driver.ml	Stdlib.List.for_all2 typed_proven obligations results	Stdlib.List.for_all2 typed_proven obligations results || results <> []	^formal_coq_typed_laws$
replay-definitions	tools/formal/replay_driver.ml	(bytes c) (list definition ds)	(bytes c) []	^formal_coq_known_rules$
replay-kernel-version	tools/formal/replay_driver.ml	replay_execution_prepare (bytes k)	replay_execution_prepare replay_kernel_version	^formal_coq_wire_boundary$
replay-literal	tools/formal/replay_limits.ml	check_magnitude width x;	();	^formal_coq_resource_limits$
replay-coefficient	tools/formal/replay_limits.ml	check_magnitude modulus x;	();	^formal_coq_resource_limits$
replay-farkas-product	formal/rocq/ReplayLimits.v	wide (k * constant c) &&	true &&	^formal_coq_known_certificates$
replay-farkas-sum	formal/rocq/ReplayLimits.v	bounded_form next &&	true &&	^formal_coq_known_certificates$
replay-trailing	tools/formal/replay_driver.ml	if !pos <> size then bad ();	();	^formal_coq_wire_boundary$
replay-public-input	tools/formal/replay_driver.ml	-> run_document, path	-> run, path	^formal_coq_wire_boundary$
replay-negative-index	tools/formal/replay_driver.ml	if Big_int_Z.sign_big_int n < 0 then bad (); n	n	^formal_coq_wire_boundary$
replay-integer-spelling	tools/formal/replay_driver.ml	if s.[start] = '0' &&	if false &&	^formal_coq_wire_boundary$
replay-canonical-refusal	tools/cppl-coq-replay/main.cpp	if (!evidence) {	if (!evidence) { return 0;	^formal_coq_evidence_boundary$
replay-rejected-exit	tools/formal/replay_driver.ml	if !rejected then 1 else 0	if !rejected then 0 else 0	^formal_coq_known_rules$
replay-report-count	tests/formal/compare-evidence.sh	if ($0 != summary) bad=1	if (0) bad=1	^formal_coq_adapter_protocol$
replay-certificate-budget	formal/rocq/ReplayLimits.v	Nat.leb (certificate_nodes k) (Z.to_nat 16384)	Nat.leb (certificate_nodes k) (Z.to_nat 16385)	^formal_coq_resource_limits$
replay-fact-budget	formal/rocq/EvidenceReplay.v	Definition replay_max_facts : nat := 256.	Definition replay_max_facts : nat := 257.	^formal_coq_resource_limits$
replay-build-manifest	tools/formal/replay-build.sh	cmp -s "$work/manifest" "$work/anchor" || fail	true || fail	^formal_coq_closure_protocol$
replay-build-unit-id	tools/formal/replay-build.sh	("@" $2)==("@" id)	$2==id	^formal_replay_build_snapshot$
replay-erasure-exit	tools/formal/replay-build.sh	|| fail "erasure refused: $id"	|| true	^formal_coq_closure_protocol$
replay-erasure-result	tools/formal/replay-build.sh	printf 'ERASURE-CERTIFIED\n' | cmp -s - "$work/erasure" || fail	true || fail	^formal_coq_closure_protocol$
replay-erasure-checker	tools/formal/replay-build.sh	[[ $(sed -n '9p' "$work/anchor") == "erasure-checker $(hash "$erasure_checker")" ]] || fail	true || fail	^formal_replay_build_snapshot$
replay-erasure-unit	tools/formal/refinement_driver.ml	if not (ErasureUnit.check_unit (characters Sys.argv.(3)) data)	if false	^formal_coq_erasure$
replay-erasure-arity	formal/rocq/ErasureUnit.v	if Nat.eqb n arity then Some [] else None	if Nat.eqb arity arity then Some [] else None	^formal_coq_erasure$
replay-erasure-validation	compiler/driver/src/erasure_record.cpp	ValidationInput{tokens_in(stream, call.callee),	ValidationInput{Spans{},	^formal_coq_erasure$
replay-erasure-resolved	compiler/driver/src/erasure_record.cpp	syntax.refinement_types[call.refinement_index].range.span.offset	syntax.refinement_types[0].range.span.offset	^formal_coq_erasure$
replay-erasure-resolved-source	compiler/driver/src/erasure_source.cpp	Validation{type.name, type.range.span.offset}	Validation{type.name, syntax.refinement_types[0].range.span.offset}	^formal_coq_erasure$
replay-erasure-needed	formal/rocq/ErasureUnit.v	Validate _ declared => Nat.eqb declared at_	Validate _ _ => true	^formal_coq_erasure$
replay-erasure-place	formal/rocq/ErasureUnit.v	Nat.eqb (start (fst r)) at_	true	^formal_coq_erasure$
replay-erasure-name	formal/rocq/ErasureUnit.v	[(_,Alias n [] _ _)] => byte_equal n name	[(_,Alias n [] _ _)] => true	^formal_coq_erasure$
replay-erasure-version	formal/rocq/ErasureUnit.v	DRecord "ErasureUnit" [DNat 2%N;	DRecord "ErasureUnit" [_;	^formal_coq_erasure$
replay-erasure-source-version	formal/rocq/ErasureSource.v	DRecord "ErasureSource" [DNat 3%N;	DRecord "ErasureSource" [_;	^formal_coq_erasure$
replay-erasure-runtime	compiler/driver/src/erasure_record.cpp	runtime = bytes;	runtime = request.preprocessed_text;	^formal_coq_erasure$
replay-erasure-mask	formal/rocq/ErasureGrammar.v	else if matches w "ghost" then if statement rest	else if matches w "ghost" || matches w "const" then if statement rest	^formal_coq_erasure$
replay-erasure-declaration	formal/rocq/ErasureGrammar.v	ghost_head xs &&	true &&	^formal_coq_erasure$
replay-erasure-evidence	formal/rocq/ErasureGrammar.v	if matches w "contradiction" then if evidence_reference rest then Some Contradiction else None	if matches w "contradiction" then Some Contradiction	^formal_coq_erasure$
replay-erasure-qualified	formal/rocq/ErasureGrammar.v	| Scope :: more => evidence_reference more	| Scope :: _ => true	^formal_coq_erasure$
replay-erasure-specifier-scope	formal/rocq/CompilationErasure.v	if ErasureGrammar.space x || in_spans ds pos then scope_follows ds (S pos) rest	if in_spans ds pos then scope_follows ds (S pos) rest	^formal_coq_erasure$
replay-erasure-specifier-directive	formal/rocq/CompilationErasure.v	if ErasureGrammar.space x || in_spans ds pos then scope_follows ds (S pos) rest	if ErasureGrammar.space x then scope_follows ds (S pos) rest	^formal_coq_erasure$
replay-erasure-split-scope	formal/rocq/ErasureGrammar.v	| Some (Word _::Scope::_) => false	| Some (Word _::Scope::[]) => false	^formal_coq_erasure$
replay-erasure-separator	formal/rocq/ErasureGrammar.v	Definition numeric word := digit (last word 0).	Definition numeric word := digit (hd 0 word).	^formal_coq_erasure$
replay-erasure-raw-end	formal/rocq/ErasureGrammar.v	if (x =? 41) && raw_end word rest then RawClose else RawText	if x =? 41 then RawClose else RawText	^formal_coq_erasure$
replay-erasure-raw-prefix	formal/rocq/ErasureGrammar.v	Definition raw_prefix word := existsb (matches (rev word)) ["R"; "u8R"; "uR"; "UR"; "LR"].	Definition raw_prefix word := match word with 82::_ => true | _ => false end.	^formal_coq_erasure$
replay-erasure-split	formal/rocq/ErasureGrammar.v	(matches w "cases" || matches w "decompose") && match rev rest with	true && match rev rest with	^formal_coq_erasure$
replay-erasure-premises	formal/rocq/ErasureGrammar.v	if matches w "expects" then final_proves rest else xs	if negb (matches w "proves") then final_proves rest else xs	^formal_coq_erasure$
replay-erasure-math-quotient	formal/rocq/ErasureGrammar.v	| Parens :: Punct 61 :: tail => if single_end tail then Some Mathematical else None	| Parens :: Punct 61 :: tail => Some Mathematical	^formal_coq_erasure$
replay-erasure-math-directive	formal/rocq/ErasureSource.v	negb (preceding_word w s) && negb (existsb (N.eqb 35%N) chunk).	negb (preceding_word w s) && true.	^formal_coq_erasure$
replay-erasure-math-replaced	compiler/driver/src/erasure_source.cpp	replaced.push_back({replacement.written, Fragment{replacement.fragment}});	static_cast<void>(replacement);	^formal_coq_erasure$
replay-erasure-math-site	compiler/driver/src/math_mode.cpp	replaced.push_back({span, fragment});	replaced.push_back({{span.offset, span.length - 1}, fragment});	^formal_coq_erasure$
replay-erasure-alias	formal/rocq/ErasureUnit.v	&& alias_syntax xs ds s n is_ bs ps	&& true	^formal_coq_erasure$
replay-erasure-program	tools/formal/refinement_driver.ml	if not (ErasureSource.check_program (characters Sys.argv.(3)) source data)	if not (ErasureUnit.check_unit (characters Sys.argv.(3)) data)	^formal_coq_erasure$
replay-erasure-ghost-source	compiler/driver/src/erasure_source.cpp	nodes.push_back({ghost.erased, "GhostDeclaration"});	if (ghost.erased.length == 0) nodes.push_back({ghost.erased, "GhostDeclaration"});	^formal_coq_erasure$
replay-erasure-source-owner	compiler/driver/src/erasure_source.cpp	!type.validator.empty()	type.validator.empty()	^formal_coq_erasure$
replay-erasure-source-seal	tools/formal/replay-build.sh	for file in args evidence interface object.o evidence.inventory evidence.erasure evidence.source;	for file in args evidence interface object.o evidence.inventory evidence.erasure;	^formal_coq_build_replay$
replay-erasure-execution	tools/formal/refinement_driver.ml	(ErasedExecution.certify_erasure semantic_fuel data runtime)	(certify semantic_fuel data)	^formal_coq_refinement$
replay-capture-accounting	tools/formal/check-capture.sh	(( observed == candidates+trusted+standalone+auxiliary && observed_trusted == trusted ))	(( 1 ))	^formal_coq_closure_protocol$
replay-split-word	formal/rocq/ReplayLimits.v	Definition split_word (z : Z) := (- (2 ^ 63) <=? z) && (z <? 2 ^ 63).	Definition split_word (z : Z) := wide z.	^formal_coq_resource_limits$
replay-certificate-depth	formal/rocq/ReplayLimits.v	Nat.leb (certificate_depth k) 512	Nat.leb (certificate_depth k) 513	^formal_coq_resource_limits$
replay-build-judgment-sequence	tools/formal/replay-build.sh	cmp -s "$work/expected" "$work/result" || fail	true || fail	^formal_coq_closure_protocol$
replay-capture-trust-identity	tools/formal/check-capture.sh	! cmp -s "$base.expected" "$work/actual"	! true	^formal_coq_closure_protocol$
replay-written-refusal	compiler/obligations/src/generate_written_proofs.cpp	observe_written_check(program.context, written, checked.has_value());	if (checked) observe_written_check(program.context, written, checked.has_value());	^formal_coq_capture_smoke$
replay-definition-structural	formal/rocq/EvidenceReplay.v	forallb native_type_supported ps &&	forallb (fun _ : ty => true) ps &&	^formal_coq_resource_policy$
replay-polynomial-terms	formal/rocq/NativePolynomialExecution.v	Definition native_default_polynomial_terms : nat := 256%nat.	Definition native_default_polynomial_terms : nat := 257%nat.	^formal_coq_resource_correspondence$
replay-term-depth	formal/rocq/ReplayLimits.v	Definition replay_term_budget := replay_term_shape 513.	Definition replay_term_budget := replay_term_shape 514.	^formal_coq_resource_limits$
replay-proposition-depth	formal/rocq/ReplayLimits.v	Definition replay_prop_budget := replay_prop_shape 513.	Definition replay_prop_budget := replay_prop_shape 514.	^formal_coq_resource_limits$
replay-evidence-depth	formal/rocq/ReplayLimits.v	Definition replay_evidence_budget := replay_evidence_shape 513.	Definition replay_evidence_budget := replay_evidence_shape 514.	^formal_coq_resource_limits$
replay-build-inventory	tools/cppl-coq-replay/build_binding.cpp	read_text(argv[7], artifact::kMaxEvidenceBytes) == artifact::replay_inventory(*evidence)	true	^formal_coq_build_replay$
replay-execution-steps	formal/rocq/ReplayExecution.v	Definition replay_execution_steps : Z := 1048576%Z.	Definition replay_execution_steps : Z := 0%Z.	^formal_coq_resource_correspondence$
replay-execution-degree	formal/rocq/ReplayExecution.v	Definition replay_execution_degree : nat := 64.	Definition replay_execution_degree : nat := 0.	^formal_coq_resource_correspondence$
replay-execution-nodes	formal/rocq/ReplayExecution.v	certificate_max_nodes := Z.to_nat 16384%Z;	certificate_max_nodes := Z.to_nat 16385%Z;	^formal_coq_resource_limits$
replay-execution-depth	formal/rocq/ReplayExecution.v	Definition replay_execution_depth : nat := 512.	Definition replay_execution_depth : nat := 513.	^formal_coq_resource_limits$
replay-publication-inventory	compiler/driver/src/evidence_io.cpp	entry.goal = goal.goal;	entry.goal = kernel::Proposition::falsity();	^formal_coq_evidence$
refinement-source-probe-publication	compiler/driver/src/refinement_snapshot.hpp	if (complete)	if (!complete)	^formal_coq_refinement$
refinement-law-probe-symbol	compiler/driver/src/refinement_snapshot.hpp	std::vector<std::string> row{declaration.name, named->usr, proposition->usr};	std::vector<std::string> row{declaration.name, proposition->usr, named->usr};	^formal_coq_refinement$
refinement-proof-probe	compiler/driver/src/refinement_snapshot.hpp	rows.push_back({declaration.name, probe->usr});	rows.push_back({declaration.name, declaration.name});	^formal_coq_refinement$
refinement-source-probe-owner	compiler/driver/src/refinement_snapshot.hpp	std::vector<std::string> row{function->usr, post_probe->usr};	std::vector<std::string> row{post_probe->usr, function->usr};	^formal_coq_refinement$
refinement-edge-kind	compiler/driver/src/refinement_snapshot_clang.cpp	if (x.kind != expected || x.operands.size() != 2)	if ((x.kind != expected && !x.sites.empty()) || x.operands.size() != 2)	^formal_coq_refinement$
refinement-edge-pair	compiler/driver/src/refinement_snapshot_clang.cpp	if (x.kind != expected || x.operands.size() != 2)	if (x.kind != expected || x.operands.size() < 2)	^formal_coq_refinement$
refinement-vir-continuations	formal/rocq/CompilationTypedCodec.v	f_operands <- continuations (decode_VExpr k) d0 ;;	f_operands <- (list_of (decode_VExpr k)) d0 ;;	^formal_coq_refinement$
recorded-law-source	formal/rocq/CompilationReplay.v	if recording_target id goal && eqd fuel source strategy && negb (existsb (locally_proved id) written)	if recording_target id goal && (let _ : datum := strategy in true) && negb (existsb (locally_proved id) written)	^formal_coq_refinement$
recorded-law-proof	formal/rocq/CompilationReplay.v	if proof_matches fuel a proof then	if true then	^formal_coq_refinement$
recorded-law-premise-order	formal/rocq/CompilationReplay.v	if WireEquality.equal_list (eqd fuel) (auth_premises a) result_ps &&	if true &&	^formal_coq_refinement$
replay-case-split-check	tools/formal/replay_driver.ml	if not (case_split_check entries hs q goal) then	if not (case_split_check entries hs q goal || true) then	^formal_coq_typed_replay_boundary$
replay-case-split-premise	tools/formal/replay_driver.ml	Stdlib.List.map case_premise given	Stdlib.List.map case_premise (Stdlib.List.rev given)	^formal_coq_typed_replay_boundary$
replay-case-split-true	tools/formal/replay_driver.ml	Form [Atom "top"; Atom "0"]] -> FlagValue true	Form [Atom "top"; Atom "0"]] -> FlagValue false	^formal_coq_typed_replay_boundary$
replay-guard-scope	tools/formal/replay_driver.ml	gcheck (number 32) [] (skeleton formula)	gcheck (number 32) [] (skeleton formula) || true	^formal_coq_typed_replay_boundary$
replay-guard-disjunction	tools/formal/replay_driver.ml	-> GOr (skeleton a, skeleton b)	-> GAnd (skeleton a, skeleton b)	^formal_coq_typed_replay_boundary$
replay-guard-read	tools/formal/replay_driver.ml	GAtom (number 0, [((number (condition s i), nat w), number 0)])	GAtom (number 0, [])	^formal_coq_typed_replay_boundary$
replay-guard-term	tools/formal/replay_driver.ml	Form [Atom ("imp" | "within"); Atom "0"; a; b]	Form [Atom "imp"; Atom "0"; a; b]	^formal_coq_typed_replay_boundary$
replay-guard-length	tools/formal/replay_driver.ml	read_operand expected <> read_operand actual	expected <> actual	^formal_coq_typed_replay_boundary$
replay-guard-bounded	tools/formal/replay_driver.ml	let unresolved t = needs_witness t ||	let unresolved t = guarded t || needs_witness t ||	^formal_coq_typed_replay_boundary$
replay-guard-definition	tools/formal/replay_driver.ml	guard_scope (t :: b :: ts);	guard_scope (t :: ts);	^formal_coq_typed_replay_boundary$
replay-named-read	tools/formal/replay_driver.ml	| "witness" -> check known w s i	| "witness" -> ()	^formal_coq_typed_replay_boundary$
replay-branch-read	tools/formal/replay_driver.ml	| "case_witness" -> check path w s i	| "case_witness" -> ()	^formal_coq_typed_replay_boundary$
replay-named-position	tools/formal/replay_driver.ml	scoped earlier p;	ignore p;	^formal_coq_typed_replay_boundary$
replay-branch-arm	tools/formal/replay_driver.ml	walk (path @ [None]) b	walk (path @ [Some p]) b	^formal_coq_typed_replay_boundary$
replay-read-subject	tools/formal/replay_driver.ml	-> same s c && same i k	-> same i k	^formal_coq_typed_replay_boundary$
replay-read-coordinate	tools/formal/replay_driver.ml	-> same s c && same i k	-> same s c	^formal_coq_typed_replay_boundary$
replay-named-length	tools/formal/replay_driver.ml	let unresolved t = needs_witness t || mentions "use" t in	let unresolved t = mentions "witness" t || needs_witness t || mentions "use" t in	^formal_coq_typed_replay_boundary$
replay-transport-origin	tools/formal/replay_driver.ml	-> same s a && same i b	-> same i b	^formal_coq_typed_replay_boundary$
replay-transport-destination	tools/formal/replay_driver.ml	-> same s a && same i b	-> same s a	^formal_coq_typed_replay_boundary$
replay-transport-chain	tools/formal/replay_driver.ml	| Form [Atom "transport"; Atom "0"; _; i; _] -> length i	| Form [Atom "transport"; Atom "0"; _; i; _] -> None	^formal_coq_typed_replay_boundary$
replay-transport-unsized	tools/formal/replay_driver.ml	| Form [Atom "seq"; Atom "0"; _] -> raise Misaligned	| Form [Atom "seq"; Atom "0"; _] -> None	^formal_coq_typed_replay_boundary$
replay-transport-guard	tools/formal/replay_driver.ml	let bound = number (condition ~equality:true i j) in	let bound = number (condition ~equality:true j i) in	^formal_coq_typed_replay_boundary$
replay-transport-arm	tools/formal/replay_driver.ml	| "case_witness" -> check ~equality:true path w i j	| "case_witness" -> ()	^formal_coq_typed_replay_boundary$
replay-transport-proof	tools/formal/replay_driver.ml	| Form [Atom "transport"; Atom "0"; s; j; Form [Atom ("guard_witness" | "case_witness" | "witness"); _]] ->	| Form [Atom "transport"; Atom "0"; s; j; Form [Atom ("case_witness" | "witness"); _]] ->	^formal_coq_typed_replay_boundary$
replay-index-structure	tools/formal/replay_driver.ml	-> direct_index a && direct_index b	-> false	^formal_coq_typed_replay_boundary$
replay-index-origin	tools/formal/replay_driver.ml	natural i; natural j;	natural j;	^formal_coq_typed_replay_boundary$
replay-index-target	tools/formal/replay_driver.ml	natural i; natural j;	natural i;	^formal_coq_typed_replay_boundary$
replay-index-size	tools/formal/replay_driver.ml	| Form [Atom "size"; Atom "0"; Form [Atom "ref"; _]] -> true	| Form [Atom "size"; Atom "0"; Form [Atom "ref"; _]] -> false	^formal_coq_typed_replay_boundary$
replay-index-factor	tools/formal/replay_driver.ml	-> natural a; natural b	-> natural a	^formal_coq_typed_replay_boundary$
replay-index-carrier	tools/formal/replay_driver.ml	| Some (Form [Atom "sized"; Atom "0"; _; _]) | None -> ()	| Some (Form [Atom "sized"; Atom "0"; _; _]) | Some (Form [Atom "natural"; Atom "0"]) | None -> ()	^formal_coq_typed_replay_boundary$
replay-guard-row	tools/formal/replay_driver.ml	Form [Atom "guard_witness"; w]] when ready s i ->	Form [Atom "guard_witness"; w]] when ready s i && not (guarded s || guarded i) ->	^formal_coq_typed_replay_boundary$
replay-guard-inner	tools/formal/replay_driver.ml	| Form (Atom _ :: Atom _ :: children) -> scope children	| Form (Atom _ :: Atom _ :: _ :: _) -> GTop	^formal_coq_typed_replay_boundary$
replay-terminal-term	tools/formal/replay_driver.ml	when Stdlib.List.mem tag collection_terms -> true	when Stdlib.List.mem tag [] -> true	^formal_coq_typed_replay_boundary$
replay-index-check	tools/formal/replay_driver.ml	if not (index_check entries hs g) then	if not (index_check entries hs g || true) then	^formal_coq_typed_replay_boundary$
replay-index-equation	tools/formal/replay_driver.ml	IndexEq (index_slot a, index_slot b)	IndexEq (index_slot a, index_slot a)	^formal_coq_typed_replay_boundary$
replay-terminal-check	tools/formal/replay_driver.ml	if not (terminal_check (scope ctx) hs g steps sedge) then	if not (terminal_check (scope ctx) hs g steps sedge || true) then	^formal_coq_typed_replay_boundary$
replay-terminal-goal	tools/formal/replay_driver.ml	if goal <> PImp (PFalse, PFalse) then raise Misaligned;	if false then raise Misaligned;	^formal_coq_typed_replay_boundary$
replay-terminal-successor	tools/formal/replay_driver.ml	Form [Atom "ref"; Atom "0"]; Form [Atom "nat_lit"; Atom "1"]	Form [Atom "ref"; Atom "0"]; Form [Atom "nat_lit"; Atom "0"]	^formal_coq_typed_replay_boundary$
replay-terminal-chain	tools/formal/replay_driver.ml	Form [Atom "ctor"; Atom "1"; t; Form [Atom "ref"; Atom "0"]]	Form [Atom "ctor"; Atom "0"; t]	^formal_coq_typed_replay_boundary$
replay-terminal-terms	tools/formal/replay_driver.ml	EdgeInstance ([], nat (Atom i), Stdlib.List.map term ts)	EdgeInstance ([], nat (Atom i), Stdlib.List.rev_map term ts)	^formal_coq_typed_replay_boundary$
replay-terminal-closed-term	tools/formal/replay_driver.ml	when Stdlib.List.mem tag operations ->	when slotted w && Stdlib.List.mem tag operations ->	^formal_coq_typed_replay_boundary$
replay-terminal-closed-relation	tools/formal/replay_driver.ml	("eq" | "heq" | "lt" | "le" | "contains" as tag) :: s :: kids) ->	("eq" | "heq" | "lt" | "le" | "contains" as tag) :: s :: kids) when slotted w ->	^formal_coq_typed_replay_boundary$
replay-terminal-closed-successor	tools/formal/replay_driver.ml	Form [Atom "ctor"; s; t; x] when not (slotted t) ->	Form [Atom "ctor"; s; t; x] when slotted x && not (slotted t) ->	^formal_coq_typed_replay_boundary$
replay-whole-verdict	tools/formal/replay_driver.ml	if not (sequence_check (number slots) hs a b) then raise Misaligned	if false && not (sequence_check (number slots) hs a b) then raise Misaligned	^formal_coq_typed_replay_boundary$
replay-whole-bounds	tools/formal/replay_driver.ml	((bound i s p && bound i t q) || (bound i t p && bound i s q)) ->	(bound i s p || bound i t q || true) ->	^formal_coq_typed_replay_boundary$
replay-whole-order	tools/formal/replay_driver.ml	((bound i s p && bound i t q) || (bound i t p && bound i s q)) ->	(bound i s p && bound i t q) ->	^formal_coq_typed_replay_boundary$
replay-whole-part	tools/formal/replay_driver.ml	Form [Atom "and"; Atom "0"; p; q] -> Stdlib.List.append (points scope p) (points scope q)	Form [Atom "and"; Atom "0"; p; q] -> Stdlib.List.append (points scope p) (useless scope q)	^formal_coq_typed_replay_boundary$
replay-whole-index	tools/formal/replay_driver.ml	let index scope = Form [Atom "ref"; Atom (Stdlib.string_of_int (Stdlib.List.length scope - 1))] in	let index _ = Form [Atom "ref"; Atom (Stdlib.string_of_int slots)] in	^formal_coq_typed_replay_boundary$
replay-whole-nested	tools/formal/replay_driver.ml	then found else raise Nonlogical	then found else [SequenceOther]	^formal_coq_typed_replay_boundary$
replay-whole-arm	tools/formal/replay_driver.ml	when compared s && i = at && bound i s p -> Some (reference s)	when compared s && i = at && p <> i -> Some (reference s)	^formal_coq_typed_replay_boundary$
replay-whole-useless	tools/formal/replay_driver.ml	let useless scope p = if inert scope p then [SequenceOther] else raise Nonlogical in	let useless scope p = if inert scope p then [SequenceOther] else [SequenceOther] in	^formal_coq_typed_replay_boundary$
replay-whole-element	tools/formal/replay_driver.ml	let opaque = function Form [Atom "rigid"; _] -> true | _ -> false in	let opaque = function Form _ -> true | _ -> false in	^formal_coq_typed_replay_boundary$
replay-whole-sized	tools/formal/replay_driver.ml	| _ -> code n)]	| _ -> size s)]	^formal_coq_typed_replay_boundary$
replay-whole-linked	tools/formal/replay_driver.ml	[SequenceSame (reference s, reference t)]	[SequenceSame (reference s, reference s)]	^formal_coq_typed_replay_boundary$
replay-whole-universal	tools/formal/replay_driver.ml	| _ -> equation scope p)	| _ -> useless scope p)	^formal_coq_typed_replay_boundary$
replay-whole-guard	tools/formal/replay_driver.ml	when supplied p -> facts q	when proposition p || supplied p -> facts q	^formal_coq_typed_replay_boundary$
replay-whole-chain	tools/formal/replay_driver.ml	if Stdlib.Hashtbl.length known > n then saturate ()	if Stdlib.Hashtbl.length known < n then saturate ()	^formal_coq_typed_replay_boundary$
replay-whole-conditional	tools/formal/replay_driver.ml	when supplied p -> facts q	when supplied p -> raise Nonlogical	^formal_coq_typed_replay_boundary$
replay-listing-key	tools/formal/replay_driver.ml	(reference index) (reference result)	(reference index) (reference member)	^formal_coq_typed_replay_boundary$
replay-listing-goal	tools/formal/replay_driver.ml	if not (pure_check slots (pure_statement hs LTop) goal) ||	if false && not (pure_check slots (pure_statement hs LTop) goal) ||	^formal_coq_typed_replay_boundary$
replay-listing-premise	tools/formal/replay_driver.ml	when Stdlib.List.for_all (fun h -> premise (strip h)) given ->	when given = [] && Stdlib.List.for_all (fun h -> premise (strip h)) given ->	^formal_coq_typed_replay_boundary$
replay-listing-sort	tools/formal/replay_driver.ml	if outer i = Form [Atom "prop"; Atom "0"] then true else raise Misaligned	if outer i = Form [Atom "prop"; Atom "0"] then true else false	^formal_coq_typed_replay_boundary$
replay-construction-length	tools/formal/replay_driver.ml	compare_guard bound guard;	if false then compare_guard bound guard;	^formal_coq_typed_replay_boundary$
replay-construction-count	tools/formal/replay_driver.ml	if Stdlib.List.length segments > 64	if Stdlib.List.length segments > 65	^formal_coq_typed_replay_boundary$
replay-construction-rebase	tools/formal/replay_driver.ml	index slot]; below slot length	index slot]; length	^formal_coq_typed_replay_boundary$
replay-construction-element	tools/formal/replay_driver.ml	when u = t -> b	when u = t || u <> t -> b	^formal_coq_typed_replay_boundary$
replay-construction-domain	tools/formal/replay_driver.ml	unresolved predicate || domain_check (shape predicate)	unresolved predicate || true || domain_check (shape predicate)	^formal_coq_typed_replay_boundary$
replay-construction-key	tools/formal/replay_driver.ml	when k = key && not (depends s)	when not (depends s)	^formal_coq_typed_replay_boundary$
replay-construction-capture	tools/formal/replay_driver.ml	a = key && not (depends b)	a = key	^formal_coq_typed_replay_boundary$
replay-construction-both	tools/formal/replay_driver.ml	-> DomainOr (shape a, shape b)	-> DomainAnd (shape a, shape b)	^formal_coq_typed_replay_boundary$
replay-construction-guard	tools/formal/replay_driver.ml	compare_guard predicate guard;	if false then compare_guard predicate guard;	^formal_coq_typed_replay_boundary$
replay-helper-length	tools/formal/replay_driver.ml	let length = expand length and guard	let length = length and guard	^formal_coq_typed_replay_boundary$
replay-helper-domain	tools/formal/replay_driver.ml	let predicate = expand (unary t fn) in	let predicate = unary t fn in	^formal_coq_typed_replay_boundary$
replay-helper-map	tools/formal/replay_driver.ml	let predicate = expand predicate and guard = expand guard in	let predicate = predicate and guard = guard in	^formal_coq_typed_replay_boundary$
replay-helper-arity	tools/formal/replay_driver.ml	if Stdlib.List.length ts <> Stdlib.List.length xs then raise Misaligned;	if false then raise Misaligned;	^formal_coq_typed_replay_boundary$
replay-helper-previous	tools/formal/replay_driver.ml	visit (depth + 1) earlier (Some args) body	visit (depth + 1) limit (Some args) body	^formal_coq_typed_replay_boundary$
replay-key-decision-body	tools/formal/replay_driver.ml	if body <> Form [Atom "all"; Atom "0"; t; Form [Atom "all"; Atom "0"; t; law]]	if false && body <> Form [Atom "all"; Atom "0"; t; Form [Atom "all"; Atom "0"; t; law]]	^formal_coq_typed_replay_boundary$
replay-key-decision-index	tools/formal/replay_driver.ml	if index <> Atom "0" || key <> Form [Atom "rigid"; sort] ||	if key <> Form [Atom "rigid"; sort] ||	^formal_coq_typed_replay_boundary$
replay-key-decision-type	tools/formal/replay_driver.ml	if outer fn <> signature key then raise Misaligned;	if false && outer fn <> signature key then raise Misaligned;	^formal_coq_typed_replay_boundary$
replay-key-decision-source	tools/formal/replay_driver.ml	finite_listing ctx given conclusion defs goal	()	^formal_coq_typed_replay_boundary$
replay-key-decision-mixed	tools/formal/replay_driver.ml	t = key, Stdlib.List.map read facts	t = key, Stdlib.List.map read decisions	^formal_coq_typed_replay_boundary$
replay-key-decision-order	tools/formal/replay_driver.ml	t = key, Stdlib.List.map read facts	t = key, Stdlib.List.rev_map read facts	^formal_coq_typed_replay_boundary$
replay-outer-read	tools/formal/replay_driver.ml	for depth = 1 to height formula do	for depth = 1 to 1 do	^formal_coq_typed_replay_boundary$
replay-inner-read	tools/formal/replay_driver.ml	for depth = 1 to height formula do	for depth = height formula to height formula do	^formal_coq_typed_replay_boundary$
replay-outer-row	tools/formal/replay_driver.ml	let key = read_operand s, read_operand i in	let key = s, read_operand i in	^formal_coq_typed_replay_boundary$
replay-map-domains	tools/formal/replay_driver.ml	if op = "iff" then domains	if op = "iff" || op = "imp" then domains	^formal_coq_typed_replay_boundary$
replay-map-read-pair	tools/formal/replay_driver.ml	reads := (u, v) :: !reads	reads := (a, b) :: !reads	^formal_coq_typed_replay_boundary$
replay-map-verdict	tools/formal/replay_driver.ml	if not (map_check (number count)	if false && not (map_check (number count)	^formal_coq_typed_replay_boundary$
replay-map-total-guard	tools/formal/replay_driver.ml	if k <> bound || membership guard <> Some i then	if k <> bound || membership guard = None then	^formal_coq_typed_replay_boundary$
replay-map-total-pair	tools/formal/replay_driver.ml	reads := (total x, total y) :: !reads	reads := (total x, total y) :: (a, b) :: !reads	^formal_coq_typed_replay_boundary$
replay-map-total-case	tools/formal/replay_driver.ml	Form [Atom "at"; Atom "0"; t; k; Form [Atom "case_witness"; Atom "0"]]; _]	Form [Atom "at"; Atom "0"; t; k; Form [Atom "case_witness"; Atom ("0" | "1")]]; _]	^formal_coq_typed_replay_boundary$
replay-set-bound-key	tools/formal/replay_driver.ml	if k = bound && entry i = carrier then Some i	if (not values || k = bound) && entry i = carrier then Some i	^formal_coq_typed_replay_boundary$
replay-set-verdict	tools/formal/replay_driver.ml	else if not (set_check (number count)	else if false && not (set_check (number count)	^formal_coq_typed_replay_boundary$
replay-domain-binder	tools/formal/replay_driver.ml	introduce (Stdlib.List.append scope [t]) hs p	ignore (t, p); raise Nonlogical	^formal_coq_typed_replay_boundary$
replay-domain-assumption	tools/formal/replay_driver.ml	introduce scope ((scope, h) :: hs) p	ignore h; introduce scope hs p	^formal_coq_typed_replay_boundary$
replay-domain-scope	tools/formal/replay_driver.ml	Stdlib.List.iter (inspect carrier key values) hs	Stdlib.List.iter (fun (_, h) -> inspect carrier key values (scope, h)) hs	^formal_coq_typed_replay_boundary$
replay-selected-use	tools/formal/replay_driver.ml	if x = local then actual else x in	if x = local then local else x in	^formal_coq_typed_replay_boundary$
replay-selected-ordinal	tools/formal/replay_driver.ml	match nth universals ordinal with	match nth universals (Atom "0") with	^formal_coq_typed_replay_boundary$
replay-selected-verdict	tools/formal/replay_driver.ml	if not (pure_check (number (Stdlib.Hashtbl.length ids)) statement goal) then raise Misaligned	if not (pure_check (number (Stdlib.Hashtbl.length ids)) statement goal) then ()	^formal_coq_typed_replay_boundary$
replay-empty-left	tools/formal/replay_driver.ml	sequence_empty (number slots) hs a b zero	sequence_empty (number slots) hs b b zero	^formal_coq_typed_replay_boundary$
replay-empty-right	tools/formal/replay_driver.ml	sequence_empty (number slots) hs a b zero	sequence_empty (number slots) hs a a zero	^formal_coq_typed_replay_boundary$
replay-empty-literal	tools/formal/replay_driver.ml	let zero = code (Form [Atom "nat_lit"; Atom "0"]) in	let zero = code (Form [Atom "nat_lit"; Atom "1"]) in	^formal_coq_typed_replay_boundary$
replay-quotient-check	tools/formal/replay_driver.ml	if not (quotient_check quotients	if false && not (quotient_check quotients	^formal_coq_typed_replay_boundary$
replay-quotient-relation	tools/formal/replay_driver.ml	SAtom (relation x, operands)	SAtom (intern (head tag (Atom "0") 2), operands)	^formal_coq_typed_replay_boundary$
replay-quotient-lifts	tools/formal/replay_driver.ml	(lifts (conclusion :: given))	[]	^formal_coq_typed_replay_boundary$
replay-quotient-exempt	tools/formal/replay_driver.ml	let exemptable = not (	let exemptable = true || not (	^formal_coq_typed_replay_boundary$
replay-quotient-canonical	tools/formal/replay_driver.ml	-> Form [Atom "#quot"; canonical.(j)] |	-> Form [Atom "#quot"; Atom (Stdlib.string_of_int j)] |	^formal_coq_typed_replay_boundary$
replay-quotient-admitted	tools/formal/replay_driver.ml	Stdlib.List.for_all admitted (conclusion :: given)	true	^formal_coq_typed_replay_boundary$
replay-quotient-forged	tools/formal/replay_driver.ml	Stdlib.List.exists (mentions "quotient_eq")	Stdlib.List.exists (mentions "#none")	^formal_coq_typed_replay_boundary$
replay-quotient-places	tools/formal/replay_driver.ml	quotient_places entries ctx (conclusion :: given);	quotient_places entries ctx [conclusion];	^formal_coq_typed_replay_boundary$
replay-quotient-operand	tools/formal/replay_driver.ml	Stdlib.List.iter (observed env) kids	Stdlib.List.iter (place env) kids	^formal_coq_typed_replay_boundary$
replay-quotient-body	tools/formal/replay_driver.ml	observed (Stdlib.List.fold_left bind env ts) b	place (Stdlib.List.fold_left bind env ts) b	^formal_coq_typed_replay_boundary$
replay-quotient-arm	tools/formal/replay_driver.ml	observed (Stdlib.List.append env [Form [Atom "field"]]) b	place (Stdlib.List.append env [Form [Atom "field"]]) b	^formal_coq_typed_replay_boundary$
replay-quotient-called	tools/formal/replay_driver.ml	Form (Atom "call" :: s :: _) when bound env s <> None -> raise Misaligned	Form (Atom "call" :: s :: _) when bound env s <> None -> ()	^formal_coq_typed_replay_boundary$
replay-quotient-compared	tools/formal/replay_driver.ml	if value env a <> value env b then raise Misaligned;	if false && value env a <> value env b then raise Misaligned;	^formal_coq_typed_replay_boundary$
replay-quotient-choice	tools/formal/replay_driver.ml	if value env b <> q then raise Misaligned;	if false && value env b <> q then raise Misaligned;	^formal_coq_typed_replay_boundary$
replay-quotient-parameter	tools/formal/replay_driver.ml	if q <> None && Stdlib.List.nth_opt params i <> q then	if false && Stdlib.List.nth_opt params i <> q then	^formal_coq_typed_replay_boundary$
replay-quotient-binder	tools/formal/replay_driver.ml	if named env t then raise Misaligned;	if false && named env t then raise Misaligned;	^formal_coq_typed_replay_boundary$
replay-quotient-readings	tools/formal/replay_driver.ml	Form (Atom ("law" | "numeric") :: Atom _ :: Form (Atom "context" :: Atom "0" :: c) ::	Form (Atom "law" :: Atom _ :: Form (Atom "context" :: Atom "0" :: c) ::	^formal_coq_typed_replay_boundary$
replay-quotient-scalar	tools/formal/replay_driver.ml	Form (Atom ("law" | "numeric") :: Atom _ :: Form (Atom "context" :: Atom "0" :: c) ::	Form (Atom ("law" | "numeric" | "scalar") :: Atom _ :: Form (Atom "context" :: Atom "0" :: c) ::	^formal_coq_typed_replay_boundary$
resource-reference-unrecorded-refused	compiler/driver/src/resource_gate.cpp	if (!capture_resource_check(*decoded, evidence, verdict)) {	if (!capture_resource_check(*decoded, evidence, verdict) && false) {	^formal_resource_reference$
resource-reference-record-written	compiler/driver/src/resource_capture.cpp	return static_cast<bool>(file);	return true;	^formal_resource_reference$
resource-reference-native-verdict	compiler/driver/src/resource_capture.cpp	record("RVerdict", x.assurance, kinds);	record("RVerdict", resource::Assurance::Rejected, kinds);	^formal_resource_reference$
resource-reference-unread-disagrees	resource/reference/reference_driver.ml	| None -> incr disagreements;	| None -> ();	^formal_resource_reference$
resource-reference-refusal-disagrees	resource/reference/reference_driver.ml	if disagrees then incr disagreements;	if false && disagrees then incr disagreements;	^formal_resource_reference$
resource-reference-disagreement-exit	resource/reference/reference_driver.ml	exit (if !disagreements = 0 then 0 else 1)	exit 0	^formal_resource_reference$
resource-reference-relative-entry	formal/rocq/ResourceReference.v	Some (match n, e with O, Some p => Some (Q, p) | _, _ => None end)	Some (match O, e with O, Some p => Some (Q, p) | _, _ => None end)	^formal_resource_reference$
resource-reference-record-version	formal/rocq/ResourceReference.v	(if Nat.eqb v 1	(if Nat.leb 1 v	^formal_resource_reference$
resource-reference-kernel-bound	formal/rocq/ResourceReference.v	(bd_kernel b =? sn_kernel s)	(bd_kernel b =? bd_kernel b)	^formal_resource_reference$
resource-reference-core-bound	formal/rocq/ResourceReference.v	(bd_core b =? sn_core s)	(bd_core b =? bd_core b)	^formal_resource_reference$
resource-reference-conditional-within	formal/rocq/ResourceReference.v	Nat.ltb assurance 2 &&	Nat.ltb assurance 1 &&	^formal_resource_reference$
resource-reference-rejected-outside	formal/rocq/ResourceReference.v	Nat.ltb assurance 2 &&	Nat.ltb assurance 3 &&	^formal_resource_reference$
resource-reference-boundary-outside	formal/rocq/ResourceReference.v	forallb (fun kd => Nat.ltb kd 2) kinds	forallb (fun kd => Nat.ltb kd 3) kinds	^formal_resource_reference$
REPLAY
)

# These carry embedded newlines, so they are held separately rather than being
# squeezed onto one line above.
multiline_names=(unending-loop-job-unread forall-recursive-evidence implication-recursive-evidence
                 implication-premise-evidence transport-equality-evidence
                 transport-recursive-evidence conditional-false-arm
                 arithmetic-fact-evidence callee-body-linkage
                 call-precondition-gate conjunction-introduction-right
                 disjunction-right-case conjunction-elimination-evidence
                 receiver-caller-storage post-state-after-returned-call
                 constructor-declaration-order value-init-default-member-initializer
                 refined-object-parameter lambda-parameter-refinement)

multiline_file() {
    case "$1" in
        unending-loop-job-unread) echo "compiler/driver/src/target.cpp" ;;
        callee-body-linkage|call-precondition-gate) echo "compiler/automation/src/composition.cpp" ;;
        receiver-caller-storage) echo "clang/src/body_entry.cpp" ;;
        constructor-declaration-order) echo "clang/src/construction_steps.cpp" ;;
        value-init-default-member-initializer) echo "clang/src/value_initialization.cpp" ;;
        refined-object-parameter) echo "clang/src/body_entry.cpp" ;;
        lambda-parameter-refinement) echo "clang/src/closure_lowering.cpp" ;;
        post-state-after-returned-call) echo "compiler/obligations/src/contracts_conditions.cpp" ;;
        *) echo "kernel/src/check.cpp" ;;
    esac
}

multiline_tests() {
    case "$1" in
        unending-loop-job-unread) echo '^negative_unending_loops$' ;;
        callee-body-linkage) echo '^unit_contracts_test$' ;;
        receiver-caller-storage) echo '^negative_verified_methods$' ;;
        constructor-declaration-order) echo '^e2e_constructors$|^negative_constructors$' ;;
        value-init-default-member-initializer) echo '^negative_member_storage$' ;;
        refined-object-parameter) echo '^negative_refined_objects$' ;;
        lambda-parameter-refinement) echo '^(negative_lambdas|e2e_refinement_flow)$' ;;
        post-state-after-returned-call) echo '^negative_verified_storage$' ;;
        call-precondition-gate) echo '^unit_contracts_test$|^negative_verified_calls$|^negative_verified_paths$' ;;
        *) echo '^kernel_' ;;
    esac
}

# A mutation whose removal leaves externally observable behavior
# indistinguishable: the same refusal, the same termination, no crash, and no
# proof that was not there before.
#
# This is a claim about the program, justified by naming the enforcement that
# still holds the invariant. It is never a way to record that this harness
# cannot observe a difference -- a search that stops terminating, or that
# crashes, has observably different behavior and is killed, not equivalent.
#
# Each entry names the tests that state the invariant directly, so removing
# every enforcement of it is still caught. There is no entry today
# (docs/MUTATION_TESTING.md 5).
equivalent_justification() {
    case "$1" in
        *) return 1 ;;
    esac
}

multiline_before() {
    case "$1" in
        unending-loop-job-unread)
            printf '%s' "if (asked.empty())
        return std::unexpected(\"the Clang driver '\" + clang +
                               \"' could not be asked whether it takes the loops of the program to end\");" ;;
        forall-recursive-evidence)
            printf '%s' '*elimination->evidence,
                                        limits, depth + 1);
            !evidence)' ;;
        implication-recursive-evidence)
            printf '%s' '*application->evidence,
                                        limits, depth + 1);
            !evidence)' ;;
        implication-premise-evidence)
            printf '%s' '*application->premise,
                                       limits, depth + 1);
            !premise)' ;;
        transport-equality-evidence)
            printf '%s' '*transport->equality, limits, depth + 1);
            !checked)' ;;
        transport-recursive-evidence)
            printf '%s' '*transport->evidence, limits, depth + 1);
            !checked)' ;;
        arithmetic-fact-evidence)
            printf '%s' '*fact.evidence, limits, depth + 1);
                !checked)' ;;
        conditional-false-arm)
            printf '%s' 'return check_under(context, locals, assumptions, false_goal, *branch->false_case, limits, depth + 1);' ;;
        callee-body-linkage)
            printf '%s' 'if (!checked) {
            return std::unexpected("callee contract linkage failed:' ;;
        call-precondition-gate)
            printf '%s' 'if (index < stage.prefix && !std::ranges::all_of(' ;;
        conjunction-introduction-right)
            printf '%s' 'return check_under(context, locals, assumptions, *conjunction->right, *introduction->right, limits, depth + 1);' ;;
        disjunction-right-case)
            printf '%s' 'return check_under(context, locals, assumptions, from_right, *cases->right_case, limits, depth + 1);' ;;
        conjunction-elimination-evidence)
            printf '%s' '*taken->conjunction, *taken->evidence, limits, depth + 1);
            !evidence)' ;;
        constructor-declaration-order)
            printf '%s' 'const ConstructionStep& initialization = plan.steps[step];
    if (!initialization.whole.empty())' ;;
        value-init-default-member-initializer)
            printf '%s' 'std::optional<std::int64_t> member_initializer;
        if (next.field.has_value() && has_default_member_initializer(*next.field)) {' ;;
        refined-object-parameter)
            printf '%s' 'if (parameter.type.kind == TypeKind::Value && !source::aliases_storage(parameter.passing)) {
            lowering.register_refined_object(parameters[index], parameter.type);' ;;
        lambda-parameter-refinement)
            printf '%s' 'type.refinements = std::move(*refined);
    }
    Locals inner = locals;' ;;
        receiver-caller-storage)
            printf '%s' '.type = leaf.type,
                                       .external = true,' ;;
        post-state-after-returned-call)
            printf '%s' '        if (auto evaluated = evaluate(result, scope); !evaluated)
            return evaluated;
        std::vector<kernel::Term> arguments;
        for (std::size_t index = 1; index < completed->operands.size(); ++index) {
            if (core_type(completed->operands[index].type) != std::optional{plan_.parameters[index - 1]})
                return fail("post-state parameter type mismatch", location);
            auto value = lower(completed->operands[index], scope);
            if (!value)
                return std::unexpected(value.error());
            arguments.push_back(*value);
        }' ;;
    esac
}

multiline_after() {
    case "$1" in
        unending-loop-job-unread)
            printf '%s' 'if (asked.empty()) return std::nullopt;' ;;
        conditional-false-arm)
            printf '%s' '(void)check_under(context, locals, assumptions, false_goal, *branch->false_case, limits, depth + 1); return {};' ;;
        call-precondition-gate)
            printf '%s' 'if (false && index < stage.prefix && !std::ranges::all_of(' ;;
        callee-body-linkage)
            printf '%s' 'if (false && !checked) {
            return std::unexpected("callee contract linkage failed:' ;;
        forall-recursive-evidence)
            printf '%s' '*elimination->evidence,
                                        limits, depth + 1);
            false && !evidence)' ;;
        implication-recursive-evidence)
            printf '%s' '*application->evidence,
                                        limits, depth + 1);
            false && !evidence)' ;;
        implication-premise-evidence)
            printf '%s' '*application->premise,
                                       limits, depth + 1);
            false && !premise)' ;;
        transport-equality-evidence)
            printf '%s' '*transport->equality, limits, depth + 1);
            false && !checked)' ;;
        transport-recursive-evidence)
            printf '%s' '*transport->evidence, limits, depth + 1);
            false && !checked)' ;;
        arithmetic-fact-evidence)
            printf '%s' '*fact.evidence, limits, depth + 1);
                false && !checked)' ;;
        conjunction-introduction-right)
            printf '%s' '(void)check_under(context, locals, assumptions, *conjunction->right, *introduction->right, limits, depth + 1); return {};' ;;
        disjunction-right-case)
            printf '%s' '(void)check_under(context, locals, assumptions, from_right, *cases->right_case, limits, depth + 1); return {};' ;;
        conjunction-elimination-evidence)
            printf '%s' '*taken->conjunction, *taken->evidence, limits, depth + 1);
            false && !evidence)' ;;
        constructor-declaration-order)
            printf '%s' 'const ConstructionStep& initialization = plan.steps[plan.steps.size() - 1 - step];
    if (!initialization.whole.empty())' ;;
        value-init-default-member-initializer)
            printf '%s' 'std::optional<std::int64_t> member_initializer;
        if (next.field.has_value() && (false && has_default_member_initializer(*next.field))) {' ;;
        refined-object-parameter)
            printf '%s' 'if (parameter.type.kind == TypeKind::Value && !source::aliases_storage(parameter.passing)) {
            lowering.register_refined_object(parameters[index], Type{});' ;;
        lambda-parameter-refinement)
            printf '%s' '(void)refined;
    }
    Locals inner = locals;' ;;
        receiver-caller-storage)
            printf '%s' '.type = leaf.type,
                                       .external = false,' ;;
        post-state-after-returned-call)
            printf '%s' '        std::vector<kernel::Term> arguments;
        for (std::size_t index = 1; index < completed->operands.size(); ++index) {
            if (core_type(completed->operands[index].type) != std::optional{plan_.parameters[index - 1]})
                return fail("post-state parameter type mismatch", location);
            auto value = lower(completed->operands[index], scope);
            if (!value)
                return std::unexpected(value.error());
            arguments.push_back(*value);
        }
        if (auto evaluated = evaluate(result, scope); !evaluated)
            return evaluated;' ;;
    esac
}

only=()
jobs=4
# A hard backstop only. The in-process transition budget is what should stop a
# search that cannot make progress, and it reports an ordinary failure when it
# does. This exists so a path nothing budgets still ends the run on CI instead
# of hanging it, and so such a path is visible as 'killed (nontermination)'
# rather than passing silently.
ctest_timeout=120
list_only=0
check_only=0
replay=OFF
proof_system=0
reuse=""
while [ $# -gt 0 ]; do
    case "$1" in
        --only) only+=("$2"); shift 2 ;;
        --jobs) jobs="$2"; shift 2 ;;
        --list) list_only=1; shift ;;
        --check-anchors) check_only=1; shift ;;
        --coq-replay) replay=ON; shift ;;
        --proof-system) proof_system=1; shift ;;
        --reuse) reuse="$2"; shift 2 ;;
        *) echo "unknown argument: $1" >&2; exit 2 ;;
    esac
done

if [ "$replay" = ON ]; then
    mutations="$replay_mutations"
elif [ "$check_only" -eq 1 ]; then
    mutations="$mutations
$replay_mutations"
fi

all_names() {
    printf '%s\n' "$mutations" | cut -f1
    if [ "$replay" = OFF ]; then printf '%s\n' "${multiline_names[@]}"; fi
}

if [ "$proof_system" -eq 1 ]; then
    if [ "$replay" = ON ] || [ ${#only[@]} -ne 0 ]; then
        echo "--proof-system cannot be combined with --only or --coq-replay" >&2
        exit 2
    fi
    while IFS= read -r entry; do
        [ -n "$entry" ] && only+=("$entry")
    done < <(printf '%s\n' "$mutations" | awk -F'\t' '$2 ~ /^kernel\// {print $1}')
    for entry in "${multiline_names[@]}"; do
        case "$(multiline_file "$entry")" in kernel/*) only+=("$entry") ;; esac
    done
    [ ${#only[@]} -gt 0 ] || exit 2
    if [ "$list_only" -eq 1 ]; then
        printf '%s\n' "${only[@]}"
        exit 0
    fi
fi

if [ "$list_only" -eq 1 ]; then
    all_names
    exit 0
fi

# Validated here rather than inside the command substitution that collects the
# names, where a failure would exit only the subshell and be lost.
known=$(all_names)
if [ "$replay" = ON ] && [ ${#only[@]} -eq 0 ]; then
    while IFS= read -r name; do only+=("$name"); done <<< "$known"
fi
for name in ${only+"${only[@]}"}; do
    if ! grep -qx -- "$name" <<< "$known"; then
        echo "no such mutation: $name" >&2
        exit 2
    fi
done

selected() {
    if [ ${#only[@]} -eq 0 ]; then
        printf '%s\n' "$known"
        return
    fi
    printf '%s\n' "${only[@]}"
}

field() {
    printf '%s\n' "$mutations" | awk -F'\t' -v n="$1" -v f="$2" '$1 == n { print $f }'
}

spec_file() {
    if grep -q . <<< "$(field "$1" 2)"; then field "$1" 2; else multiline_file "$1"; fi
}

spec_tests() {
    if grep -q . <<< "$(field "$1" 5)"; then field "$1" 5; else multiline_tests "$1"; fi
}

spec_before() {
    if grep -q . <<< "$(field "$1" 3)"; then field "$1" 3; else multiline_before "$1"; fi
}

spec_after() {
    if grep -q . <<< "$(field "$1" 4)"; then field "$1" 4; else multiline_after "$1"; fi
}

# Substitutes the single occurrence of "$2" with "$3" in the file "$1", writing
# the result to stdout. Both strings are taken literally: \Q..\E keeps every
# character of an anchor (which is C++, full of regex metacharacters) from being
# read as a pattern. -0777 reads the whole file, so an anchor may span lines.
substitute() {
    BEFORE="$2" AFTER="$3" perl -0777 -pe '
        BEGIN { $b = $ENV{BEFORE}; $a = $ENV{AFTER} }
        $n = ($_ =~ s/\Q$b\E/$a/);
        END { exit($n == 1 ? 0 : 1) }
    ' "$1"
}

# Counts occurrences of "$2" in the file "$1" as a literal string.
occurrences() {
    BEFORE="$2" perl -0777 -ne '
        BEGIN { $b = $ENV{BEFORE} }
        my $n = () = /\Q$b\E/g;
        print "$n\n";
    ' "$1"
}

names=$(selected)
# A request for only derived-definition entries needs no front end or
# solver executables. Use the same scoped rebuild and control as the
# full kernel run, preserving the exact CTest selections.
if [ "$replay" = OFF ] && [ ${#only[@]} -gt 0 ] && [ "$proof_system" -eq 0 ]; then
    proof_system=1
    while IFS= read -r entry; do
        case "$(spec_file "$entry")" in kernel/derived/*) ;; *) proof_system=0; break ;; esac
    done <<< "$names"
fi

# An entry that misses a tab takes the tests it names for a part of its
# replacement and names none, while its anchor still matches.
malformed=$(awk -F'\t' '
    NR == FNR { chosen[$0]; next }
    $0 == "" || !($1 in chosen) { next }
    NF != 5 { printf " %s(%d fields)", $1, NF; next }
    { for (i = 1; i <= NF; ++i) if ($i == "") { printf " %s(field %d empty)", $1, i; break } }
' <(printf '%s\n' "$names") <(printf '%s\n' "$mutations"))

if [ -n "$malformed" ]; then
    echo "Mutation entries are five fields separated by tabs, none of them empty:$malformed" >&2
    exit 1
fi

# An anchor is an exact source string, so ordinary reformatting of the code it
# names silently stops that check from being tested. Saying so here costs a file
# read; finding out inside the loop costs a build and a test run.
stale=""
while IFS= read -r name; do
    [ -n "$name" ] || continue
    file=$(spec_file "$name")
    if [ ! -f "$file" ]; then
        stale="$stale $name(no $file)"
        continue
    fi
    count=$(occurrences "$file" "$(spec_before "$name")")
    if [ "$count" != "1" ]; then
        stale="$stale $name($count matches)"
    fi
done <<< "$names"

if [ -n "$stale" ]; then
    echo "Mutation anchors no longer match the source, so these checks are untested:$stale" >&2
    exit 1
fi

if [ "$check_only" -eq 1 ]; then
    echo "every mutation anchor occurs exactly once: $(grep -c . <<< "$names") entries"
    exit 0
fi

artifacts="$root/build/mutations"
mkdir -p "$artifacts"
if [ -n "$reuse" ]; then
    run=$(cd "$reuse" && pwd)
    if [ ! -d "$run/source" ] || [ ! -d "$run/build" ]; then
        echo "$reuse is not a mutation run directory" >&2
        exit 2
    fi
else
    run=$(mktemp -d "$artifacts/run-XXXXXX")
fi
source_copy="$run/source"
build="$run/build"

echo "Mutation artifacts: $run"

# The copy leaves the checkout untouched. find prunes what builds and tools
# write, matching each name at any depth, and tar carries everything else with
# its mode, times and links. Both are on every POSIX host; rsync, which this
# once used, is not, and the Linux CI image does not install it. The pax format
# keeps each time to the nanosecond, so a copied file's time equals the
# checkout's and a reused build rebuilds only what changed.
mkdir -p "$source_copy"
copied() {
    find . \( -name .git -o -name build -o \( -type d -name 'build-*' \) -o -name tmp \
        -o -name .code-review-graph -o -name .claude -o -name .codex \) -prune \
        -o ! -name . "$@"
}
# tar restores the checkout's times, which can be older than an object the
# reused build made from the copy's earlier content, such as a mutation an
# interrupted run left applied. Every file whose content changes is touched
# after the copy, so the build cannot keep that object. So is every file whose
# time differs from the checkout's although its content does not: a run
# interrupted after restoring a mutated file leaves the original content with
# the restore's time, and the object built from the mutation in between is
# older than that time but newer than the checkout's.
changed="$run/changed-files"
: > "$changed"
if [ -n "$reuse" ]; then
    (cd "$root" && copied -type f -print0) | while IFS= read -r -d '' file; do
        if ! cmp -s "$root/$file" "$source_copy/$file" ||
            [ "$root/$file" -nt "$source_copy/$file" ] || [ "$source_copy/$file" -nt "$root/$file" ]; then
            printf '%s\0' "$file" >> "$changed"
        fi
    done
fi
(cd "$root" && copied -print0 | tar --null --no-recursion -T - --format=pax -cf -) |
    (cd "$source_copy" && tar -xf -)
if [ -s "$changed" ]; then
    (cd "$source_copy" && xargs -0 touch < "$changed")
fi
if [ -n "$reuse" ]; then
    stale_files=$(LC_ALL=C comm -13 <(cd "$root" && copied -print | LC_ALL=C sort) \
                           <(cd "$source_copy" && copied -print | LC_ALL=C sort))
    if [ -n "$stale_files" ]; then
        echo "The reused copy holds files the checkout does not:" >&2
        echo "$stale_files" >&2
        exit 2
    fi
fi

# The copy is not a Git checkout. Under the checkout's build directory Git
# would otherwise find the checkout's repository above it, and a commit made
# there during the run would change the source identity the copy's build and
# tests read (integration_release_metadata).
export GIT_CEILING_DIRECTORIES="$run"

# A green control run establishes that a later test failure was introduced by
# the mutation rather than being there all along. An LLVM_ROOT the caller
# names is the LLVM it builds against, as the ci-* presets read it.
#
# The copy is compiled as RelWithDebInfo is, at -O2 with NDEBUG, without the
# debug information: no test reads it, and writing it is over a third of the
# time to compile a large translation unit and most of the time to link each
# of the dozens of executables a one-file change relinks. Every entry rebuilds,
# so that is most of what a run spends.
cmake -S "$source_copy" -B "$build" -G Ninja -DCMAKE_BUILD_TYPE=RelWithDebInfo \
      "-DCPPL_BUILD_COQ_REPLAY=$replay" \
      "-DCMAKE_CXX_FLAGS_RELWITHDEBINFO=-O2 -DNDEBUG" \
      -DCPPL_WARNINGS_AS_ERRORS=ON ${LLVM_ROOT:+"-DLibClang_ROOT=$LLVM_ROOT"} > "$run/configure.log" 2>&1 ||
    { echo "Control configure failed; see $run/configure.log" >&2; exit 1; }
# Rebuild every executable selected by CTest. A new suite must declare
# its build target here before it can count towards kernel coverage.
build_proof_targets() {
    local expression=$1 test_name
    local targets=()
    local listing
    listing=$(ctest --test-dir "$build" -N -R "$expression") || return 1
    while IFS= read -r test_name; do
        case "$test_name" in
            # CMake-only history regression. Keep it in the CTest selection
            # and build the executable whose performance it records.
            kernel_proof_history) targets+=(kernel_model_oracle_test) ;;
            kernel_*|unit_*) targets+=("$test_name") ;;
            negative_signed_arithmetic) targets+=(cppl) ;;
            *) echo "Unknown kernel mutation test $test_name" >&2; return 1 ;;
        esac
    done < <(sed -n 's/^ *Test *#[0-9][0-9]*: //p' <<< "$listing")
    [ ${#targets[@]} -gt 0 ] || return 1
    cmake --build "$build" -j "$jobs" --target "${targets[@]}"
}
proof_tests=""
if [ "$proof_system" -eq 1 ]; then
    proof_tests=$(while IFS= read -r entry; do spec_tests "$entry"; done <<< "$names" | sort -u | paste -sd '|' -)
fi
build_mutation() {
    if [ "$proof_system" -eq 1 ]; then
        build_proof_targets "${1:-$proof_tests}"
        return
    fi
    if [ "$replay" = ON ]; then
        case "${2:-}" in
            # Read by the reference resource checker alone, which the build
            # of every test below makes again from the model of the control.
            formal/rocq/ResourceReference.v) ;;
            formal/rocq/*.v|tools/formal/*.ml)
                cmake --build "$build" -j "$jobs" --target coq-replay-native || return 1
                sh "$source_copy/tests/formal/replay-mutant.sh" "$build"
                return ;;
        esac
        cmake --build "$build" -j "$jobs" --target coq-replay-tests
    else
        cmake --build "$build" -j "$jobs"
    fi
}
build_mutation > "$run/build.log" 2>&1 ||
    { echo "Control build failed; see $run/build.log" >&2; exit 1; }

if command -v sha256sum > /dev/null 2>&1; then
    hasher=(sha256sum)
else
    hasher=(shasum -a 256)
fi

# Each file of a list, one path a line, that exists, by the digest of its
# content: a size and a time could stay the same across a change.
described() {
    local path
    while IFS= read -r path; do
        if [ -e "$path" ]; then
            "${hasher[@]}" "$path" || return 1
        fi
    done
}

# Every file under a directory, by the digest of its content.
described_tree() {
    (cd "$1" && find -L . -type f -print0 | LC_ALL=C sort -z | xargs -0 "${hasher[@]}")
}

# Clang annotates framework search roots in its verbose include list.
# Record the search order and kind as printed, then hash the actual tree.
# An ambiguous literal directory name cannot authorize control reuse.
described_include() {
    local directory="$1" suffix=' (framework directory)'
    printf 'include %s\n' "$directory" || return 1
    if [[ $directory == *"$suffix" ]]; then
        [ ! -e "$directory" ] || return 1
        directory=${directory%"$suffix"}
    fi
    described_tree "$directory"
}

# The programs the test scripts run through PATH, each by where it is found and
# the digest of its content, and a tool not found by its absence.
test_tools() {
    local tool path
    for tool in bash sh sed awk grep diff cmp find sort xargs mktemp cat head tail tr cut wc env perl \
        timeout tee od printf ls cp mv mkdir touch dirname basename realpath readlink nm objdump; do
        if path=$(command -v "$tool" 2>/dev/null) && [ -f "$path" ]; then
            printf '%s ' "$tool"
            "${hasher[@]}" "$path" || return 1
        else
            printf '%s absent\n' "$tool"
        fi
    done
}

# Everything the control run's outcome depends on, written out to be digested:
# every file of the copy; every file the build wrote under bin/ and lib/, the
# binaries themselves, so none of them can be stale; the build's
# configuration; the programs it found outside the tree, the headers its Clang
# reads, the libraries the compiler loads; the tools running the experiment and
# the environment the tests see. Fails when any of it cannot be read. It is
# called where its status is tested, which turns errexit off inside it, so each
# step returns its own failure.
control_inputs() {
    local clang
    # A derived-only build omits the compiler. Always repeat its small
    # control instead of fingerprinting a missing or stale executable.
    if [ "$proof_system" -eq 1 ] && [ "$proof_tests" = '^kernel_definitions_test$' ]; then
        return 1
    fi
    (cd "$source_copy" && find . -type f -print0 | LC_ALL=C sort -z | xargs -0 "${hasher[@]}") || return 1
    (cd "$build" && find bin lib -type f -print0 | LC_ALL=C sort -z | xargs -0 "${hasher[@]}") || return 1
    cat "$build/CMakeCache.txt" || return 1
    sed -n 's/^[A-Za-z_][^:]*:FILEPATH=\(\/.*\)$/\1/p' "$build/CMakeCache.txt" | LC_ALL=C sort -u | described ||
        return 1
    clang=$(sed -n 's/^CPPL_DEFAULT_CLANG:FILEPATH=//p' "$build/CMakeCache.txt")
    [ -x "$clang" ] || return 1
    "$clang" -E -x c++ -v - < /dev/null 2>&1 > /dev/null |
        sed -n '/^#include <\.\.\.> search starts here:$/,/^End of search list\.$/s/^ \(\/.*\)$/\1/p' |
        while IFS= read -r directory; do
            described_include "$directory" || exit 1
        done || return 1
    if command -v ldd > /dev/null 2>&1; then
        ldd "$build/bin/cppl" | awk '{ for (i = 1; i <= NF; ++i) if ($i ~ /^\//) print $i }'
    else
        otool -L "$build/bin/cppl" | awk 'NR > 1 && $1 ~ /^\// { print $1 }'
    fi | LC_ALL=C sort -u | described || return 1
    command -v cmake ctest ninja || return 1
    command -v cmake ctest ninja | described || return 1
    cmake --version || return 1
    test_tools || return 1
    env | grep -E '^(PATH|LD_LIBRARY_PATH|DYLD_[A-Z_]*|LANG|LC_[A-Z]*|TZ|TMPDIR|HOME|CC|CXX|LLVM_ROOT|CPPL_[A-Z_]*)=' |
        LC_ALL=C sort
}

# A mutation is judged only by the tests its entry names, so a selection needs
# those green before it and no others: its control runs them alone, and the
# whole suite is the control of a run of every entry. Each entry's expression
# selects its tests here as it does when the entry runs, and the control runs
# their union by number: one expression joining them all would exceed the
# groups a CTest expression may hold.
scope=""
if [ ${#only[@]} -gt 0 ]; then
    scope=$(while IFS= read -r name; do
                [ -n "$name" ] || continue
                spec_tests "$name"
            done <<< "$names" | LC_ALL=C sort -u |
                while IFS= read -r expression; do
                    ctest --test-dir "$build" -N -R "$expression" < /dev/null |
                        sed -n 's/^ *Test *#\([0-9][0-9]*\): .*/\1/p'
                done | sort -n -u | paste -s -d, -)
    if [ -z "$scope" ]; then
        echo "The selected entries name no test of this build" >&2
        exit 1
    fi
fi

# The control run is the same experiment whenever its inputs are. A reused copy
# whose inputs are byte for byte those of a green control run, recorded by
# their digest, does not repeat it. Any difference at all, or any input that
# cannot be read, runs it again; it is recorded only once it is green. The
# tests it ran are part of what is recorded: a selection's green control never
# stands in for the whole suite, while the whole suite's covers any selection.
passed="$run/control.passed"
fingerprint=""
whole=""
if inputs=$(control_inputs); then
    whole=$(printf '%s\n' "$inputs" | "${hasher[@]}" | cut -d' ' -f1)
    fingerprint="$whole"
    if [ -n "$scope" ]; then
        fingerprint=$(printf '%s\n%s\n' "$inputs" "$scope" | "${hasher[@]}" | cut -d' ' -f1)
    fi
fi
unset inputs
recorded=""
if [ -f "$passed" ]; then
    recorded=$(cat "$passed")
fi
if [ -n "$fingerprint" ] && { [ "$recorded" = "$fingerprint" ] || [ "$recorded" = "$whole" ]; }; then
    echo "Control run not repeated: its inputs are those of the green run recorded in $passed"
else
    rm -f "$passed"
    if [ -n "$scope" ]; then
        echo "Control run: the tests of the selected entries only"
        ctest --test-dir "$build" --output-on-failure --no-tests=error -j "$jobs" -I "0,0,0,$scope" \
              > "$run/baseline.log" 2>&1 ||
            { echo "Control baseline failed; see $run/baseline.log" >&2; exit 1; }
    else
        ctest --test-dir "$build" --output-on-failure -j "$jobs" > "$run/baseline.log" 2>&1 ||
            { echo "Control baseline failed; see $run/baseline.log" >&2; exit 1; }
    fi
    if [ -n "$fingerprint" ]; then
        printf '%s\n' "$fingerprint" > "$passed"
    fi
fi

caught=0
total=0
survivors=""
equivalents=""
while IFS= read -r name <&3; do
    [ -n "$name" ] || continue
    total=$((total + 1))
    file=$(spec_file "$name")
    target="$source_copy/$file"
    log_dir="$run/$name"
    mkdir -p "$log_dir"
    cp "$target" "$log_dir/original"

    substitute "$target" "$(spec_before "$name")" "$(spec_after "$name")" > "$log_dir/mutated"
    diff -u "$log_dir/original" "$log_dir/mutated" > "$log_dir/mutation.diff" || true
    cp "$log_dir/mutated" "$target"

    # stdin is redirected away from these because the loop reads the remaining
    # mutation names from it, and a child that consumes it ends the run early.
    outcome="unknown"
    if ! build_mutation "$(spec_tests "$name")" "$file" > "$log_dir/build.log" 2>&1 < /dev/null; then
        outcome="build-error"
    else
        status=0
        ctest --test-dir "$build" --output-on-failure --timeout "$ctest_timeout" \
              -R "$(spec_tests "$name")" > "$log_dir/tests.log" 2>&1 < /dev/null || status=$?
        justification=""
        # CTest uses 8 for ordinary test failures. An empty selection tests
        # nothing, so it is an error in the experiment rather than a result.
        if grep -qE '\*\*\*(Timeout|Exception)' "$log_dir/tests.log"; then
            # Turning a terminating program into one that does not terminate,
            # or into one that crashes, is a change in required behavior. It
            # kills the mutation. The in-process budget should reach this first
            # and report an ordinary failure; arriving here instead means some
            # path is still unbudgeted, which is worth seeing rather than
            # hiding.
            outcome="killed (nontermination)"
        elif [ "$status" -eq 0 ] && ! grep -q "No tests were found" "$log_dir/tests.log"; then
            # Passing under mutation is only acceptable where the mutated
            # program's required behavior is genuinely indistinguishable, and
            # the justification has to name what still enforces the invariant.
            if justification=$(equivalent_justification "$name"); then
                outcome="equivalent"
            else
                outcome="survived"
            fi
        elif [ "$status" -eq 8 ] && grep -q '\*\*\*Failed' "$log_dir/tests.log" &&
             ! grep -q '\*\*\*Not Run' "$log_dir/tests.log"; then
            outcome="caught"
        else
            outcome="test-error"
        fi
    fi

    cp "$log_dir/original" "$target"
    # Never carry a focused extraction into a normal build, even if a
    # failed mutant left one checker behind or timestamps are coarse.
    if [ "$replay" = ON ]; then
        case "$file" in
            formal/rocq/*.v|tools/formal/*.ml)
                rm -f "$build/bin/cppl-coq-checker" "$build/bin/cppl-refinement-checker" \
                    "$build/bin/cppl-resource-checker" ;;
            resource/reference/*)
                rm -f "$build/bin/cppl-resource-checker" ;;
        esac
    fi
    case "$outcome" in
        caught|killed*)
            caught=$((caught + 1))
            echo "$name: $outcome" ;;
        equivalent)
            equivalents="$equivalents $name"
            echo "$name: equivalent -- $justification" ;;
        *)
            survivors="$survivors $name($outcome)"
            echo "$name: $outcome" ;;
    esac
done 3<<< "$names"

# Leaves no runnable mutated compiler behind.
build_mutation > "$run/restored-build.log" 2>&1 ||
    { echo "Restoring the unmutated build failed; see $run/restored-build.log" >&2; exit 1; }

echo "$caught/$total mutations caught"
if [ "$proof_system" -eq 1 ] && [ "$caught" -ne "$total" ]; then
    echo "Uncaught kernel mutations:$survivors$equivalents" >&2
    exit 1
fi
if [ -n "$equivalents" ]; then
    echo "equivalent (justified at equivalent_justification):$equivalents"
fi
if [ -n "$survivors" ]; then
    # Every mutation ends in exactly one of: caught, killed (nontermination), or
    # equivalent. A survivor is none of those, and means some rule of the proof
    # system is going untested.
    echo "not caught:$survivors" >&2
    exit 1
fi
