// Elaborating the statements of a verified body into VIR.

#include "cppl/clang/ast.hpp"
#include "cppl/decomposition/decomposition.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/elaboration/index_references.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "elaborate_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::elaboration {

namespace detail::elaborator {

// Resolves a proof body into typed steps.
//
// A step's reference names a proof-level entity: a proof this translation unit
// declares, a law it declares, or a premise an earlier `assume` in this same
// body bound. All are C++L bindings, resolved here and nowhere else. The
// terms a step is
// instantiated at, and the proposition an `assume` names, are ordinary C++ and
// are read back from the functions the projector emitted for them, so Clang
// alone decides what each one denotes.
std::optional<std::vector<vir::ProofStep>> convert_statements(
    const Request& request, const frontend::ProofDeclaration& declaration, const frontend::ProofFunction& projected,
    const NamedLaws& laws, const std::vector<vir::Parameter>& parameters, std::uint32_t& next_expression_id,
    diagnostics::Engine& engine, std::vector<SubjectStates>* subject_states, std::vector<ResolvedName>* names) {
    const std::size_t parameter_count = parameters.size();
    std::vector<std::string> value_names;
    value_names.reserve(parameters.size());
    for (const auto& parameter : parameters)
        value_names.push_back(parameter.name);
    std::vector<std::string> assumed;
    // Where each name `assume` bound is written, beside it, for editors.
    std::vector<source::SourceLocation> assumed_at;
    const auto note_resolution = [names](ResolvedName::Kind kind, const frontend::ProofStatement& statement,
                                         const source::SourceLocation& declaration) {
        if (names != nullptr && statement.reference_location.is_valid()) {
            names->push_back(ResolvedName{kind, statement.reference, statement.reference_location, declaration});
        }
    };
    // What each name in `assumed` states, and where it was bound: the subjects
    // of the zero arms of an induction enclosing it, which decide the binders
    // its proposition is stated for, and how many inductions enclosed it
    // (SPEC.md 21.4).
    struct Assumed {
        vir::Expr proposition;
        std::vector<std::uint32_t> zero_subjects;
        std::size_t inductions = 0;
    };
    std::vector<Assumed> assumed_statements;
    const auto quantified_types = [](const vir::Expr& proposition) {
        std::vector<vir::Type> types;
        const vir::Expr* inner = &proposition;
        // Keep the source type of each argument even when the universal
        // follows a premise. A shared integer layout does not identify an enum.
        while (true) {
            if (const auto* implication = std::get_if<vir::Implication>(&inner->node);
                implication && implication->operands.size() == 2) {
                inner = &implication->operands[1];
                continue;
            }
            const auto* quantified = std::get_if<vir::Universal>(&inner->node);
            if (!quantified)
                break;
            types.insert(types.end(), quantified->binders.begin(), quantified->binders.end());
            if (quantified->body.size() != 1)
                break;
            inner = &quantified->body[0];
        }
        return types;
    };
    std::size_t next_argument = 0;
    std::size_t next_assumption = 0;
    std::size_t next_case = 0;
    // A residual binder is an alias for the subject's underlying value. Probe
    // parameters give it C++ lookup/type checking; this map removes those
    // analysis-only parameters before formal lowering, including under binders.
    //
    // Aliases are kept as they were resolved, with every position counted as
    // though no induction had consumed a parameter; `relevel` below restates a
    // converted expression for the binders that stand where it is written, once,
    // after its aliases are in place.
    std::vector<vir::Expr> aliases;

    // The induction statements whose arms enclose the statement being converted,
    // outermost first (SPEC.md 21.4). An arm states its goal without the
    // subject's quantifier: in the zero arm it is gone and the parameters after
    // it move in by one, and in the successor arm the predecessor stands where
    // the subject stood. The subject itself is out of scope in both, so a
    // statement naming it is refused rather than read as zero, as the
    // predecessor, or as a parameter that has moved into its place.
    struct InductionFrame {
        std::uint32_t subject = 0;
        std::string name;
        bool zero = false;
        // How many aliases stood where the induction was written. Each states
        // the subject's position as the subject; the predecessor and every
        // alias a successor arm adds after it state it as the predecessor.
        std::size_t enclosing = 0;
        bool successor_binds(std::size_t alias) const {
            return !zero && alias == enclosing;
        }
    };
    std::vector<InductionFrame> inductions;
    // The subjects of the inductions from the `from`th on, or of the zero
    // arms among them only.
    const auto subjects = [&](std::size_t from, bool zero_only) {
        std::vector<std::uint32_t> found;
        for (std::size_t frame = from; frame < inductions.size(); ++frame)
            if (inductions[frame].zero || !zero_only)
                found.push_back(inductions[frame].subject);
        return found;
    };
    std::optional<std::string> out_of_scope;
    bool invalid_index = false;
    const auto alias_at = [&](std::uint32_t& position) -> const vir::Expr* {
        if (position >= parameter_count) {
            const auto index = position - parameter_count;
            if (index < aliases.size()) {
                for (const InductionFrame& frame : inductions) {
                    if (index < frame.enclosing && mentions_position(aliases[index], frame.subject))
                        out_of_scope = frame.name;
                }
                return &aliases[index];
            }
            position -= static_cast<std::uint32_t>(aliases.size());
        } else if (const auto frame = std::ranges::find(inductions, position, &InductionFrame::subject);
                   frame != inductions.end()) {
            out_of_scope = frame->name;
        }
        return nullptr;
    };
    const auto remap = [&](auto&& self, vir::Expr& expression) -> void {
        // A successor's predecessor aliases the subject's former slot.
        // A projected value has no slot. Never reinterpret its alias
        // number as the position of an unrelated quantifier.
        if (!visit_index_references(expression, [&](std::uint32_t& position, std::size_t) {
                if (const auto* alias = alias_at(position)) {
                    const auto* ref = std::get_if<vir::ParameterRef>(&alias->node);
                    if (!ref)
                        return false;
                    position = ref->parameter;
                }
                return true;
            })) {
            invalid_index = true;
            return;
        }
        if (auto* parameter = std::get_if<vir::ParameterRef>(&expression.node)) {
            if (const auto* alias = alias_at(parameter->parameter))
                expression = *alias;
            return;
        }
        std::visit(
            [&](auto& node) {
                if constexpr (requires { node.operands; }) {
                    for (auto& child : node.operands)
                        self(self, child);
                } else if constexpr (requires { node.arguments; }) {
                    for (auto& child : node.arguments)
                        self(self, child);
                } else if constexpr (requires { node.body; }) {
                    for (auto& child : node.body)
                        self(self, child);
                }
            },
            expression.node);
    };
    // Each zero arm enclosing the expression removed one quantifier, so every
    // position after its subject moves in by one. A reference to the subject of
    // a zero arm has no position left to denote.
    const auto relevel = [&](auto&& self, vir::Expr& expression) -> void {
        const auto shift = [&](std::uint32_t& position, std::size_t) {
            std::uint32_t consumed = 0;
            for (const InductionFrame& frame : inductions) {
                if (!frame.zero)
                    continue;
                if (position == frame.subject)
                    out_of_scope = frame.name;
                if (position > frame.subject)
                    ++consumed;
            }
            position -= consumed;
            return true;
        };
        if (!visit_index_references(expression, shift)) {
            invalid_index = true;
            return;
        }
        if (auto* parameter = std::get_if<vir::ParameterRef>(&expression.node)) {
            shift(parameter->parameter, 0);
            return;
        }
        std::visit(
            [&](auto& node) {
                if constexpr (requires { node.operands; }) {
                    for (auto& child : node.operands)
                        self(self, child);
                } else if constexpr (requires { node.arguments; }) {
                    for (auto& child : node.arguments)
                        self(self, child);
                } else if constexpr (requires { node.body; }) {
                    for (auto& child : node.body)
                        self(self, child);
                }
            },
            expression.node);
    };
    // `restated` is false only for a case subject, whose resolved form the
    // provider decomposes into aliases; those stay as resolved, and the subject
    // is restated for the step separately.
    const auto convert_probe = [&](const std::vector<std::string>& names, std::size_t& next,
                                   const source::SourceLocation& location,
                                   bool restated = true) -> std::optional<vir::Expr> {
        if (next >= names.size())
            return std::nullopt;
        auto expression = convert_projected(request, names[next++], location, next_expression_id,
                                            "statement of proof '" + declaration.name + "'", engine);
        if (!expression)
            return expression;
        if (refuse_value_function(*expression, location, "a statement of proof '" + declaration.name + "'", engine))
            return std::nullopt;
        out_of_scope.reset();
        remap(remap, *expression);
        if (restated)
            relevel(relevel, *expression);
        if (invalid_index) {
            report(engine, diagnostics::Category::UnsupportedSemantics, location,
                   "the collection index in proof '" + declaration.name +
                       "' has no stable position in this arm (SPEC.md DEP-009, INDUCT-005)");
            return std::nullopt;
        }
        if (out_of_scope.has_value()) {
            report(engine, diagnostics::Category::Elaboration, location,
                   "'" + *out_of_scope + "' is not in scope inside the arms of its own induction",
                   "the zero arm proves the claim at 0 and the successor arm at the predecessor plus one; name the "
                   "predecessor the successor arm binds (SPEC.md 21.4)");
            return std::nullopt;
        }
        return expression;
    };
    const auto restate = [&](vir::Expr expression) {
        out_of_scope.reset();
        relevel(relevel, expression);
        return expression;
    };
    // The evidence a statement names and the terms it is instantiated at: a
    // premise bound in this body, a law or a proof declaration.
    const auto resolve = [&](const frontend::ProofStatement& statement)
        -> std::optional<std::pair<vir::Reference, std::vector<vir::Expr>>> {
        // A premise bound in this body is the more local binding, so it is
        // looked for first, and the innermost one of its name wins.
        std::optional<vir::Reference> evidence;
        std::vector<vir::Type> expected_arguments;
        // The places of the object a proof declared in a class is stated of.
        // Another proof or law of that class is named of the same object, so
        // they are its first arguments, written by no one (SPEC.md LAW-006).
        std::vector<vir::Expr> object;
        const auto supply_object = [&](const frontend::ClassScope& owner, const std::string& kind) {
            const clangbridge::Function* receiver =
                declaration.owner.has_value() && declaration.owner->body == owner.body
                    ? find_projected(request.unit, projected.object_probe, declaration.keyword_location)
                    : nullptr;
            if (receiver == nullptr || receiver->parameters.size() > parameter_count) {
                report(engine, diagnostics::Category::Elaboration, statement.location,
                       kind + " '" + statement.reference + "' is stated of an object of class '" + owner.name +
                           "', and proof '" + declaration.name + "' is not",
                       "a " + kind +
                           " of a class is named by the proofs declared in that class, of the object they are "
                           "stated of (SPEC.md LAW-006)");
                return false;
            }
            for (std::uint32_t place = 0; place < receiver->parameters.size(); ++place) {
                vir::Expr member;
                member.id = vir::ExprId{next_expression_id++};
                member.type = parameters[place].type.erased();
                member.provenance.range.begin = statement.location;
                member.node = vir::ParameterRef{place, parameters[place].name};
                object.push_back(std::move(member));
            }
            out_of_scope.reset();
            for (vir::Expr& member : object) {
                remap(remap, member);
                relevel(relevel, member);
            }
            if (out_of_scope.has_value()) {
                report(engine, diagnostics::Category::Elaboration, statement.location,
                       "'" + *out_of_scope + "' is not in scope inside the arms of its own induction, and " + kind +
                           " '" + statement.reference + "' is stated of the object holding it",
                       "state it for every value of the member (SPEC.md 21.4)");
                return false;
            }
            return true;
        };
        for (std::size_t position = assumed.size(); position > 0; --position) {
            if (statement.evidence_scope.empty() && assumed[position - 1] == statement.reference) {
                expected_arguments = quantified_types(assumed_statements[position - 1].proposition);
                evidence =
                    vir::Reference{vir::HypothesisRef{static_cast<std::uint32_t>(position - 1)}, statement.reference};
                note_resolution(ResolvedName::Kind::Assumption, statement, assumed_at[position - 1]);
                break;
            }
        }

        // A name that could mean more than one thing is refused, never resolved
        // by preference, so which assumption a proof rests on is never a guess
        // (SPEC.md TRUSTED-009).
        const auto ambiguous = [&](const std::string& among) {
            report(engine, diagnostics::Category::Elaboration, statement.location,
                   "'" + statement.reference + "' names more than one " + among,
                   "rename one of them, so that the evidence a statement names is never chosen by "
                   "preference");
        };
        const auto name_law = [&](const vir::Law& law, ResolvedName::Kind kind) {
            const auto written =
                std::ranges::find_if(request.syntax.laws, [&law](const frontend::LawDeclaration& candidate) {
                    return candidate.range == law.range;
                });
            if (written != request.syntax.laws.end()) {
                note_resolution(kind, statement, written->name_location);
            }
            for (const auto& parameter : law.parameters)
                expected_arguments.push_back(parameter.type);
            auto quantified = quantified_types(law.proposition);
            expected_arguments.insert(expected_arguments.end(), quantified.begin(), quantified.end());
        };

        const auto candidates = evidence ? frontend::EvidenceCandidates{}
                                         : frontend::evidence_candidates(request.syntax, statement, declaration.owner);
        const auto& proofs = candidates.proofs;
        const vir::Law* ordinary = nullptr;
        const vir::Law* trusted = nullptr;
        std::size_t memory = 0;
        const std::optional<frontend::ClassScope>* law_owner = nullptr;
        for (const auto index : candidates.laws) {
            const auto& written = request.syntax.laws[index];
            law_owner = &written.owner;
            const auto law = std::ranges::find(laws.module.laws, written.range, &vir::Law::range);
            if (law == laws.module.laws.end()) {
                if (std::ranges::find(laws.module.memory_assumptions, written.range, &vir::MemoryAssumption::range) ==
                    laws.module.memory_assumptions.end()) {
                    report(engine, diagnostics::Category::Elaboration, statement.location,
                           "law '" + statement.reference + "' was not given formal meaning");
                    return std::nullopt;
                }
                ++memory;
            } else if (law->trusted) {
                trusted = &*law;
            } else {
                ordinary = &*law;
            }
        }
        if (proofs.size() > 1 || candidates.laws.size() > 1 || (!proofs.empty() && (trusted || memory != 0))) {
            ambiguous(ordinary ? "proof or law" : "proof or trusted law");
            return std::nullopt;
        }
        if (memory != 0) {
            report(engine, diagnostics::Category::Elaboration, statement.location,
                   "trusted law '" + statement.reference +
                       "' admits a memory proposition, which no proof statement can use",
                   "'readable' and 'writable' are not propositions the kernel checks, so no goal is one and "
                   "no premise can be supposed for one");
            return std::nullopt;
        }
        if (trusted) {
            evidence = vir::Reference{vir::TrustedLawRef{trusted->id}, statement.reference};
            name_law(*trusted, ResolvedName::Kind::TrustedLaw);
        } else if (ordinary && proofs.empty()) {
            evidence = vir::Reference{vir::LawRef{ordinary->id}, statement.reference};
            name_law(*ordinary, ResolvedName::Kind::Law);
        }
        if (evidence.has_value() && law_owner != nullptr && law_owner->has_value() &&
            !supply_object(**law_owner, "law")) {
            return std::nullopt;
        }

        if (!evidence.has_value()) {
            if (proofs.empty() && candidates.hidden_laws > 1) {
                ambiguous("proof or law outside this scope");
                return std::nullopt;
            }
            // A qualified name names a proof declaration and nothing else, so
            // the qualifier is part of what was not found (SPEC.md LAW-008).
            if (proofs.empty() && !statement.evidence_scope.empty()) {
                std::string written;
                for (const auto& step : statement.evidence_scope)
                    written += step + "::";
                report(engine, diagnostics::Category::Elaboration, statement.location,
                       "no proof named '" + written + statement.reference + "' is in scope here",
                       "a qualified name names a proof declaration and never a law (SPEC.md LAW-008)");
                return std::nullopt;
            }
            if (proofs.empty() && !candidates.foreign_member) {
                report(engine, diagnostics::Category::Elaboration, statement.location,
                       "no proof or assumed premise named '" + statement.reference + "' is in scope here",
                       (statement.kind == frontend::ProofStatementKind::Let
                            ? std::string("the evidence of a proof binding")
                            : "'" + describe(statement.kind) + "'") +
                           " names a proof declaration, a law, a premise bound by 'assume' or an earlier proof "
                           "binding");
                return std::nullopt;
            }
            const auto target = proofs.empty() ? *candidates.foreign_member : proofs.front();
            if (target == projected.proof_index) {
                report(engine, diagnostics::Category::ProofFailure, statement.location,
                       "proof '" + declaration.name + "' uses itself as its own evidence",
                       "a proof never obtains an induction hypothesis by naming itself; 'induction' supplies "
                       "one from its principle (SPEC.md 21.4)");
                return std::nullopt;
            }
            evidence =
                vir::Reference{vir::ProofRef{vir::ProofId{static_cast<std::uint32_t>(target)}}, statement.reference};
            note_resolution(ResolvedName::Kind::Proof, statement, request.syntax.proofs[target].name_location);
            if (const std::optional<frontend::ClassScope>& owner = request.syntax.proofs[target].owner;
                owner.has_value() && !supply_object(*owner, "proof")) {
                return std::nullopt;
            }
            // A law may share the name only of a proof that claims it: the two
            // are then evidence of one law, and of nothing else.
            bool claims_the_law = request.syntax.proofs[target].inline_law.has_value();
            const auto projected_target =
                std::ranges::find_if(request.projection.proof_functions,
                                     [&](const auto& candidate) { return candidate.proof_index == target; });
            if (projected_target != request.projection.proof_functions.end()) {
                const auto& target_declaration = request.syntax.proofs[target];
                const auto* function =
                    proposition_function(request, projected_target->name, target_declaration.keyword_location);
                if (function) {
                    for (const auto& parameter : function->parameters)
                        if (auto type = convert_type(parameter.type))
                            expected_arguments.push_back(*type);
                    if (function->returned_value) {
                        ExpressionElaborator reader(next_expression_id, request.cplusplus);
                        if (auto proposition = reader.convert(*function->returned_value)) {
                            if (const auto* claim = std::get_if<vir::Call>(&proposition->node);
                                claim != nullptr && ordinary != nullptr) {
                                const auto claimed = laws.symbols.find(claim->callee.usr);
                                claims_the_law = claims_the_law ||
                                                 (claimed != laws.symbols.end() && claimed->second == ordinary->id);
                            }
                            auto quantified = quantified_types(*proposition);
                            expected_arguments.insert(expected_arguments.end(), quantified.begin(), quantified.end());
                        }
                    }
                }
            }
            if (ordinary != nullptr && !claims_the_law) {
                ambiguous("proof or law");
                return std::nullopt;
            }
        }

        std::vector<vir::Expr> arguments = std::move(object);
        for (const frontend::ProofArgument& written : statement.arguments) {
            auto argument = convert_probe(projected.argument_names, next_argument, written.location);
            if (!argument.has_value()) {
                return std::nullopt;
            }
            // Two values of one machine layout are not interchangeable when
            // they stand for different C++ representations, so a proof is
            // not instantiated at a value of the wrong one.
            const auto index = arguments.size();
            if (index < expected_arguments.size() &&
                (argument->type.representation.is_known() || expected_arguments[index].representation.is_known()) &&
                !(argument->type == expected_arguments[index])) {
                report(engine, diagnostics::Category::Elaboration, written.location,
                       "proof argument has type '" + describe(argument->type) +
                           "', but its quantified parameter has type '" + describe(expected_arguments[index]) + "'");
                return std::nullopt;
            }
            arguments.push_back(std::move(*argument));
        }
        return std::pair{std::move(*evidence), std::move(arguments)};
    };
    const auto convert_steps =
        [&](auto&& self,
            const std::vector<frontend::ProofStatement>& statements) -> std::optional<std::vector<vir::ProofStep>> {
        std::vector<vir::ProofStep> steps;
        // A value binding's scope ends with its block (SPEC.md PROOF-019).
        const std::size_t block_aliases = aliases.size();

        for (const frontend::ProofStatement& statement : statements) {
            vir::ProofStep step;
            step.location = statement.location;

            if (statement.kind == frontend::ProofStatementKind::Cases ||
                statement.kind == frontend::ProofStatementKind::Decompose) {
                auto subject = convert_probe(projected.case_names, next_case, statement.location, false);
                if (!subject)
                    return std::nullopt;
                const vir::Expr stated_subject = restate(*subject);
                if (out_of_scope.has_value()) {
                    report(engine, diagnostics::Category::Elaboration, statement.location,
                           "'" + *out_of_scope + "' is not in scope inside the arms of its own induction",
                           "name the predecessor the successor arm binds (SPEC.md 21.4)");
                    return std::nullopt;
                }

                // What the states are is the representation's business, not the
                // engine's. A representation no provider models fails here, at
                // the provider boundary, naming the resolved C++ type.
                const decomposition::Subject described{*subject, statement.location};
                const decomposition::Decomposition decomposed = decomposition::decompose(described);
                if (const auto* unsupported = std::get_if<decomposition::Unsupported>(&decomposed)) {
                    report(engine, diagnostics::Category::UnsupportedSemantics, statement.location,
                           "proof decomposition is not defined for '" + unsupported->representation + "'",
                           unsupported->reason);
                    return std::nullopt;
                }

                record_states(statement, subject->type, decomposed, value_names, subject_states);
                if (const auto* product = std::get_if<decomposition::ProductDecomposition>(&decomposed)) {
                    if (!product_arm(statement, *product, engine)) {
                        return std::nullopt;
                    }
                    const auto& arm = statement.arms[0];
                    const auto outer_aliases = aliases.size();
                    const auto outer_assumed = assumed.size();
                    for (std::size_t i = 0; i < arm.binders.size(); ++i) {
                        if (std::ranges::find(value_names, arm.binders[i]) != value_names.end()) {
                            report(engine, diagnostics::Category::Elaboration, arm.location,
                                   "component binder duplicates an enclosing name");
                            return std::nullopt;
                        }
                        aliases.push_back(product->fields[i].value);
                        value_names.push_back(arm.binders[i]);
                    }
                    auto nested = self(self, arm.statements);
                    aliases.resize(outer_aliases);
                    value_names.resize(parameter_count + outer_aliases);
                    assumed.resize(outer_assumed);
                    assumed_statements.resize(outer_assumed);
                    assumed_at.resize(outer_assumed);
                    if (!nested)
                        return std::nullopt;
                    step.node = vir::ProductStep{stated_subject, std::move(*nested)};
                    steps.push_back(std::move(step));
                    continue;
                }
                if (statement.kind == frontend::ProofStatementKind::Decompose) {
                    report(engine, diagnostics::Category::Elaboration, statement.location,
                           "decompose requires a product; use cases for alternative states");
                    return std::nullopt;
                }
                const auto& sum = std::get<decomposition::SumDecomposition>(decomposed);
                const decomposition::Provider& provider = *decomposition::provider_for(subject->type);

                vir::CasesStep cases{stated_subject, {}};
                Coverage coverage{std::vector<bool>(sum.cases.size(), false), false};

                for (const auto& arm : statement.arms) {
                    vir::CaseArm converted;
                    converted.location = arm.location;
                    converted.omitted = arm.omitted;

                    std::optional<vir::Expr> label;
                    if (!arm.keyword_label) {
                        label = convert_probe(projected.case_names, next_case, arm.location);
                        if (!label)
                            return std::nullopt;
                    }
                    const std::optional<MatchedArm> matched =
                        match_arm(arm, label ? &*label : nullptr, sum, provider, subject->type, coverage, engine);
                    if (!matched)
                        return std::nullopt;
                    converted.descriptor = matched->descriptor;
                    converted.label = matched->label;
                    const std::vector<decomposition::ProofBinding>* bindings = matched->bindings;

                    // An omitted case has no body, so it binds nothing and
                    // introduces no binder scope. Its contradiction statement
                    // still elaborates here, under the enclosing scope, and the
                    // obligation layer checks it under the case's own
                    // discriminator premise (CASE-013).
                    if (arm.omitted) {
                        auto discharge = self(self, arm.statements);
                        if (!discharge)
                            return std::nullopt;
                        converted.steps = std::move(*discharge);
                        cases.arms.push_back(std::move(converted));
                        continue;
                    }

                    const auto enclosing_assumed = assumed.size();
                    const auto enclosing_aliases = aliases.size();
                    for (std::size_t index = 0; index < arm.binders.size(); ++index) {
                        if (std::ranges::find(value_names, arm.binders[index]) != value_names.end()) {
                            report(engine, diagnostics::Category::Elaboration, arm.location,
                                   "case binder '" + arm.binders[index] + "' duplicates an enclosing value name");
                            return std::nullopt;
                        }
                        auto value = (*bindings)[index].value;
                        value.type = (*bindings)[index].type;
                        aliases.push_back(std::move(value));
                        value_names.push_back(arm.binders[index]);
                    }

                    auto nested = self(self, arm.statements);
                    aliases.resize(enclosing_aliases);
                    value_names.resize(parameter_count + enclosing_aliases);
                    assumed.resize(enclosing_assumed);
                    assumed_statements.resize(enclosing_assumed);
                    assumed_at.resize(enclosing_assumed);
                    if (!nested)
                        return std::nullopt;
                    converted.steps = std::move(*nested);
                    cases.arms.push_back(std::move(converted));
                }

                std::vector<std::optional<std::uint32_t>> denoted;
                denoted.reserve(cases.arms.size());
                for (const vir::CaseArm& arm : cases.arms) {
                    denoted.push_back(arm.descriptor);
                }
                record_coverage(statement, coverage, denoted, subject_states);
                if (!exhaustive(sum, coverage, subject->type, statement.location, engine)) {
                    return std::nullopt;
                }
                step.node = std::move(cases);
                steps.push_back(std::move(step));
                continue;
            }

            if (statement.kind == frontend::ProofStatementKind::Reflexivity) {
                step.node = vir::ReflexivityStep{};
                steps.push_back(std::move(step));
                continue;
            }

            // `induction x { zero => ... successor(pred) => ... }` or
            // `induction x;` (GRAMMAR.md 5.8, SPEC.md 21). The subject is a
            // parameter of the proof, which is a quantifier the claim states, or
            // the predecessor an enclosing successor arm binds in its place;
            // Clang resolves the name, and the position it stands at is what is
            // recorded. Its type must have a principle (INDUCT-001, INDUCT-002,
            // INDUCT-004).
            if (statement.kind == frontend::ProofStatementKind::Induction) {
                if (next_case >= projected.case_names.size()) {
                    return std::nullopt;
                }
                const std::optional<vir::Expr> resolved = convert_projected(
                    request, projected.case_names[next_case++], statement.location, next_expression_id,
                    "the subject of induction in proof '" + declaration.name + "'", engine);
                if (!resolved) {
                    return std::nullopt;
                }
                const auto* named = std::get_if<vir::ParameterRef>(&resolved->node);
                std::optional<std::uint32_t> subject;
                // The aliases standing where the subject was bound: an induction
                // written since over the same position consumed it.
                std::size_t bound = 0;
                if (named != nullptr && named->parameter < parameter_count) {
                    subject = named->parameter;
                } else if (named != nullptr) {
                    const std::size_t alias = named->parameter - parameter_count;
                    const auto binds = [alias](const InductionFrame& frame) {
                        return frame.successor_binds(alias);
                    };
                    if (const auto frame = std::ranges::find_if(inductions, binds); frame != inductions.end()) {
                        subject = frame->subject;
                        bound = alias + 1;
                    }
                }
                if (!subject.has_value()) {
                    report(engine, diagnostics::Category::Elaboration, statement.location,
                           "induction is over a parameter of proof '" + declaration.name +
                               "' or the predecessor an enclosing induction binds, and '" + statement.reference +
                               "' is neither",
                           "an induction principle applies to a quantifier the claim states; a case or component "
                           "binder, a quantifier binder or any other expression has none (SPEC.md INDUCT-004)");
                    return std::nullopt;
                }
                const std::uint32_t position = *subject;
                if (std::ranges::any_of(inductions, [&](const InductionFrame& frame) {
                        return frame.subject == position && frame.enclosing >= bound;
                    })) {
                    report(engine, diagnostics::Category::Elaboration, statement.location,
                           "'" + statement.reference + "' is not in scope inside the arms of its own induction",
                           "name the predecessor the successor arm binds (SPEC.md 21.4)");
                    return std::nullopt;
                }
                const vir::Type& type = parameters[position].type;
                if (!type.is_integer() || type.integer_type().is_signed || type.representation.is_known() ||
                    type.is_refined()) {
                    report(engine, diagnostics::Category::ProofFailure, statement.location,
                           "induction over '" + statement.reference + "' has no principle: its type '" +
                               vir::spelled(type) + "' is not @N or an unsigned machine integer type",
                           "C++L defines induction over mathematical naturals and unsigned machine integers. "
                           "Signed machine integers, @Z, enumerations, refinements, pointers and classes "
                           "acquire no principle from their type (SPEC.md INDUCT-001 through INDUCT-004)");
                    return std::nullopt;
                }

                // What the principle's cases are, for editors, recorded as the
                // case engine records a partition: the language server offers
                // these labels and never derives them itself.
                if (subject_states != nullptr && std::ranges::none_of(*subject_states, [&](const SubjectStates& entry) {
                        return entry.location == statement.location;
                    })) {
                    SubjectStates record;
                    record.location = statement.location;
                    record.subject = statement.reference;
                    record.representation = vir::spelled(type);
                    record.provider = type.is_domain() ? "the mathematical natural induction principle"
                                                       : "the unsigned machine induction principle";
                    record.induction = true;
                    record.states.push_back({"zero", {}, false});
                    record.states.push_back({"successor", {"pred"}, false});
                    suggest_binders(record, value_names);
                    subject_states->push_back(std::move(record));
                }

                vir::InductionStep induction;
                induction.subject = statement.reference;
                induction.type = type;
                induction.automatic = statement.arms.empty();
                induction.level = position;
                for (const InductionFrame& frame : inductions) {
                    if (frame.zero && frame.subject < position)
                        --induction.level;
                }

                bool has_zero = false;
                bool has_successor = false;
                for (const frontend::ProofArm& arm : statement.arms) {
                    const bool zero = arm.spelling == "zero";
                    if (!zero && arm.spelling != "successor") {
                        report(engine, diagnostics::Category::ProofFailure, arm.location,
                               "induction over this domain has the cases 'zero' and 'successor(pred)', and '" +
                                   arm.spelling + "' is not one",
                               "there is no wildcard arm (SPEC.md INDUCT-001, INDUCT-003)");
                        return std::nullopt;
                    }
                    if (zero ? has_zero : has_successor) {
                        report(engine, diagnostics::Category::ProofFailure, arm.location,
                               "duplicate case '" + arm.spelling + "'");
                        return std::nullopt;
                    }
                    (zero ? has_zero : has_successor) = true;
                    if (arm.binders.size() != (zero ? 0u : 1u)) {
                        report(engine, diagnostics::Category::ProofFailure, arm.location,
                               zero ? "'zero' binds nothing: the case is the value 0"
                                    : "'successor' binds exactly one name, the predecessor",
                               "an induction hypothesis and a range premise are premises, named with 'assume' "
                               "(SPEC.md 21.4)");
                        return std::nullopt;
                    }
                    if (!zero && std::ranges::find(value_names, arm.binders[0]) != value_names.end()) {
                        report(engine, diagnostics::Category::Elaboration, arm.location,
                               "induction binder '" + arm.binders[0] + "' duplicates an enclosing value name");
                        return std::nullopt;
                    }

                    const auto enclosing_assumed = assumed.size();
                    const auto enclosing_aliases = aliases.size();
                    InductionFrame frame{position, statement.reference, zero, aliases.size()};
                    if (!zero) {
                        // The predecessor stands at the subject's own position.
                        vir::Expr predecessor;
                        predecessor.type = type;
                        predecessor.provenance.range.begin = arm.location;
                        predecessor.node = vir::ParameterRef{position, arm.binders[0]};
                        aliases.push_back(std::move(predecessor));
                        value_names.push_back(arm.binders[0]);
                    }
                    inductions.push_back(std::move(frame));
                    auto nested = self(self, arm.statements);
                    inductions.pop_back();
                    aliases.resize(enclosing_aliases);
                    value_names.resize(parameter_count + enclosing_aliases);
                    assumed.resize(enclosing_assumed);
                    assumed_statements.resize(enclosing_assumed);
                    assumed_at.resize(enclosing_assumed);
                    if (!nested)
                        return std::nullopt;
                    if (!zero)
                        induction.predecessor = arm.binders[0];
                    (zero ? induction.zero : induction.successor) = std::move(*nested);
                    (zero ? induction.zero_location : induction.successor_location) = arm.location;
                }
                // The principle's cases were recorded as `zero`, `successor`,
                // and each arm, checked above, is spelled as one of them.
                if (!induction.automatic) {
                    std::vector<std::optional<std::uint32_t>> denoted;
                    denoted.reserve(statement.arms.size());
                    for (const frontend::ProofArm& arm : statement.arms) {
                        denoted.emplace_back(arm.spelling == "zero" ? 0U : 1U);
                    }
                    record_coverage(statement, Coverage{{has_zero, has_successor}, false}, denoted, subject_states);
                }
                if (!induction.automatic && (!has_zero || !has_successor)) {
                    report(engine, diagnostics::Category::ProofFailure, statement.location,
                           std::string("non-exhaustive induction: '") + (has_zero ? "successor" : "zero") +
                               "' has no arm",
                           "every case must prove the goal; write both arms, or 'induction " + statement.reference +
                               ";' to leave both to automation (SPEC.md INDUCT-005)");
                    return std::nullopt;
                }
                step.node = std::move(induction);
                steps.push_back(std::move(step));
                continue;
            }

            if (statement.kind == frontend::ProofStatementKind::Assume) {
                auto proposition =
                    convert_probe(projected.assumption_names, next_assumption, statement.proposition_location);
                if (!proposition.has_value()) {
                    return std::nullopt;
                }
                assumed_statements.push_back(Assumed{*proposition, subjects(0, true), inductions.size()});
                step.node = vir::AssumeStep{statement.reference, std::move(*proposition)};
                assumed.push_back(statement.reference);
                assumed_at.push_back(statement.reference_location);
                steps.push_back(std::move(step));
                continue;
            }

            // `let h : P = e;` or `let h : P = { ... }` (SPEC.md PROOF-017): `P`
            // reads like an assumed proposition, and neither the body nor `e`
            // names `h` or outlives a body's premises. `let h = e;` binds what
            // `e` establishes, computed from the evidence (PROOF-018).
            if (statement.kind == frontend::ProofStatementKind::Let) {
                const bool value_binding = statement.proposition.length != 0 &&
                                           next_assumption < projected.assumption_names.size() &&
                                           projected.assumption_names[next_assumption].empty();
                // SPEC: PROOF-017. A name binds once wherever it is in scope; a
                // value binding also takes no name a parameter has.
                const auto values_from =
                    value_names.begin() + static_cast<std::ptrdiff_t>(value_binding ? 0 : parameter_count);
                if (std::ranges::find(assumed, statement.reference) != assumed.end() ||
                    std::ranges::find(values_from, value_names.end(), statement.reference) != value_names.end()) {
                    report(engine, diagnostics::Category::Elaboration, statement.reference_location,
                           "'" + statement.reference + "' is already bound in this proof",
                           "a binding introduces a new name; choose another (SPEC.md PROOF-017)");
                    return std::nullopt;
                }
                // SPEC: PROOF-019. `let s : @D = init;` leaves no step: every
                // later statement of the block reads `s` as `init`, which is
                // resolved once, here, and stands for the name as an alias does.
                if (value_binding) {
                    ++next_assumption;
                    if (statement.body_span.length != 0 || next_argument >= projected.argument_names.size()) {
                        report(engine, diagnostics::Category::Elaboration, statement.location,
                               "the value binding '" + statement.reference + "' names a term, which no body writes",
                               "write 'let " + statement.reference + " : D = init;' (SPEC.md PROOF-019)");
                        return std::nullopt;
                    }
                    const clangbridge::Function* probe = proposition_function(
                        request, projected.argument_names[next_argument] + "_type", statement.value_location);
                    auto value =
                        convert_probe(projected.argument_names, next_argument, statement.value_location, false);
                    if (!value.has_value())
                        return std::nullopt;
                    restate(*value);
                    if (out_of_scope.has_value()) {
                        report(engine, diagnostics::Category::Elaboration, statement.value_location,
                               "'" + *out_of_scope + "' is not in scope inside the arms of its own induction",
                               "name the predecessor the successor arm binds (SPEC.md 21.4)");
                        return std::nullopt;
                    }
                    const auto declared = probe != nullptr && !probe->parameters.empty()
                                              ? convert_type(probe->parameters.back().type)
                                              : std::nullopt;
                    if (!declared.has_value() || !(*declared == value->type)) {
                        report(engine, diagnostics::Category::Elaboration, statement.value_location,
                               "the value bound to '" + statement.reference + "' has type '" + describe(value->type) +
                                   "', and the binding declares '" +
                                   (declared.has_value() ? describe(*declared) : std::string("a type")) + "'",
                               "a value binding names a term of the type it writes (SPEC.md PROOF-019)");
                        return std::nullopt;
                    }
                    aliases.push_back(std::move(*value));
                    value_names.push_back(statement.reference);
                    continue;
                }
                if (statement.evidence.empty() && statement.body_span.length == 0) {
                    report(engine, diagnostics::Category::Elaboration, statement.value_location,
                           "'" + statement.reference + "' states a proposition, which evidence or a body proves",
                           "SPEC.md PROOF-017");
                    return std::nullopt;
                }
                frontend::ProofStatement cited;
                cited.kind = frontend::ProofStatementKind::Let;
                cited.reference = statement.evidence;
                cited.evidence_scope = statement.evidence_scope;
                cited.reference_location = cited.location = statement.evidence_location;
                cited.reference_span = statement.evidence_span;
                cited.arguments = statement.arguments;
                std::optional<std::pair<vir::Reference, std::vector<vir::Expr>>> cited_evidence;
                std::optional<vir::Expr> proposition;
                const bool inferred = statement.proposition.length == 0;
                if (!inferred)
                    proposition =
                        convert_probe(projected.assumption_names, next_assumption, statement.proposition_location);
                if (!statement.evidence.empty() && (inferred || proposition.has_value()))
                    cited_evidence = resolve(cited);
                if (inferred && cited_evidence.has_value()) {
                    const auto& [reference, arguments] = *cited_evidence;
                    std::optional<CitedStatement> stated;
                    if (const auto* bound = std::get_if<vir::HypothesisRef>(&reference.node)) {
                        const Assumed& premise = assumed_statements[bound->assumption];
                        stated = CitedStatement{premise.proposition, {}, std::nullopt};
                        if (premise.inductions != inductions.size() &&
                            !restated_since(stated->statement, premise.zero_subjects, subjects(0, true),
                                            subjects(premise.inductions, false))) {
                            report(engine, diagnostics::Category::Elaboration, statement.evidence_location,
                                   "what '" + reference.name +
                                       "' states mentions the subject of an induction whose arms enclose this "
                                       "binding, which is not in scope there",
                                   "state the proposition for the arm, as in 'let " + statement.reference +
                                       " : P = " + reference.name + "(...);' (SPEC.md PROOF-018, 21.4)");
                            return std::nullopt;
                        }
                    } else {
                        stated = cited_statement(request, laws, reference, next_expression_id,
                                                 statement.evidence_location, engine);
                    }
                    if (stated.has_value()) {
                        const auto base = parameter_count - subjects(0, true).size();
                        proposition = evidence_statement(*stated, static_cast<std::uint32_t>(base), arguments,
                                                         reference.name, statement.evidence_location, engine);
                    }
                }
                if (!proposition.has_value()) {
                    return std::nullopt;
                }
                vir::LetStep let{statement.reference, std::move(*proposition), std::nullopt, {}, {}};
                if (statement.evidence.empty()) {
                    const auto outer_assumed = assumed.size();
                    auto nested = self(self, statement.body);
                    assumed.resize(outer_assumed);
                    assumed_statements.resize(outer_assumed);
                    assumed_at.resize(outer_assumed);
                    if (!nested.has_value()) {
                        return std::nullopt;
                    }
                    let.body = std::move(*nested);
                } else {
                    if (!cited_evidence.has_value()) {
                        return std::nullopt;
                    }
                    let.evidence = std::move(cited_evidence->first);
                    let.arguments = std::move(cited_evidence->second);
                }
                assumed_statements.push_back(Assumed{let.proposition, subjects(0, true), inductions.size()});
                assumed.push_back(statement.reference);
                assumed_at.push_back(statement.reference_location);
                step.node = std::move(let);
                steps.push_back(std::move(step));
                continue;
            }

            auto resolved = resolve(statement);
            if (!resolved.has_value()) {
                return std::nullopt;
            }
            auto& [evidence, arguments] = *resolved;

            switch (statement.kind) {
                case frontend::ProofStatementKind::Exact:
                    step.node = vir::ExactStep{std::move(evidence), std::move(arguments)};
                    break;
                case frontend::ProofStatementKind::Rewrite:
                    step.node = vir::RewriteStep{std::move(evidence), std::move(arguments)};
                    break;
                case frontend::ProofStatementKind::Contradiction:
                    step.node = vir::ContradictionStep{std::move(evidence), std::move(arguments)};
                    break;
                default:
                    step.node = vir::ApplyStep{std::move(evidence), std::move(arguments)};
                    break;
            }
            steps.push_back(std::move(step));
        }
        aliases.resize(block_aliases);
        value_names.resize(parameter_count + block_aliases);
        return steps;
    };
    return convert_steps(convert_steps, declaration.statements);
}

} // namespace detail::elaborator

} // namespace cppl::elaboration
