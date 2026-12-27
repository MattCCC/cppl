// Projecting loop clauses, claims that a path cannot occur, case splits on
// runtime paths, and the explicit instantiations of verified templates.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/line_directive.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"
#include "formal_projection.hpp"
#include "projector.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend {

using detail::projector::at_written_position;
using detail::projector::blank;
using detail::projector::directives_within;
using detail::projector::Edit;
using detail::projector::Generated;
using detail::projector::generated_edit;
using detail::projector::Projector;
using detail::projector::resume_at;

namespace {

using source::line_directive;

// Every value proposition may be a loop invariant. Capabilities are
// deliberately not value propositions: their lifetime belongs to the resource
// profile and must not be encoded as Boolean facts by this path.
bool invariant_form(const source::ProjectionShape& shape) {
    using Kind = source::ProjectionKind;
    switch (shape.kind) {
        case Kind::Expression:
        case Kind::Equality:
            return shape.children.empty();
        case Kind::Universal:
        case Kind::Existential:
            return shape.children.size() == 1 && invariant_form(shape.children.front());
        case Kind::Implication:
        case Kind::Equivalence:
        case Kind::Conjunction:
        case Kind::Disjunction:
            return shape.children.size() == 2 && std::ranges::all_of(shape.children, invariant_form);
        default:
            return false;
    }
}

// The formula a loop invariant states where it writes formal syntax, or
// nothing for a C++ condition. Resource capabilities are not value invariants
// (GRAMMAR.md 25).
std::optional<detail::FormulaProjection> invariant_formula(const TokenStream& stream, const Clause& invariant,
                                                           std::vector<diagnostics::Diagnostic>& diagnostics,
                                                           detail::FormulaContext context) {
    if (!detail::contains_formal_syntax(stream, invariant.expression, context)) {
        return std::nullopt;
    }
    detail::FormulaProjection formula = detail::project_formula(stream, invariant.expression, context);
    if (!formula.failure && !invariant_form(formula.shape)) {
        formula.failure = "a loop invariant must be a value proposition; a memory capability is not a value "
                          "proposition and cannot be used as a loop invariant";
    }
    if (formula.failure) {
        diagnostics::Diagnostic diagnostic;
        diagnostic.severity = diagnostics::Severity::Error;
        diagnostic.category =
            formula.malformed ? diagnostics::Category::CpplSyntax : diagnostics::Category::UnsupportedSemantics;
        diagnostic.location = formula.failure_token && *formula.failure_token < stream.tokens().size()
                                  ? stream.location_of(stream.tokens()[*formula.failure_token])
                                  : invariant.location;
        diagnostic.message = *formula.failure;
        diagnostics.push_back(std::move(diagnostic));
        return std::nullopt;
    }
    return formula;
}

// What the bracket at one token holds: the token that closes it and the `;`
// standing directly inside it.
struct Enclosed {
    std::size_t close = 0;
    std::vector<std::size_t> separators;
};

std::optional<Enclosed> enclosed(const std::vector<Token>& tokens, std::size_t open) {
    Enclosed found;
    std::size_t nesting = 0;
    for (std::size_t at = open; at < tokens.size(); ++at) {
        const Token& token = tokens[at];
        if (token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("{")) {
            ++nesting;
        } else if (token.is_punctuator(")") || token.is_punctuator("]") || token.is_punctuator("}")) {
            if (--nesting == 0) {
                found.close = at;
                return found;
            }
        } else if (nesting == 1 && token.is_punctuator(";")) {
            found.separators.push_back(at);
        }
    }
    return std::nullopt;
}

// The token that closes the parentheses opened at `at`, where they are.
std::optional<std::size_t> parentheses_end(const std::vector<Token>& tokens, std::size_t at) {
    const std::optional<Enclosed> held =
        at < tokens.size() && tokens[at].is_punctuator("(") ? enclosed(tokens, at) : std::nullopt;
    return held ? std::optional<std::size_t>{held->close} : std::nullopt;
}

// The first token at or after `at` that no clause of a loop holds: the clauses
// stand between a loop's head and its body.
std::size_t past_clauses(const std::vector<Token>& tokens, const std::vector<LoopSpecification>& loops,
                         std::size_t at) {
    const auto stated = at < tokens.size() ? std::ranges::find_if(
                                                 loops,
                                                 [&](const LoopSpecification& loop) {
                                                     return loop.clause_region.offset <= tokens[at].span.offset &&
                                                            tokens[at].span.offset < loop.clause_region.end();
                                                 })
                                           : loops.end();
    while (stated != loops.end() && at < tokens.size() && tokens[at].span.offset < stated->clause_region.end()) {
        ++at;
    }
    return at;
}

// The last token of the statement that starts at `at`: the `}` of a block, the
// `;` of a statement that holds no other, or that of the statement an `if`, a
// loop or a `switch` ends with. Nothing for any other statement, a labeled one
// included.
std::optional<std::size_t> statement_end(const std::vector<Token>& tokens, const std::vector<LoopSpecification>& loops,
                                         std::size_t at, unsigned depth = 0) {
    static const std::set<std::string_view> unfollowed{"do",    "try",       "case",         "default",
                                                       "cases", "decompose", "contradiction"};
    constexpr unsigned kMaxDepth = 64;
    if (at + 1 >= tokens.size() || depth > kMaxDepth || unfollowed.contains(tokens[at].text) ||
        (tokens[at].is(TokenKind::Identifier) && tokens[at + 1].is_punctuator(":"))) {
        return std::nullopt;
    }
    if (tokens[at].is_identifier("unsafe") && tokens[at + 1].is_punctuator("{")) {
        ++at;
    }
    if (tokens[at].is_punctuator("{")) {
        const std::optional<Enclosed> block = enclosed(tokens, at);
        return block ? std::optional<std::size_t>{block->close} : std::nullopt;
    }
    if (tokens[at].is_punctuator("[") && tokens[at + 1].is_punctuator("[")) {
        const std::optional<Enclosed> attribute = enclosed(tokens, at);
        return attribute ? statement_end(tokens, loops, attribute->close + 1, depth + 1) : std::nullopt;
    }
    if (tokens[at].is_identifier("for") || tokens[at].is_identifier("while") || tokens[at].is_identifier("switch")) {
        const std::optional<std::size_t> head = parentheses_end(tokens, at + 1);
        return head ? statement_end(tokens, loops, past_clauses(tokens, loops, *head + 1), depth + 1) : std::nullopt;
    }
    if (tokens[at].is_identifier("if")) {
        std::size_t head = at + 1;
        while (tokens[head].is_identifier("constexpr") || tokens[head].is_punctuator("!")) {
            ++head;
        }
        const std::optional<std::size_t> condition =
            tokens[head].is_identifier("consteval") ? std::optional{head} : parentheses_end(tokens, head);
        const std::optional<std::size_t> first =
            condition ? statement_end(tokens, loops, *condition + 1, depth + 1) : std::nullopt;
        const bool otherwise = first && *first + 1 < tokens.size() && tokens[*first + 1].is_identifier("else");
        return otherwise ? statement_end(tokens, loops, *first + 2, depth + 1) : first;
    }
    for (; at < tokens.size(); ++at) {
        const Token& token = tokens[at];
        if (token.is_punctuator(";")) {
            return at;
        }
        if (token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("{")) {
            const std::optional<Enclosed> group = enclosed(tokens, at);
            if (!group) {
                return std::nullopt;
            }
            at = group->close;
        } else if (token.is_punctuator("}")) {
            return std::nullopt;
        }
    }
    return std::nullopt;
}

} // namespace

void Projector::project_loops() {
    // A loop's clauses are not C++ either. Each invariant becomes a `bool`
    // declaration at the start of the body, in the scope the loop head sees,
    // and the text after the brace resumes at its own line and column.
    for (std::size_t index = 0; index < syntax.loops.size(); ++index) {
        const LoopSpecification& loop = syntax.loops[index];
        blank(projection.runtime, loop.clause_region, stream);
        edits.push_back(
            Edit{loop.clause_region, projection.runtime.substr(loop.clause_region.offset, loop.clause_region.length)});

        Generated replacement;
        replacement += "\n";
        for (std::size_t position = 0; position < loop.invariants.size(); ++position) {
            LoopInvariantMarker marker;
            marker.name = options.generated_prefix + "invariant_" + std::to_string(projection.loop_invariants.size()) +
                          (options.unit_key.empty() ? "" : "_" + options.unit_key);
            marker.loop_index = index;
            marker.function_index = loop.function_index;
            marker.location = loop.invariants[position].location;

            const source::SourceLocation& at = loop.expression_locations[position];
            replacement += line_directive(at.line, loop.keyword_location.file);
            // An invariant stating an implication or an equivalence is
            // projected as a contract clause's formula is, each C++ leaf in
            // the loop head's scope; the bridge reads it by its form.
            if (const std::optional<detail::FormulaProjection> formula =
                    invariant_formula(stream, loop.invariants[position], projection.diagnostics,
                                      {false, &syntax, options.generated_prefix, options.unit_key});
                formula.has_value()) {
                marker.shape = formula->shape;
                replacement += "[[maybe_unused]] auto " + marker.name + " = (";
                replacement += formula->expression;
                replacement += ");\n";
            } else {
                replacement += "[[maybe_unused]] bool " + marker.name + " = (";
                replacement += at_written_position(stream, loop.invariants[position].expression);
                replacement += ");\n";
            }
            projection.loop_invariants.push_back(std::move(marker));
        }
        // A `decreases` measure resolves in the same scope as the invariants,
        // and is an integer rather than a condition. `auto` gives it the type
        // the expression already has, which the bridge reads back. A
        // lexicographic list is one declaration per component, in order
        // (SPEC.md TERMINATION-004).
        if (loop.decreases.has_value()) {
            if (detail::contains_formal_syntax(stream, loop.decreases->expression)) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.severity = diagnostics::Severity::Error;
                diagnostic.category = diagnostics::Category::UnsupportedSemantics;
                diagnostic.location = loop.decreases->location;
                diagnostic.message =
                    "a loop measure is a value, and this one states a proposition: a quantifier, an "
                    "implication and 'Eq<T>(...)' have no order to descend in (SPEC.md TERMINATION-005)";
                projection.diagnostics.push_back(std::move(diagnostic));
            }
            for (const MeasureComponent& component : measure_components(stream, *loop.decreases)) {
                LoopInvariantMarker marker;
                marker.name = options.generated_prefix + "measure_" +
                              std::to_string(projection.loop_invariants.size()) +
                              (options.unit_key.empty() ? "" : "_" + options.unit_key);
                marker.loop_index = index;
                marker.function_index = loop.function_index;
                marker.measure = true;
                marker.location = loop.decreases->location;

                replacement += line_directive(component.location.line, loop.keyword_location.file);
                replacement += "[[maybe_unused]] auto " + marker.name + " = (";
                replacement += at_written_position(stream, component.expression);
                replacement += ");\n";
                projection.loop_invariants.push_back(std::move(marker));
            }
        }
        replacement += resume_at(stream, loop.body_open);
        edits.push_back(generated_edit(source::ByteSpan{loop.body_open, 0}, std::move(replacement)));
    }
}

// A `switch` or a range-based `for` whose head begins with an init-statement
// means a block holding that statement and then the same statement without it
// (C++ [stmt.switch], [stmt.ranged]), and libclang lists no init-statement among
// the parts of either. The analysis text writes that block, so whatever reads a
// body meets the init-statement as a statement, run once, in the scope and for
// the lifetime C++ gives what it declares. The program's own text is unchanged.
// Where the body is a statement `statement_end` does not delimit, the head stays
// as written, and lowering it is refused by name (SPEC.md STDMODEL-019).
void Projector::project_head_initializers() {
    const std::vector<Token>& tokens = stream.tokens();
    for (std::size_t at = 0; at + 1 < tokens.size(); ++at) {
        const Token& keyword = tokens[at];
        // The head of a `for` over a range holds one `;` at most, any other two.
        if ((!keyword.is_identifier("switch") && !keyword.is_identifier("for")) || !tokens[at + 1].is_punctuator("(") ||
            stream.is_system(keyword.file)) {
            continue;
        }
        const std::optional<Enclosed> head = enclosed(tokens, at + 1);
        if (!head || head->separators.size() != 1) {
            continue;
        }
        const std::optional<std::size_t> last =
            statement_end(tokens, syntax.loops, past_clauses(tokens, syntax.loops, head->close + 1));
        if (!last) {
            continue;
        }
        const source::ByteSpan opening{keyword.span.offset, tokens[at + 1].span.end() - keyword.span.offset};
        std::string block(stream.spelling(opening));
        blank(block, source::ByteSpan{0, block.size()}, stream, opening.offset);
        block.front() = '{';
        edits.push_back(Edit{opening, std::move(block)});

        const source::SourceLocation written = stream.location_of(keyword);
        const std::size_t separator = tokens[head->separators.front()].span.end();
        std::string statement = "\n" + line_directive(written.line, written.file);
        statement.append(written.column > 1 ? written.column - 1 : 0, ' ');
        statement += std::string(keyword.text) + " (";
        statement += resume_at(stream, separator);
        edits.push_back(Edit{source::ByteSpan{separator, 0}, std::move(statement)});

        const std::size_t end = tokens[*last].span.end();
        edits.push_back(Edit{source::ByteSpan{end, 0}, " }" + resume_at(stream, end)});
    }
}

void Projector::project_path_claims() {
    for (std::size_t index = 0; index < syntax.path_contradictions.size(); ++index) {
        const PathContradiction& claim = syntax.path_contradictions[index];

        PathContradictionMarker marker;
        marker.name = claim_marker(index);
        marker.claim_index = index;
        marker.function_index = claim.function_index;
        marker.location = claim.statement.location;

        // A claim in a split's arm is erased and projected with that split.
        if (claim.split.has_value()) {
            projection.path_contradictions.push_back(std::move(marker));
            continue;
        }
        blank(projection.runtime, claim.erased, stream);
        Generated replacement = claim_block(marker.name, claim.statement);
        replacement += directives_within(stream, claim.span);
        replacement += resume_at(stream, claim.span.end());
        edits.push_back(generated_edit(claim.span, std::move(replacement)));
        projection.path_contradictions.push_back(std::move(marker));
    }
}

void Projector::project_path_splits() {
    // A case split on a runtime path is proof syntax in runtime code too. The
    // program keeps an empty statement where it stood, and Clang is given a
    // block at the same point that resolves the subject, the labels and the
    // binders in the scope the statement sees, together with every nested split
    // and claim of its arms (SPEC.md CASE-017).
    //
    // A binder is declared as a reference obtained from a function that is
    // declared and never defined: Clang needs it only to resolve what later
    // expressions in the arm say about it, and the analysis text is never
    // compiled into code. The bridge reads the binder back as the value its
    // case exposes, never as storage.
    std::set<std::size_t> helped;
    for (std::size_t index = 0; index < syntax.path_splits.size(); ++index) {
        const PathCaseSplit& split = syntax.path_splits[index];
        projection.runtime_lowerings.push_back(RuntimeLowering{split.span, erased_split(stream, split)});

        const std::string function_suffix =
            std::to_string(split.function_index) + (options.unit_key.empty() ? "" : "_" + options.unit_key);
        const std::string completes = options.generated_prefix + "split_completes_" + function_suffix;
        const std::string binder_type = options.generated_prefix + "split_type_" + function_suffix;
        const std::string binder_value = options.generated_prefix + "split_value_" + function_suffix;
        // Decomposing needs the subject's type complete, as a member access
        // would. Asking for `sizeof` in a SFINAE context instantiates a class
        // template specialization where C++ can and answers false, without an
        // error, for a type that is genuinely incomplete, which the provider
        // then refuses by name.
        if (split.function_index < syntax.verified_functions.size() && helped.insert(split.function_index).second) {
            const VerifiedFunction& verified = syntax.verified_functions[split.function_index];
            // The helpers stand before the declaration, its header, specifiers
            // and attributes included, none of which is about them.
            const std::size_t before =
                verified.template_header.length != 0 ? verified.template_header.offset : verified.declaration_offset;
            std::string declared = "\n";
            declared += line_directive(verified.function_location.line, verified.function_location.file);
            // Inside a class the helpers are members. One of a class template
            // may not reuse the name of the class's parameter (C++
            // [temp.local]), so theirs has a generated name. The function is a
            // static one, so that a static member function's split resolves it
            // without an object.
            const std::string subject = options.generated_prefix + "subject";
            const std::string header = "template<class " + subject + "> ";
            declared.append("template<class ").append(subject).append(", class = void> struct ").append(completes);
            declared.append(" { static constexpr bool value = false; }; ")
                .append(header)
                .append("struct ")
                .append(completes);
            declared.append("<").append(subject).append(", decltype(void(sizeof(").append(subject).append(")))>");
            declared.append(" { static constexpr bool value = true; }; ")
                .append(header)
                .append("struct ")
                .append(binder_type);
            declared.append(" { using type = ").append(subject).append("; }; ").append(header);
            if (verified.member)
                declared += "static ";
            declared.append(subject).append("& ").append(binder_value).append("();\n");
            declared += resume_at(stream, before);
            edits.push_back(Edit{source::ByteSpan{before, 0}, std::move(declared)});
        }

        const std::string& file = split.statement.location.file;
        std::size_t next_claim = 0;
        Generated replacement;
        const auto emit_split = [&](auto&& self, const ProofStatement& statement, const std::string& marker,
                                    const std::vector<std::uint32_t>& route) -> void {
            projection.path_splits.push_back(
                PathSplitMarker{marker, index, route, split.function_index, statement.location});
            replacement += "{\n";
            replacement += line_directive(statement.location.line, file);
            if (statement.location.column > 1) {
                replacement += std::string(statement.location.column - 1, ' ');
            }
            replacement += "[[maybe_unused]] bool ";
            replacement += marker;
            replacement += " = true;\n[[maybe_unused]] decltype(auto) ";
            replacement += marker;
            replacement += "_subject = (";
            replacement += at_written_position(stream, statement.proposition);
            replacement += ");\nstatic_assert(";
            replacement += completes;
            replacement += "<decltype(";
            replacement += marker;
            replacement += "_subject)>::value || true);\n";
            for (std::size_t arm = 0; arm < statement.arms.size(); ++arm) {
                if (statement.arms[arm].keyword_label) {
                    continue;
                }
                replacement += "[[maybe_unused]] decltype(auto) ";
                replacement += marker;
                replacement += "_label_";
                replacement += std::to_string(arm);
                replacement += " = (";
                replacement += at_written_position(stream, statement.arms[arm].label);
                replacement += ");\n";
            }
            std::uint32_t nested = 0;
            for (std::size_t position = 0; position < statement.arms.size(); ++position) {
                const ProofArm& arm = statement.arms[position];
                replacement += "{\n[[maybe_unused]] bool ";
                replacement += marker;
                replacement += "_arm_";
                replacement += std::to_string(position);
                replacement += " = true;\n";
                for (std::size_t binding = 0; binding < arm.binders.size(); ++binding) {
                    std::string key = marker;
                    key += "_binding_";
                    key += std::to_string(position);
                    key += "_";
                    key += std::to_string(binding);
                    const auto known = options.binding_types.find(key);
                    std::string type = "typename ";
                    type += binder_type;
                    type += "<";
                    type += known == options.binding_types.end() ? "int" : known->second;
                    type += ">::type";
                    projection.binding_probes.push_back(BindingProbe{std::move(key), marker, arm.spelling, binding,
                                                                     statement.kind == ProofStatementKind::Decompose,
                                                                     arm.location});
                    replacement += line_directive(arm.location.line, file);
                    replacement += "[[maybe_unused]] ";
                    replacement += type;
                    replacement += "& ";
                    replacement += arm.binders[binding];
                    replacement += " = ";
                    replacement += binder_value;
                    replacement += "<";
                    replacement += type;
                    replacement += ">();\n";
                }
                for (std::size_t written = 0; written < arm.statements.size(); ++written) {
                    const ProofStatement& inner = arm.statements[written];
                    if (inner.kind == ProofStatementKind::Contradiction) {
                        if (next_claim < split.claims.size()) {
                            const std::size_t claim = split.claims[next_claim++];
                            replacement +=
                                claim_block(claim_marker(claim), syntax.path_contradictions[claim].statement);
                        }
                        continue;
                    }
                    std::vector<std::uint32_t> inner_route = route;
                    inner_route.push_back(static_cast<std::uint32_t>(position));
                    inner_route.push_back(static_cast<std::uint32_t>(written));
                    self(self, inner, marker + "_nested_" + std::to_string(nested++), inner_route);
                }
                replacement += "}\n";
            }
            replacement += "}\n";
        };
        emit_split(emit_split, split.statement,
                   options.generated_prefix + "split_" + std::to_string(index) +
                       (options.unit_key.empty() ? "" : "_" + options.unit_key),
                   {});
        replacement += directives_within(stream, split.span);
        replacement += resume_at(stream, split.span.end());
        edits.push_back(generated_edit(split.span, std::move(replacement)));
    }
}

void Projector::project_explicit_instantiations() {
    // An explicit instantiation instantiates a body in this unit, which is found
    // by the contract it names, whatever instantiates it
    // (clang/src/instantiations.cpp). Clang's cursor API exposes no cursor for
    // the instantiation itself, so nothing would read the template arguments
    // written in it, among which a refinement is refused as it is wherever else
    // a specialization is named (SPEC.md STDMODEL-020). A reference to the
    // specialization states them where they are read.
    //
    // The reference is an edit, so it exists only in the analysis text. The
    // runtime text keeps the instantiation the author wrote and gains nothing,
    // which is what keeps this out of the emitted program (AGENTS.md 16).
    for (std::size_t index = 0; index < syntax.explicit_instantiations.size(); ++index) {
        const ExplicitInstantiation& instantiation = syntax.explicit_instantiations[index];
        // Only an instantiation of a function template this unit marked
        // verified needs the edge, and only such a unit has opted into C++L.
        // An ordinary C++ program's instantiations are left exactly as written,
        // so nothing about them depends on this recognition (AGENTS.md 2).
        const bool verified_here =
            std::ranges::any_of(syntax.verified_functions, [&](const VerifiedFunction& candidate) {
                // A member is left out: its name may have no access here, where
                // C++ lets an explicit instantiation state it all the same.
                return candidate.templated() && !candidate.explicit_specialization && !candidate.member &&
                       candidate.function_name == instantiation.function_name;
            });
        if (!verified_here || !instantiation.states_arguments) {
            continue;
        }
        const std::string name = options.generated_prefix + "instantiate_" + std::to_string(index) +
                                 (options.unit_key.empty() ? "" : "_" + options.unit_key);
        Generated reference;
        reference += "\n";
        reference += line_directive(instantiation.location.line, instantiation.location.file);
        reference += "[[maybe_unused]] static ";
        reference += instantiation.before_name.empty()
                         ? "auto " + name
                         : instantiation.before_name + "(*" + name + ") " + instantiation.after_name;
        reference += " = &";
        reference += at_written_position(stream, instantiation.id_expression);
        reference += ";";
        reference += resume_at(stream, instantiation.insertion_offset);
        edits.push_back(generated_edit(source::ByteSpan{instantiation.insertion_offset, 0}, std::move(reference)));
    }
}

} // namespace cppl::frontend
