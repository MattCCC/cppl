// Projecting Laws, proofs and the contracts of verified functions.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/line_directive.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/profile.hpp"
#include "formal_projection.hpp"
#include "indexed_binders.hpp"
#include "projector.hpp"
#include "template_headers.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend {

using detail::projector::at_written_position;
using detail::projector::blank;
using detail::projector::Edit;
using detail::projector::FormalScopes;
using detail::projector::Generated;
using detail::projector::generated_edit;
using detail::projector::PlaceholderName;
using detail::projector::Projector;
using detail::projector::resume_at;
using detail::projector::spelled_tokens;

namespace {

using source::line_directive;

// The type `result` has: the verified function's return type as written, or
// the trailing return type where one is, without the ordinary decl-specifiers
// written among it, `static` or `inline` say, which belong to the declaration
// and not to its type (SPEC.md WORD-015, GRAMMAR.md 43).
// Each is replaced by a space, so the tokens either side of it stay apart.
// `spelled` is the type's tokens, as `spelled_tokens` spells them.
struct ResultType {
    Generated text;
    std::string spelled;
};

ResultType result_type(const TokenStream& stream, const VerifiedFunction& verified) {
    ResultType type;
    const auto keep = [&](const source::ByteSpan& piece) {
        type.text.copy(stream, piece);
        const std::string tokens = spelled_tokens(stream, piece);
        if (!tokens.empty()) {
            type.spelled += type.spelled.empty() ? tokens : " " + tokens;
        }
    };
    // A trailing return type is the type: the `auto` before the name only
    // says that one follows.
    if (verified.trailing_return.length != 0) {
        keep(verified.trailing_return);
        return type;
    }
    std::size_t from = verified.return_type.offset;
    for (const source::ByteSpan& specifier : verified.declaration_specifiers) {
        keep(source::ByteSpan{from, specifier.offset - from});
        type.text += " ";
        from = specifier.end();
    }
    keep(source::ByteSpan{from, verified.return_type.end() - from});
    return type;
}

} // namespace

// The parameters `written` states, each default argument left out, each
// dependent type replaced by its carrier and each placeholder by the type
// parameter it stands for. Everything kept is copied from the scanned text,
// comments and attributes included. A dependent type, a placeholder or a default
// past the end of `written` belongs to a parameter it does not state.
Generated Projector::formal_parameters(source::ByteSpan written,
                                       const std::vector<detail::DependentParameterProjection>& dependent,
                                       const std::vector<source::ByteSpan>& defaults) const {
    struct Cut {
        source::ByteSpan span;
        std::string_view replacement;
    };
    std::vector<Cut> cuts;
    const auto components =
        detail::collection_arguments(stream, written, {false, &syntax, options.generated_prefix, options.unit_key});
    cuts.reserve(dependent.size() + placeholders.size() + defaults.size());
    for (const auto& component : components)
        cuts.push_back({component.span, component.replacement});
    for (const auto& parameter : dependent)
        cuts.push_back({parameter.type_span, parameter.carrier});
    for (const auto& placeholder : placeholders)
        cuts.push_back({placeholder.span, placeholder.name});
    for (const auto& value : defaults)
        cuts.push_back({value, {}});
    std::ranges::sort(cuts, {}, [](const Cut& cut) { return cut.span.offset; });
    Generated result;
    auto cursor = written.offset;
    for (const auto& [span, replacement] : cuts) {
        if (span.offset >= written.end())
            break;
        if (span.offset < cursor || span.length > written.end() - span.offset)
            return {}; // malformed projection is not a usable C++ declaration
        result.copy(stream, {cursor, span.offset - cursor});
        if (!replacement.empty()) {
            result += replacement;
            result += " ";
        }
        cursor = span.end();
    }
    result.copy(stream, {cursor, written.end() - cursor});
    return result;
}

// Each membership is stated over the parameters its type is written after and
// the value it binds, under a name the program cannot have written. A name the
// index spells is then looked up as C++ looks it up there: an earlier parameter
// where one has it, and otherwise whatever the enclosing scopes declare, never
// the parameter being declared or one after it (SPEC.md DEP-006). `lists` gets
// the parameter list of each probe.
Generated Projector::dependent_parameter_probes(source::ByteSpan written,
                                                const std::vector<detail::DependentParameterProjection>& dependent,
                                                const std::vector<source::ByteSpan>& defaults, std::string_view suffix,
                                                std::uint32_t end_line, std::vector<MembershipProbe>& names,
                                                std::vector<std::string>* lists) {
    Generated probes;
    for (const auto& parameter : dependent) {
        auto name = options.generated_prefix + "dependent_parameter_" + std::string(suffix) + "_" +
                    std::to_string(names.size());
        Generated parameters =
            formal_parameters({written.offset, parameter.name_span.offset - written.offset}, dependent, defaults);
        parameters += " " + detail::bound_value_name({false, &syntax, options.generated_prefix, options.unit_key});
        probes +=
            emit(name, parameters, {}, parameter.location, end_line, nullptr, nullptr, false, &parameter.membership);
        names.push_back({std::move(name), parameter.location});
        if (lists != nullptr)
            lists->push_back(parameters.text);
    }
    return probes;
}

void Projector::project_laws(const FormalScopes& formal) {
    for (std::size_t index = 0; index < syntax.laws.size(); ++index) {
        const LawDeclaration& law = syntax.laws[index];
        blank(projection.runtime, law.range.span, stream);

        const Clause* proposition = law.proposition();
        if (proposition == nullptr) {
            continue;
        }

        // A Law of a class is a `const` member of it, stating its proposition
        // of the object it is called on (class_laws.cpp).
        implicit_object = law.owner.has_value();
        body_directives = formal.law_directives[index];
        const std::vector<std::string_view> applied = class_laws(law.owner, law.range.span.offset);

        SpecificationFunction projected{law.name, index, {}};
        const auto dependent = detail::dependent_parameters(
            stream, law.parameters, {false, &syntax, options.generated_prefix, options.unit_key});
        const auto parameters = formal_parameters(law.parameters, dependent);
        Generated replacement =
            emit(implicit_object ? class_law_name(law.name) : law.name, parameters, proposition->expression,
                 law.keyword_location, law.end_line, &projected.analysis_offset, &projected.proposition_probe);
        const auto suffix = "law_" + std::to_string(index) + (options.unit_key.empty() ? "" : "_" + options.unit_key);
        replacement += dependent_parameter_probes(law.parameters, dependent, {}, suffix, law.end_line,
                                                  projected.dependent_parameters);

        // A precondition is a specification expression of the Law's own
        // parameters, so it is projected exactly like the conclusion, under a
        // generated name: the Law's name states what the Law concludes.
        if (const Clause* premise = law.premise(); premise != nullptr) {
            projected.premise_name = options.generated_prefix + "premise_" + std::to_string(index) +
                                     (options.unit_key.empty() ? "" : "_" + options.unit_key);
            replacement +=
                emit(projected.premise_name, parameters, premise->expression, premise->location, law.end_line);
            for (const Clause& further : law.clauses) {
                if (further.kind == ClauseKind::Expects && &further != premise) {
                    std::string name =
                        projected.premise_name + "_" + std::to_string(projected.further_premise_names.size() + 1);
                    replacement += emit(name, parameters, further.expression, further.location, law.end_line);
                    projected.further_premise_names.push_back(std::move(name));
                }
            }
        }

        if (implicit_object) {
            // The name of the Law's own function stands before everything the
            // Law writes, so naming other laws there moves it nowhere.
            replacement = in_class_scope(naming_class_laws(replacement, applied, law.keyword_location), law.range.span);
        } else {
            replacement = in_formal_scope(formal.laws[index], replacement, law.range.span);
            projected.analysis_offset += formal.laws[index].size();
        }
        edits.push_back(
            generated_edit(law.range.span, std::move(replacement), projection.specification_functions.size()));
        projection.specification_functions.push_back(std::move(projected));
    }
    implicit_object = false;
    body_directives.clear();
}

void Projector::project_proofs(const FormalScopes& formal) {
    // An instantiation argument is an ordinary C++ expression written in the
    // proof's own scope, so it is projected as a function returning it. The
    // deduced return type is the type Clang gives the expression, with no
    // conversion imposed on the way out.
    const auto emit_expression = [this](std::string_view name, const Generated& parameters,
                                        const source::ByteSpan& expression) {
        Generated head;
        head += declaration_prefix() + "decltype(auto) ";
        head += name;
        head += "(";
        head += parameters;
        head += ")" + probe_qualifier() + " { " + body_directives + "return (";
        head += at_written_position(stream, expression);
        head += "); }\n";
        return head;
    };

    for (std::size_t index = 0; index < syntax.proofs.size(); ++index) {
        const ProofDeclaration& proof = syntax.proofs[index];
        blank(projection.runtime, proof.range.span, stream);

        // A proof of a class is stated of the object its `const` members are
        // called on, as a Law of it is (class_laws.cpp).
        implicit_object = proof.owner.has_value();
        body_directives = formal.proof_directives[index];
        const std::vector<std::string_view> applied = class_laws(proof.owner, proof.range.span.offset);
        const auto naming_laws = [&](const Generated& stated) {
            return naming_class_laws(stated, applied, proof.keyword_location);
        };

        const std::string suffix = std::to_string(index) + (options.unit_key.empty() ? "" : "_" + options.unit_key);

        ProofFunction projected;
        projected.name = options.generated_prefix + "proof_" + suffix;
        projected.proof_index = index;

        Generated replacement;
        // CXX-003, CXX-004. Emit the helpers once, at the first split
        // (including one nested in a let). A proof without a split needs
        // neither their templates nor their C++11 syntax.
        std::string binding_helper;
        std::string completion_helper;
        const auto ensure_case_helpers = [&] {
            if (!binding_helper.empty())
                return;
            binding_helper = options.generated_prefix + "binding_type_" + suffix;
            replacement += "template<class T> struct " + binding_helper + " { using type = T; };\n";
            // A reference alone does not instantiate a template specialization.
            // Ask for sizeof in a SFINAE context so a genuinely incomplete
            // subject is still refused by name by the provider (SPEC.md 20.4).
            completion_helper = options.generated_prefix + "completes_" + suffix;
            replacement += "template<class F, class = void> struct ";
            replacement += completion_helper;
            replacement += " { static constexpr bool value = false; };\n";
            replacement += implicit_object ? "template<class R, class C, class... A> struct "
                                           : "template<class R, class... A> struct ";
            replacement += completion_helper;
            replacement += implicit_object ? "<R (C::*)(A...) const" : "<R (*)(A...)";
            replacement += ", decltype(void(sizeof(R)))> { static constexpr bool value = true; };\n";
        };
        if (implicit_object) {
            projected.object_probe = options.generated_prefix + "object_" + suffix;
            replacement += line_directive(proof.keyword_location.line, proof.keyword_location.file);
            replacement += declaration_prefix() + "bool " + projected.object_probe + "()" + probe_qualifier() +
                           " { return true; }\n";
        }
        const auto dependent = detail::dependent_parameters(
            stream, proof.parameters, {false, &syntax, options.generated_prefix, options.unit_key});
        const auto proof_parameters = formal_parameters(proof.parameters, dependent);
        replacement += naming_laws(
            emit(projected.name, proof_parameters, proof.proposition, proof.keyword_location, proof.end_line));
        replacement += naming_laws(dependent_parameter_probes(proof.parameters, dependent, {}, "proof_" + suffix,
                                                              proof.end_line, projected.dependent_parameters));

        const auto emit_steps = [&](auto&& self, const std::vector<ProofStatement>& statements,
                                    Generated parameters) -> void {
            for (const ProofStatement& statement : statements) {
                const auto expression_probe = [&](const source::ByteSpan& span, const source::SourceLocation& at,
                                                  std::vector<std::string>& names, std::string_view kind) {
                    std::string name =
                        options.generated_prefix + std::string(kind) + suffix + "_" + std::to_string(names.size());
                    Generated probe;
                    probe += line_directive(at.line, proof.keyword_location.file);
                    probe += emit_expression(name, parameters, span);
                    probe += line_directive(proof.end_line, proof.keyword_location.file);
                    replacement += naming_laws(probe);
                    names.push_back(std::move(name));
                };
                if (statement.kind == ProofStatementKind::Cases || statement.kind == ProofStatementKind::Decompose) {
                    ensure_case_helpers();
                    expression_probe(statement.proposition, statement.location, projected.case_names, "case_");
                    const std::string subject_probe = projected.case_names.back();
                    if (implicit_object) {
                        // Inside a class the probe's deduced type is known only
                        // once the class is complete, which it is in the body of
                        // a member declared after it.
                        replacement += "[[maybe_unused]] static bool ";
                        replacement += options.generated_prefix;
                        replacement += "completed_";
                        replacement += suffix;
                        replacement += "_";
                        replacement += std::to_string(projected.case_names.size());
                        replacement += "() { return ";
                        replacement += completion_helper;
                        replacement += "<decltype(&";
                        replacement += proof.owner->name;
                        replacement += "::";
                        replacement += subject_probe;
                        replacement += ")>::value; }\n";
                    } else {
                        replacement += "static_assert(";
                        replacement += completion_helper;
                        replacement += "<decltype(&";
                        replacement += subject_probe;
                        replacement += ")>::value || true);\n";
                    }
                    for (const ProofArm& arm : statement.arms) {
                        // A label that is a C++ expression is resolved by Clang,
                        // like every other expression a proof mentions. A
                        // reserved label names a state that has no expression,
                        // so there is nothing to resolve.
                        if (!arm.keyword_label)
                            expression_probe(arm.label, arm.location, projected.case_names, "case_");
                        Generated scoped = parameters;
                        for (std::size_t binding = 0; binding < arm.binders.size(); ++binding) {
                            const std::string key = options.generated_prefix + "binding_" + suffix + "_" +
                                                    std::to_string(projection.binding_probes.size());
                            projection.binding_probes.push_back({key, subject_probe, arm.spelling, binding,
                                                                 statement.kind == ProofStatementKind::Decompose,
                                                                 arm.location});
                            if (!scoped.empty())
                                scoped += ", ";
                            const auto known = options.binding_types.find(key);
                            const std::string type = known == options.binding_types.end() ? "int" : known->second;
                            // Reference parameters ask Clang to resolve expressions without
                            // requiring a copy, move, default constructor or runtime object.
                            scoped += "typename ";
                            scoped += binding_helper;
                            scoped += "<";
                            scoped += type;
                            scoped += ">::type &";
                            scoped += arm.binders[binding];
                        }
                        self(self, arm.statements, scoped);
                    }
                    continue;
                }
                // `induction x { ... }` (GRAMMAR.md 5.8). The subject is resolved
                // by Clang like a case subject, so an undeclared name is Clang's
                // error at the statement. An arm's binder, the predecessor in
                // `successor(pred)`, is declared with the subject's own type:
                // `decltype` of a parameter is its declared type, so nothing is
                // converted on the way. Which labels and binders are admitted is
                // the principle's business, decided in elaboration.
                if (statement.kind == ProofStatementKind::Induction) {
                    ensure_case_helpers();
                    expression_probe(statement.proposition, statement.location, projected.case_names, "case_");
                    for (const ProofArm& arm : statement.arms) {
                        Generated scoped = parameters;
                        for (const std::string& binder : arm.binders) {
                            if (!scoped.empty())
                                scoped += ", ";
                            scoped += "typename ";
                            scoped += binding_helper;
                            scoped += "<decltype(";
                            scoped += at_written_position(stream, statement.proposition);
                            scoped += ")>::type ";
                            scoped += binder;
                        }
                        self(self, arm.statements, scoped);
                    }
                    continue;
                }
                // `let s : @D = init;` binds a value and states no proposition;
                // its place in the assumption list has no probe. `init` is
                // probed like an argument, a function `<probe>_type` of one
                // parameter of type `D` beside it gives elaboration the type to
                // compare, and every later statement of the block declares `s`
                // as a parameter of type `D`, which elaboration reads as `init`
                // (SPEC.md PROOF-019).
                if (statement.kind == ProofStatementKind::Let && statement.proposition.length != 0 &&
                    stream.spelling(statement.proposition).starts_with('@')) {
                    projected.assumption_names.emplace_back();
                    if (statement.body_span.length != 0)
                        continue;
                    ensure_case_helpers();
                    Generated declared;
                    declared += "typename " + binding_helper + "<";
                    declared += at_written_position(stream, statement.proposition);
                    declared += ">::type & ";
                    expression_probe(statement.value, statement.value_location, projected.argument_names, "argument_");
                    Generated witness = declared;
                    witness += options.generated_prefix + "value";
                    Generated probe;
                    probe += line_directive(statement.value_location.line, proof.keyword_location.file);
                    probe += declaration_prefix() + "decltype(auto) " + projected.argument_names.back() + "_type(";
                    probe += witness;
                    probe += ")" + probe_qualifier() + " { return (" + options.generated_prefix + "value); }\n";
                    probe += line_directive(proof.end_line, proof.keyword_location.file);
                    replacement += naming_laws(probe);
                    if (!parameters.empty())
                        parameters += ", ";
                    parameters += declared;
                    parameters += at_written_position(stream, statement.reference_span);
                    continue;
                }
                for (const ProofArgument& argument : statement.arguments)
                    expression_probe(argument.span, argument.location, projected.argument_names, "argument_");
                if (statement.kind != ProofStatementKind::Assume && statement.kind != ProofStatementKind::Let)
                    continue;
                // `let h = e;` states no proposition: it is the one `e`
                // establishes, computed from the evidence (SPEC.md PROOF-018).
                if (statement.kind == ProofStatementKind::Let && statement.proposition.length == 0)
                    continue;
                std::string name = options.generated_prefix + "assumption_" + suffix + "_" +
                                   std::to_string(projected.assumption_names.size());
                if (detail::contains_formal_syntax(stream, statement.proposition)) {
                    replacement += naming_laws(
                        emit(name, parameters, statement.proposition, statement.proposition_location, proof.end_line));
                } else {
                    Generated probe;
                    probe += line_directive(statement.proposition_location.line, proof.keyword_location.file);
                    probe += emit_expression(name, parameters, statement.proposition);
                    probe += line_directive(proof.end_line, proof.keyword_location.file);
                    replacement += naming_laws(probe);
                }
                projected.assumption_names.push_back(std::move(name));
                // A `let` body is read after the proposition it proves, so its
                // probes follow that proposition's in every list.
                if (statement.kind == ProofStatementKind::Let)
                    self(self, statement.body, parameters);
            }
        };
        emit_steps(emit_steps, proof.statements, proof_parameters);

        edits.push_back(generated_edit(
            proof.range.span, implicit_object ? in_class_scope(replacement, proof.range.span)
                                              : in_formal_scope(formal.proofs[index], replacement, proof.range.span)));
        projection.proof_functions.push_back(std::move(projected));
    }
    implicit_object = false;
    body_directives.clear();
}

// The declarations that name `probes` inside the body of `verified`, each
// taking one's address into an unused variable: it calls nothing, the bridge
// passes over it, and the runtime text never sees it. A probe that is itself a
// template is named at `arguments`, and a member's through its class, whose own
// name inside a class template is the specialization being instantiated.
std::string Projector::forced_probes(const VerifiedFunction& verified, const std::vector<std::string>& probes,
                                     const std::optional<std::string>& arguments,
                                     const source::SourceLocation& at) const {
    std::string forced = "\n";
    forced += line_directive(at.line, at.file);
    const std::string scope = verified.member ? verified.class_name + "::" : std::string();
    for (const std::string& probe : probes) {
        forced.append("[[maybe_unused]] auto ").append(options.generated_prefix).append("force_");
        forced.append(probe).append(" = &").append(scope);
        if (templated()) {
            forced += verified.member ? "template " : "";
            forced += probe + "<" + arguments.value_or(std::string()) + ">";
        } else {
            forced += probe;
        }
        forced += "; ";
    }
    return forced;
}

void Projector::project_contracts() {
    // Export blocks have namespace scope, but a namespace-scope function
    // with internal linkage cannot be exported. Only the analysis projection
    // contains probes. Keep member probes under their ordinary class rules.
    const auto& tokens = stream.tokens();
    std::size_t scanned = 0;
    std::size_t nesting = 0;
    std::size_t exporting = 0;
    // A contract is not C++, so it leaves both texts. What Clang is given
    // instead is an ordinary function per clause, emitted after the body so
    // that everything the contract can name is already declared. The
    // postcondition takes one parameter more than the function does: `result`,
    // of the declared return type.
    for (std::size_t index = 0; index < syntax.verified_functions.size(); ++index) {
        const VerifiedFunction& verified = syntax.verified_functions[index];
        while (scanned < tokens.size() && tokens[scanned].span.offset < verified.keyword.offset) {
            if (tokens[scanned].is_punctuator("{")) {
                ++nesting;
                if (scanned && tokens[scanned - 1].is_identifier("export"))
                    exporting = nesting;
            } else if (tokens[scanned].is_punctuator("}") && nesting) {
                if (exporting == nesting)
                    exporting = 0;
                --nesting;
            }
            ++scanned;
        }
        exported_probe = exporting && !verified.member;
        blank(projection.runtime, verified.keyword, stream);
        blank(projection.runtime, verified.clause_region, stream);
        for (const auto& request : verified.memory_requests) {
            if (options.profile != source::MemoryProfile::Ordinary) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.severity = diagnostics::Severity::Error;
                diagnostic.category = diagnostics::Category::UnsupportedSemantics;
                diagnostic.location = request.access.location;
                diagnostic.message = "the memory safety profile cannot certify a trusted memory request";
                projection.diagnostics.push_back(std::move(diagnostic));
            }
            blank(projection.runtime, request.erased, stream);
            edits.push_back(
                Edit{request.erased, projection.runtime.substr(request.erased.offset, request.erased.length)});
        }
        edits.push_back(Edit{verified.keyword, std::string(verified.keyword.length, ' ')});
        edits.push_back(Edit{verified.clause_region,
                             projection.runtime.substr(verified.clause_region.offset, verified.clause_region.length)});

        // A return type left to deduction is the one Clang deduced. Until it is
        // known `result` has no type, so the postcondition is left out, and the
        // projection only asks Clang which type it is (analyze.cpp).
        const auto deduced = options.deduced_results.find(index);
        const bool undeduced = verified.deduced_result.length != 0 && deduced == options.deduced_results.end() &&
                               !options.void_functions.contains(index);
        const Clause* postcondition = undeduced ? nullptr : verified.postcondition();

        // Every probe for this function is declared under the function's own
        // template header, so a clause naming a template parameter resolves.
        // Where the body names the probes, each is declared before the function
        // with the header's default arguments, which its definition then may not
        // repeat. A member needs no such declaration: a body sees every member
        // of its class.
        const bool defines = verified.body_open != 0;
        const std::string suffix = std::to_string(index) + (options.unit_key.empty() ? "" : "_" + options.unit_key);
        const std::string placeholder_stem = options.generated_prefix + "auto_" + suffix;
        placeholders.clear();
        const detail::templates::Header header =
            verified.templated()
                ? introduce_placeholders(verified.placeholders, verified.suffix, verified.template_header,
                                         verified.declaration_offset, placeholder_stem, placeholders)
                : detail::templates::Header{};
        // Where the declaration begins, its header included.
        const std::size_t opening =
            verified.template_header.length != 0 ? verified.template_header.offset : verified.declaration_offset;

        template_header = defines && !verified.member ? header.defined : header.declared;
        template_parameters = verified.templated() && !verified.explicit_specialization;
        // A member with an explicit object parameter has no implicit object:
        // its probes are static members taking the object as the parameter it
        // is, without the `this` that only a member function's own declaration
        // may write (SPEC.md CLASS-003, CLASS-012).
        implicit_object = verified.member && !verified.static_member && verified.explicit_object.length == 0;
        static_probe = verified.member && !implicit_object;
        const source::ByteSpan probe_span =
            verified.explicit_object.length == 0
                ? verified.parameters
                : source::ByteSpan{verified.explicit_object.end(),
                                   verified.parameters.end() - verified.explicit_object.end()};

        std::string_view parameters = stream.spelling(probe_span);
        const std::size_t first = parameters.find_first_not_of(" \t\r\n");
        const std::size_t last = parameters.find_last_not_of(" \t\r\n");
        if (first != std::string_view::npos && parameters.substr(first, last - first + 1) == "void") {
            parameters = {};
        }
        const bool has_parameters = parameters.find_first_not_of(" \t\r\n") != std::string_view::npos;
        // Every probe declares the parameters without their default arguments,
        // which a call relying on one evaluates where it is made (SPEC.md
        // R.16); the function's own declaration keeps them.
        Generated parameter_list;
        const detail::DefaultArguments defaults =
            parameters.empty() ? detail::DefaultArguments{} : detail::default_arguments(stream, probe_span);
        if (!parameters.empty()) {
            if (defaults.ambiguous.has_value()) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.severity = diagnostics::Severity::Error;
                diagnostic.category = diagnostics::Category::UnsupportedSemantics;
                diagnostic.location = *defaults.ambiguous;
                diagnostic.message = "a default argument of verified function '" + verified.function_name +
                                     "' is not delimited: a comma after a '<' it leaves open may separate the "
                                     "parameters or the arguments of a template-id, which only lookup decides";
                diagnostic.notes.push_back(
                    {"parenthesize the default argument, so the parameter it belongs to ends where it does",
                     *defaults.ambiguous});
                projection.diagnostics.push_back(std::move(diagnostic));
            }
            parameter_list = formal_parameters(probe_span, {}, defaults.spans);
        }
        const std::vector<detail::DependentParameterProjection> dependent_inputs = detail::dependent_parameters(
            stream, probe_span, {false, &syntax, options.generated_prefix, options.unit_key}, true);
        if (!dependent_inputs.empty()) {
            auto runtime = canonical_dependent_parameters(stream, syntax, verified);
            bool exact = runtime.size() == dependent_inputs.size();
            for (std::size_t i = 0; exact && i < runtime.size(); ++i)
                exact = runtime[i].span == dependent_inputs[i].type_span &&
                        !detail::projector::lowering_moves_columns(stream, runtime[i].span, runtime[i].text);
            if (!exact) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.severity = diagnostics::Severity::Error;
                diagnostic.category = diagnostics::Category::UnsupportedSemantics;
                diagnostic.location = verified.function_location;
                diagnostic.message = "a dependent parameter type does not have a canonical column-preserving carrier";
                projection.diagnostics.push_back(std::move(diagnostic));
                continue;
            }
            for (std::size_t i = 0; i < runtime.size(); ++i) {
                projection.runtime_lowerings.push_back(std::move(runtime[i]));
                // The carrier is spelled differently from the type it stands for,
                // so what follows it is put back at its written position.
                edits.push_back(
                    Edit{dependent_inputs[i].type_span,
                         dependent_inputs[i].carrier + resume_at(stream, dependent_inputs[i].type_span.end())});
            }
            parameter_list = formal_parameters(probe_span, dependent_inputs, defaults.spans);
        }

        Generated result_parameter;
        if (has_parameters) {
            result_parameter += parameter_list;
            result_parameter += ", ";
        }
        ResultType declared_result = result_type(stream, verified);
        if (deduced != options.deduced_results.end()) {
            declared_result = ResultType{};
            declared_result.text += deduced->second;
            declared_result.spelled = deduced->second;
        }
        const auto dependent =
            detail::dependent_result(stream, verified, {false, &syntax, options.generated_prefix, options.unit_key});
        if (dependent) {
            const auto runtime = canonical_dependent_result(stream, syntax, verified);
            if (!runtime || runtime->span != dependent->type_span ||
                detail::projector::lowering_moves_columns(stream, runtime->span, runtime->text)) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.severity = diagnostics::Severity::Error;
                diagnostic.category = diagnostics::Category::UnsupportedSemantics;
                diagnostic.location = dependent->location;
                diagnostic.message = "dependent return type does not have a canonical column-preserving carrier";
                projection.diagnostics.push_back(std::move(diagnostic));
                continue;
            }
            projection.runtime_lowerings.push_back(*runtime);
            // Analysis has the independent carrier declared at the family's
            // own lexical site. Its use has no zero-index refinement attached.
            edits.push_back(
                Edit{dependent->type_span, dependent->carrier + resume_at(stream, dependent->type_span.end())});
            declared_result = ResultType{};
            declared_result.text += dependent->carrier;
            declared_result.spelled = dependent->carrier;
        }
        const bool void_result = verified.constructor || verified.destructor || undeduced ||
                                 options.void_functions.contains(index) || declared_result.spelled == "void";
        if (void_result) {
            result_parameter = parameter_list;
        } else {
            result_parameter += declared_result.text;
            result_parameter += " result";
        }

        ContractFunctions projected;
        projected.function_index = index;
        projected.postcondition_name = options.generated_prefix + "ensures_" + suffix;

        // Absence of an explicit ensures is legal only when elaboration resolves
        // a refined result. Membership supplies the actual postcondition there.
        Generated replacement;
        // A clause that is a formal proposition, `a -> b` or a membership, is
        // stated by a proposition probe of its own: each one's parameters, in
        // the order the probes are emitted.
        const std::size_t first_proposition = projection.proposition_probes.size();
        std::vector<std::string> proposition_parameters;
        const auto stated_over = [&](const Generated& parameters_of_probe) {
            if (first_proposition + proposition_parameters.size() < projection.proposition_probes.size()) {
                proposition_parameters.push_back(parameters_of_probe.text);
            }
        };
        if (postcondition != nullptr) {
            // Each `ensures` clause is a probe of its own, in source order
            // (SPEC.md CONTRACT-024).
            for (const Clause& clause : verified.clauses) {
                if (clause.kind != ClauseKind::Ensures) {
                    continue;
                }
                std::string name = projected.postcondition_name;
                if (&clause != postcondition) {
                    name += "_" + std::to_string(projected.further_postcondition_names.size() + 1);
                }
                Generated probe = emit(name, result_parameter, clause.expression, clause.location,
                                       verified.body_end_line, nullptr, nullptr, true);
                stated_over(result_parameter);
                // Each entry value the postcondition writes is written for Clang
                // as `$ol(...)`, never as a call of whatever `old` is visible
                // (SPEC.md 11.4, WORD-001; entry_values.cpp). The probe copies
                // the clause once, so it writes exactly the forms the clause does;
                // a probe that did not would state some form as a call.
                const std::size_t forms = detail::projector::entry_value_forms(stream, clause.expression);
                const std::size_t written = detail::projector::snapshot_entry_values(probe.text);
                writes_entry_values = writes_entry_values || written != 0;
                if (written != forms) {
                    diagnostics::Diagnostic diagnostic;
                    diagnostic.severity = diagnostics::Severity::Error;
                    diagnostic.category = diagnostics::Category::UnsupportedSemantics;
                    diagnostic.location = clause.location;
                    diagnostic.message = "the postcondition writes " + std::to_string(forms) +
                                         " entry values 'old(...)', and its declaration for Clang states " +
                                         std::to_string(written);
                    projection.diagnostics.push_back(std::move(diagnostic));
                }
                replacement += probe;
                if (&clause != postcondition) {
                    projected.further_postcondition_names.push_back(std::move(name));
                }
            }
        } else {
            replacement += "\n" + line_directive(verified.function_location.line, verified.function_location.file) +
                           declaration_prefix() + "bool " + projected.postcondition_name + "(";
            replacement += result_parameter;
            replacement += ")" + probe_qualifier() + " { return true; }\n";
        }
        replacement +=
            dependent_parameter_probes(probe_span, dependent_inputs, defaults.spans, "contract_" + suffix,
                                       verified.body_end_line, projected.dependent_parameters, &proposition_parameters);
        if (dependent) {
            projected.dependent_result = {options.generated_prefix + "dependent_result_" + suffix, dependent->location};
            Generated bound;
            if (has_parameters) {
                bound += parameter_list;
                bound += ", ";
            }
            bound += dependent->carrier + " " +
                     detail::bound_value_name({false, &syntax, options.generated_prefix, options.unit_key});
            replacement += emit(projected.dependent_result.name, bound, {}, dependent->location, verified.body_end_line,
                                nullptr, nullptr, true, &dependent->membership);
            stated_over(bound);
        }
        for (const Clause* precondition : verified.preconditions()) {
            std::string name = options.generated_prefix + "expects_" + suffix;
            if (!projected.precondition_names.empty()) {
                name += "_" + std::to_string(projected.precondition_names.size());
            }
            replacement += emit(name, parameter_list, precondition->expression, precondition->location,
                                verified.body_end_line, nullptr, nullptr, true);
            stated_over(parameter_list);
            projected.precondition_names.push_back(std::move(name));
        }
        // Each component of a `decreases` measure is a function of the
        // parameters returning it, at the type the expression already has
        // (SPEC.md TERMINATION-004). A function template's are templates too, so
        // each specialization is owed its own descent at its own arguments.
        if (const Clause* measure = verified.measure(); measure != nullptr) {
            if (detail::contains_formal_syntax(stream, measure->expression)) {
                diagnostics::Diagnostic diagnostic;
                diagnostic.severity = diagnostics::Severity::Error;
                diagnostic.category = diagnostics::Category::UnsupportedSemantics;
                diagnostic.location = measure->location;
                diagnostic.message =
                    "a function measure is a value, and this one states a proposition: a quantifier, an "
                    "implication and 'Eq<T>(...)' have no order to descend in (SPEC.md TERMINATION-005)";
                projection.diagnostics.push_back(std::move(diagnostic));
            }
            for (const MeasureComponent& component : measure_components(stream, *measure)) {
                std::string name = options.generated_prefix + "decreases_" + suffix + "_" +
                                   std::to_string(projected.measure_names.size());
                replacement += "\n";
                // The declaration stands on the clause's line, which is what it is
                // found by; its expression is put back where it was written.
                replacement += line_directive(measure->location.line, measure->location.file);
                replacement += declaration_prefix() + "auto " + name + "(";
                replacement += parameter_list;
                replacement += ")" + probe_qualifier() + " { return (";
                replacement += at_written_position(stream, component.expression);
                replacement += "); }\n";
                projected.measure_names.push_back(std::move(name));
            }
        }

        replacement += resume_at(stream, verified.body_end);
        // Outside a constructor and a destructor a function-try-block means a
        // body whose one statement is that `try` statement: its handlers see
        // the parameters, whose lifetime ends after them, and the function
        // returns where one ends (C++ [except.pre], [except.handle]). The
        // analysis text writes that body; the program's own is unchanged. A
        // constructor's or a destructor's stays as it is written: its handlers
        // run once the object is gone, and throw the exception again.
        std::string entry;
        if (verified.function_try && !verified.constructor && !verified.destructor) {
            Generated closing;
            closing += "}";
            closing += replacement;
            replacement = std::move(closing);
            entry = "{";
        }
        edits.push_back(generated_edit(source::ByteSpan{verified.body_end, 0}, std::move(replacement)));

        // A template is instantiated only where it is used, and nothing uses the
        // probes of a function template or of a member of a class template: the
        // specializations that would carry this specialization's contract would
        // never exist. The body names each probe, a template's at its own
        // template arguments, so that instantiating the function instantiates
        // its contract with it, at the very arguments Clang substituted (SPEC.md
        // TEMPLATE-001).
        //
        // An explicit specialization, `template <>`, declares no parameters. Its
        // arguments are already fixed, so its probes are ordinary functions and
        // nothing has to be forced into existence.
        if ((templated() || verified.class_template) && (!verified.member || !verified.class_name.empty())) {
            std::vector<std::string> probes{projected.postcondition_name};
            std::ranges::copy(projected.further_postcondition_names, std::back_inserter(probes));
            std::ranges::copy(projected.precondition_names, std::back_inserter(probes));
            for (std::size_t at = first_proposition; at < projection.proposition_probes.size(); ++at) {
                probes.push_back(projection.proposition_probes[at].name);
            }
            std::ranges::copy(projected.measure_names, std::back_inserter(probes));
            // A parameter neither named nor left out cannot be written, so the
            // probes are named nowhere and elaboration finds none.
            if (defines && (!templated() || header.arguments.has_value())) {
                // A namespace-scope probe is defined after the body, so each is
                // declared before the function for the body to name.
                if (!verified.member) {
                    std::string declared = "\n";
                    declared += line_directive(verified.function_location.line, verified.function_location.file);
                    const auto declare = [&](std::string_view result, const std::string& name,
                                             const std::string& list) {
                        declared += header.declared;
                        declared += " ";
                        declared += result;
                        declared.append(" ").append(name).append("(").append(list).append("); ");
                    };
                    declare("bool", projected.postcondition_name, result_parameter.text);
                    for (const std::string& further : projected.further_postcondition_names) {
                        declare("bool", further, result_parameter.text);
                    }
                    for (const std::string& precondition : projected.precondition_names) {
                        declare("bool", precondition, parameter_list.text);
                    }
                    // A proposition's type and a measure's are deduced, so
                    // naming one instantiates its body.
                    for (std::size_t at = 0; at < proposition_parameters.size(); ++at) {
                        declare("auto", projection.proposition_probes[first_proposition + at].name,
                                proposition_parameters[at]);
                    }
                    for (const std::string& measure : projected.measure_names) {
                        declare("auto", measure, parameter_list.text);
                    }
                    declared += resume_at(stream, opening);
                    edits.push_back(Edit{source::ByteSpan{opening, 0}, std::move(declared)});
                }
                entry += forced_probes(verified, probes, header.arguments, verified.function_location);
            }
            // A definition written apart from this declaration has the body that
            // names them. Its parameters may be spelled otherwise, and stand for
            // this declaration's in their order. A header over a function whose
            // declaration has none is its class's.
            for (std::size_t at = 0; at < syntax.template_definitions.size(); ++at) {
                const TemplateDefinition& definition = syntax.template_definitions[at];
                if (defines || !defines_apart(definition, index)) {
                    continue;
                }
                std::vector<PlaceholderName> names;
                const std::optional<std::string> arguments =
                    templated()
                        ? introduce_placeholders(
                              definition.placeholders, definition.suffix,
                              verified.template_header.length != 0 ? definition.template_header : source::ByteSpan{},
                              definition.declaration_offset, placeholder_stem + "_" + std::to_string(at), names)
                              .arguments
                        : std::nullopt;
                if (templated() && !arguments.has_value()) {
                    continue;
                }
                edits.push_back(Edit{source::ByteSpan{definition.body_open, 0},
                                     forced_probes(verified, probes, arguments, verified.function_location) +
                                         resume_at(stream, definition.body_open)});
            }
        }
        if (!entry.empty()) {
            edits.push_back(
                Edit{source::ByteSpan{verified.body_open, 0}, entry + resume_at(stream, verified.body_open)});
        }
        projection.contract_functions.push_back(std::move(projected));
    }
    template_header.clear();
    template_parameters = false;
    placeholders.clear();
    implicit_object = false;
    static_probe = false;
    exported_probe = false;
}

} // namespace cppl::frontend
