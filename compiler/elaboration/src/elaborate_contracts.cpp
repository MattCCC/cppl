// Elaborating contracts and memory assumptions from projected functions.

#include "body_walks.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/elaboration/index_references.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "elaborate_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <limits>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::elaboration {

using detail::elaborator::convert_place;
using detail::elaborator::ExpressionElaborator;
using detail::elaborator::proposition_function;
using detail::elaborator::refuse_value_function;
using detail::elaborator::report;

namespace detail::elaborator {

bool refuse_value_function(const vir::Expr& stated, const source::SourceLocation& written, const std::string& subject,
                           diagnostics::Engine& engine) {
    std::set<source::RepresentationKind> models;
    collect_models(stated, models);
    const auto named = std::ranges::find_if(models, source::is_value_function);
    if (named == models.end()) {
        return false;
    }
    report(engine, diagnostics::Category::UnsupportedSemantics, written,
           subject + " calls '" + std::string(source::describe_model(*named)) +
               "', which is modeled only in a verified function's body and contract",
           "a claim of its own does not report the standard library models it rests on; state the comparison instead "
           "(SPEC.md STDOBL-043)");
    return true;
}

// Why a type is not modeled: the reason the bridge gave, such as the
// floating-point semantics a unit is compiled with not being established
// (SPEC.md FLOAT-004), or the missing verification model.
std::string unmodeled_note(const clangbridge::Type& type) {
    if (!type.representation.rejection.empty()) {
        return type.representation.rejection;
    }
    return "the resolved C++ type lacks a verification model for this use (SPEC.md CXXTYPE-001)";
}

std::optional<std::vector<vir::Parameter>> convert_parameters(const clangbridge::Function& function,
                                                              diagnostics::Engine& engine, std::string_view subject) {
    std::vector<vir::Parameter> parameters;
    for (const clangbridge::Parameter& parameter : function.parameters) {
        const std::optional<vir::Type> type = convert_type(parameter.type);
        if (!type.has_value()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, function.location,
                   std::string(subject) + " has a parameter of type '" + parameter.type.spelling +
                       "', which is not modeled",
                   unmodeled_note(parameter.type));
            return std::nullopt;
        }
        parameters.push_back(vir::Parameter{parameter.name, *type, parameter.passing});
    }
    return parameters;
}

// Whether a projected clause conjoins memory capabilities with ordinary
// predicates. Only a verified function's `expects` clause reads such a clause
// apart (SPEC.md STDMODEL-016); anywhere else its predicates alone would be
// read and the capabilities silently lost, so every other reader refuses it.
bool conjoins_capabilities(const clangbridge::Function& function) {
    return !function.capabilities.empty() && function.returned_value.has_value();
}

bool refuse_refined_object(const clangbridge::Function& function, const source::SourceLocation& written,
                           const std::string& subject, diagnostics::Engine& engine) {
    if (function.object_premises.empty()) {
        return false;
    }
    report(engine, diagnostics::Category::UnsupportedSemantics, written,
           subject + " is stated of an object with a member whose type states a refinement of the whole",
           "this implementation states no premise of that member's validity for a Law; state the Law at namespace "
           "scope over the members it names (SPEC.md LAW-006)");
    return true;
}

void report_conjoined_capabilities(diagnostics::Engine& engine, const source::SourceLocation& written,
                                   const std::string& subject) {
    report(engine, diagnostics::Category::UnsupportedSemantics, written,
           subject + " conjoins a memory capability with a predicate, which only a verified function's expects "
                     "clause may do",
           "'readable' and 'writable' state storage permission; a precondition reads them on their own channel "
           "(SPEC.md STDMODEL-016), and nothing else can");
}

} // namespace detail::elaborator

namespace {

constexpr unsigned kMaxSlotDepth = 1024;

// A postcondition is read over the parameters and then `result`, whatever the
// result type (obligations/contracts_build.cpp). A void function's probe takes
// the parameters alone, since there is no `result` to name, so a binder of a
// quantifier in its postcondition stands where `result` is read: unmoved, the
// first binder would be read as the void result, and a quantifier would range
// over that one value. Each binder moves one past the result's position.
// False when the expression nests more deeply than is followed.
bool leave_result_position(vir::Expr& expression, std::uint32_t parameters, unsigned depth) {
    if (depth > kMaxSlotDepth) {
        return false;
    }
    const auto make_room = [parameters](std::uint32_t& position, std::size_t) {
        if (position == std::numeric_limits<std::uint32_t>::max())
            return false;
        if (position >= parameters)
            ++position;
        return true;
    };
    if (!visit_index_references(expression, make_room))
        return false;
    if (auto* parameter = std::get_if<vir::ParameterRef>(&expression.node))
        return make_room(parameter->parameter, 0);
    return std::visit(
        [&](auto& node) {
            bool followed = true;
            const auto children = [&](std::vector<vir::Expr>& nodes) {
                for (vir::Expr& child : nodes) {
                    followed = followed && leave_result_position(child, parameters, depth + 1);
                }
            };
            if constexpr (requires { node.operands; }) {
                children(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                children(node.arguments);
            }
            if constexpr (requires { node.body; }) {
                children(node.body);
            }
            if constexpr (requires { node.extent; }) {
                children(node.extent);
            }
            return followed;
        },
        expression.node);
}

// The memory capabilities a projected clause states, when it states any.
//
// A capability leaves elaboration on its own channel and never becomes a
// `vir::Expr`, because it is not a proposition the kernel can check: it is a
// property of the execution state, supposed by the obligation layer as a
// context hypothesis (RFC 0014 §10, SPEC.md 12.10).
// Absent when a capability was stated and could not be read, which is reported
// here; empty when the clause states none.
std::optional<std::vector<vir::Capability>> convert_stated_capabilities(
    const clangbridge::Function& function, const source::SourceLocation& written, vir::CapabilityOrigin origin,
    const std::string& trusted_law, std::uint32_t& next_expression_id, std::uint32_t cplusplus,
    const std::string& subject, diagnostics::Engine& engine) {
    std::vector<vir::Capability> converted_all;
    ExpressionElaborator elaborator(next_expression_id, cplusplus);
    for (const clangbridge::Capability& stated : function.capabilities) {
        vir::Capability capability;
        switch (stated.kind) {
            case clangbridge::Capability::Kind::Readable:
                capability.kind = vir::CapabilityKind::Readable;
                break;
            case clangbridge::Capability::Kind::Writable:
                capability.kind = vir::CapabilityKind::Writable;
                break;
            case clangbridge::Capability::Kind::ValidRange:
                if (origin != vir::CapabilityOrigin::Contract || stated.nullable || !stated.extent.empty()) {
                    report(engine, diagnostics::Category::UnsupportedSemantics, written,
                           subject + " may state valid_range only as an unguarded view precondition (VERIFIED-049)");
                    return std::nullopt;
                }
                capability.kind = vir::CapabilityKind::ValidRange;
                break;
            default:
                report(engine, diagnostics::Category::UnsupportedSemantics, written,
                       subject + " has an unknown memory capability (SPEC.md VERIFIED-037)");
                return std::nullopt;
        }
        // A capability stated by a contract is owed by the caller; one a
        // trusted law states is admitted by it, and says so wherever it goes.
        capability.origin = origin;
        capability.trusted_law = trusted_law;
        capability.location = written;

        // The capability names the storage its pointer designates. The bridge
        // resolved which declaration that is, so the place is carried across
        // directly and the obligation layer can match a dereference against it.
        capability.place = convert_place(stated.pointer);
        capability.nullable = stated.nullable;
        if (stated.nullable && origin == vir::CapabilityOrigin::TrustedLaw) {
            report(engine, diagnostics::Category::UnsupportedSemantics, written,
                   subject + " admits a capability under a null test, which only a contract's precondition states "
                             "(SPEC.md VERIFIED-046)");
            return std::nullopt;
        }

        for (const clangbridge::Expr& extent : stated.extent) {
            std::optional<vir::Expr> converted = elaborator.convert(extent);
            if (!converted.has_value()) {
                report(engine, diagnostics::Category::UnsupportedSemantics, written,
                       subject + " has an element count this implementation does not model");
                return std::nullopt;
            }
            if (origin == vir::CapabilityOrigin::TrustedLaw &&
                refuse_value_function(*converted, written, "the element count " + subject + " states", engine)) {
                return std::nullopt;
            }
            capability.extent.push_back(std::move(*converted));
        }
        converted_all.push_back(std::move(capability));
    }
    return converted_all;
}

std::optional<std::vector<vir::Capability>> convert_capabilities(
    const Request& request, std::string_view generated, const source::SourceLocation& written,
    std::uint32_t& next_expression_id, const std::string& subject, diagnostics::Engine& engine,
    const std::vector<clangbridge::TemplateArgument>* arguments = nullptr) {
    const clangbridge::Function* function = proposition_function(request, generated, written, arguments);
    if (function == nullptr || function->capabilities.empty()) {
        return std::vector<vir::Capability>{};
    }
    return convert_stated_capabilities(*function, written, vir::CapabilityOrigin::Contract, {}, next_expression_id,
                                       request.cplusplus, subject, engine);
}

// Where a read counts: anywhere in an expression, only inside `old(...)`,
// which reads the state on entry, or only outside it (SPEC.md CONTRACT-009).
enum class Read : std::uint8_t { Anywhere, InEntryState, OutsideEntryState };

// The first parameter `expr` reads that `chosen` selects, for a diagnostic to
// name: in a constructor's or a destructor's contract, a member of its object
// that holds no value where the clause is evaluated (SPEC.md CONTRACT-011,
// CONTRACT-012). With Read::InEntryState only a read inside `old(...)` is
// found, and with Read::OutsideEntryState only one outside it.
template <typename Chosen>
const vir::ParameterRef* reads_parameter(const vir::Expr& expr, const Chosen& chosen, Read where = Read::Anywhere) {
    if (std::holds_alternative<vir::EntryValue>(expr.node)) {
        if (where == Read::OutsideEntryState) {
            return nullptr;
        }
        where = Read::Anywhere;
    }
    if (const auto* parameter = std::get_if<vir::ParameterRef>(&expr.node);
        where != Read::InEntryState && parameter != nullptr && chosen(parameter->parameter)) {
        return parameter;
    }
    const vir::ParameterRef* found = nullptr;
    const auto search = [&](const std::vector<vir::Expr>& children) {
        for (const vir::Expr& child : children) {
            if (found == nullptr) {
                found = reads_parameter(child, chosen, where);
            }
        }
    };
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.operands; }) {
                search(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                search(node.arguments);
            }
            if constexpr (requires { node.extent; }) {
                search(node.extent);
            }
            if constexpr (requires { node.body; }) {
                search(node.body);
            }
        },
        expr.node);
    return found;
}

} // namespace

namespace detail::elaborator {

// Reads a verified function's contract back from the functions it was projected
// into.
//
// `result` is a parameter of the projected postcondition, in last position, so
// Clang resolves it as an ordinary name and the elaborated expression refers to
// it by position like any other parameter. Nothing named `result` exists in the
// program itself.
void elaborate_contract(const Request& request, const frontend::VerifiedFunction& declaration,
                        const frontend::ContractFunctions& projected, const clangbridge::Function& function,
                        const std::string& body_rejection, bool rejection_reported, std::uint32_t& next_expression_id,
                        vir::Function& converted, diagnostics::Engine& engine) {
    // A specialization of a template this unit declares without defining is
    // instantiated as a declaration only, so nothing instantiates the contract
    // at its arguments here, and no contract can be stated to compare with an
    // interface. An explicit specialization states its own (SPEC.md TUBOUND-004).
    if (converted.defined_elsewhere && !function.primary_usr.empty() && !declaration.explicit_specialization) {
        report(engine, diagnostics::Category::UnsupportedSemantics, declaration.function_location,
               "the contract of '" + function.qualified_name +
                   "' cannot be stated for this specialization: the template is declared but not defined in this "
                   "translation unit, so its contract is not instantiated here",
               "declare the specialization explicitly with its own contract, 'template <> verified ...;', so another "
               "unit's proof of it can be used here, or define the template where it is declared");
        return;
    }
    // An abstract virtual function has no body: its contract is a statement
    // each override is checked against (SPEC.md CONTRACT-014, CLASS-016).
    const bool abstract = converted.dispatch.has_value() && converted.dispatch->abstract;
    if (!converted.defined_elsewhere && !abstract &&
        (!body_rejection.empty() || !converted.returned_value.has_value())) {
        if (!rejection_reported) {
            report(engine, diagnostics::Category::UnsupportedSemantics, declaration.function_location,
                   "verified function '" + function.qualified_name +
                       "' has a body this implementation cannot state as a value" +
                       (body_rejection.empty() ? "" : ": " + body_rejection),
                   "a contract is discharged from the body, and this implementation models a body "
                   "using only modeled if/else, loops, blocks, and returned expressions");
        }
        return;
    }

    // Every case split written in this body, nested ones included, must have
    // been read on a path of it. One that was not stands in a lambda or a local
    // class, and dropping it would drop the obligations of its arms.
    for (const frontend::PathSplitMarker& marker : request.projection.path_splits) {
        if (marker.function_index == projected.function_index &&
            std::ranges::none_of(function.path_splits, [&marker](const clangbridge::Function::SplitSubject& read) {
                return read.marker == marker.name;
            })) {
            report(engine, diagnostics::Category::UnsupportedSemantics, marker.location,
                   "this case split is not on a runtime path of verified function '" + function.qualified_name + "'",
                   "a case split is checked as a statement of the function's own body, not inside a lambda or a "
                   "local class");
            return;
        }
    }

    // Every claim that a path cannot occur written in this body must have ended
    // a path of it. One that did not stands in a lambda or a local class, whose
    // body is not this function's, and dropping it would drop an obligation.
    for (const frontend::PathContradictionMarker& marker : request.projection.path_contradictions) {
        if (marker.function_index == projected.function_index &&
            std::ranges::find(function.path_contradictions, marker.name) == function.path_contradictions.end()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, marker.location,
                   "this claim that a path cannot occur is not on a runtime path of verified function '" +
                       function.qualified_name + "'",
                   "a contradiction is checked as a statement of the function's own body, not inside a lambda "
                   "or a local class");
            return;
        }
    }

    // Every unsafe block written in this body must have been passed through as
    // a region of one of its paths. One that was not stands in a lambda or a
    // local class, where it would weaken a claim nothing reports.
    for (const frontend::UnsafeBlockMarker& marker : request.projection.unsafe_blocks) {
        if (marker.function_index == std::optional<std::size_t>{projected.function_index} &&
            std::ranges::find(function.unsafe_regions, marker.name) == function.unsafe_regions.end()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, marker.location,
                   "this unsafe block is not on a runtime path of verified function '" + function.qualified_name + "'",
                   "an unsafe block in a verified body is modeled as a region of the function's own paths, not "
                   "inside a lambda or a local class");
            return;
        }
    }

    // Every invariant written in this body must have become an invariant of a
    // lowered loop. One that did not would be an obligation silently dropped.
    for (const frontend::LoopInvariantMarker& marker : request.projection.loop_invariants) {
        if (marker.function_index == projected.function_index &&
            std::ranges::find(function.loop_invariants, marker.name) == function.loop_invariants.end()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, marker.location,
                   "this loop invariant of verified function '" + function.qualified_name +
                       "' is not attached to a modeled loop",
                   "an invariant applies to the while or for loop whose body block follows it");
            return;
        }
    }

    // A `verified` function claims its contract is discharged, so there must be
    // something to discharge. A missing `ensures` read as a trivially true
    // postcondition would report a verified function that states nothing
    // (SPEC.md 12, VERIFIED-001 and VERIFIED-002).
    //
    // What counts as stating one depends on the result. A non-void function
    // establishes something about `result` (SPEC.md VERIFIED-009), so it states
    // `ensures` or returns a refinement type whose predicate it owes
    // (SPEC.md 17.2). A void function has no `result` (VERIFIED-010), so a
    // precondition it works under is a contract: its body may still owe
    // obligations, such as a write through a refined pointer.
    const frontend::Clause* postcondition = declaration.postcondition();
    if (postcondition == nullptr && function.result.refinements.empty() && projected.dependent_result.name.empty() &&
        (function.result.kind != clangbridge::TypeKind::Void || declaration.preconditions().empty())) {
        const bool states_nothing = declaration.preconditions().empty();
        report(engine, diagnostics::Category::CpplSyntax, declaration.function_location,
               "verified function '" + function.qualified_name +
                   (states_nothing ? "' states no contract" : "' has no ensures clause"),
               "a verified function returning a value states an ensures clause, or returns a refinement "
               "type whose predicate it owes");
        return;
    }
    // Every `ensures` clause is stated by a probe of its own, in source order,
    // and the postcondition is their conjunction in that order (SPEC.md
    // CONTRACT-024). Without one, the probe states `true` at the declaration.
    std::vector<std::pair<std::string, source::SourceLocation>> stated_postconditions;
    if (postcondition != nullptr) {
        stated_postconditions.emplace_back(projected.postcondition_name, postcondition->location);
        for (const frontend::Clause& clause : declaration.clauses) {
            if (clause.kind == frontend::ClauseKind::Ensures && &clause != postcondition) {
                const std::size_t further = stated_postconditions.size() - 1;
                if (further >= projected.further_postcondition_names.size()) {
                    break;
                }
                stated_postconditions.emplace_back(projected.further_postcondition_names[further], clause.location);
            }
        }
    } else {
        stated_postconditions.emplace_back(projected.postcondition_name, declaration.function_location);
    }
    if (std::ranges::count(declaration.clauses, frontend::ClauseKind::Ensures, &frontend::Clause::kind) !=
            static_cast<std::ptrdiff_t>(postcondition != nullptr ? stated_postconditions.size() : 0) ||
        projected.further_postcondition_names.size() + 1 != stated_postconditions.size()) {
        report(engine, diagnostics::Category::Elaboration, declaration.function_location,
               "the postconditions of verified function '" + function.qualified_name + "' were not all projected");
        return;
    }
    const auto invariant =
        std::ranges::find(declaration.clauses, frontend::ClauseKind::Invariant, &frontend::Clause::kind);
    // The implicit true probe of a void function is emitted at the
    // declaration, even when an invariant also contributes an exit goal.
    const auto postcondition_location =
        postcondition != nullptr ? postcondition->location : declaration.function_location;
    // For a specialization, the contract to read back is the instantiation of
    // the probe at this specialization's own template arguments (SPEC.md
    // TEMPLATE-001). For an ordinary function there are none and the lookup is
    // unchanged.
    // An explicit specialization's probes are ordinary functions rather than
    // instantiations, because its arguments are already fixed and the contract
    // is written at them. It is matched like any other declaration.
    const std::vector<clangbridge::TemplateArgument>* arguments =
        function.primary_usr.empty() || declaration.explicit_specialization ? nullptr : &function.template_arguments;

    // A clause is read back from a probe restating the function's parameters,
    // without their default arguments (SPEC.md R.16, CONTRACTCOMP-002), and for
    // a postcondition of a function with a result `result` after them. A
    // position in the clause is the function's parameter at that position only
    // while the two lists agree, so a probe whose list does not is refused:
    // reading its clause could bind a parameter to another one, or `result` to
    // a parameter.
    // The membership of one parameter is stated over the parameters up to it.
    enum class Restated : std::uint8_t { Parameters, ParametersAndResult, UpToOne };
    const auto restates_parameters = [&](std::string_view probe_name, const source::SourceLocation& written,
                                         Restated restated, const std::string& subject) {
        const clangbridge::Function* probe = proposition_function(request, probe_name, written, arguments);
        if (probe == nullptr) {
            return true; // not resolved, which reading it reports
        }
        const std::size_t declared_count = function.parameters.size();
        const std::size_t stated_count = probe->parameters.size();
        const std::size_t count = std::min(declared_count, stated_count);
        bool agrees =
            restated == Restated::UpToOne
                ? stated_count != 0 && stated_count <= declared_count
                : stated_count == declared_count + (restated == Restated::ParametersAndResult &&
                                                            function.result.kind != clangbridge::TypeKind::Void
                                                        ? 1
                                                        : 0);
        // A member function's probe takes its implicit object's leaves first,
        // as the function does, read-only where the function may write them.
        // Types are compared by what they denote, never by how a declaration
        // restating the contract spells them.
        for (std::size_t index = 0; agrees && index < count; ++index) {
            const clangbridge::Type& stated = probe->parameters[index].type;
            const clangbridge::Type& declared = function.parameters[index].type;
            agrees = stated.kind == declared.kind && stated.width == declared.width &&
                     stated.is_signed == declared.is_signed && stated.representation == declared.representation;
        }
        // Where C++ deduces the return type, the declaration gives `result` a
        // type read back from Clang by its name, which has to name it there.
        if (agrees && declaration.deduced_result.length != 0 && stated_count > declared_count &&
            function.result.kind != clangbridge::TypeKind::Unsupported) {
            const clangbridge::Type& stated = probe->parameters.back().type;
            agrees = stated.kind == function.result.kind && stated.width == function.result.width &&
                     stated.is_signed == function.result.is_signed &&
                     stated.representation == function.result.representation;
        }
        if (!agrees) {
            report(engine, diagnostics::Category::Elaboration, written,
                   subject + " was not stated over the parameters of verified function '" + function.qualified_name +
                       "'",
                   "the declaration generated to state it does not restate the function's parameter list");
        }
        return agrees;
    };
    for (const auto& [probe, written] : stated_postconditions) {
        if (!restates_parameters(probe, written, Restated::ParametersAndResult,
                                 "the postcondition of verified function '" + function.qualified_name + "'")) {
            return;
        }
    }
    const std::vector<const frontend::Clause*> written_preconditions = declaration.preconditions();
    for (std::size_t index = 0; index < projected.precondition_names.size() && index < written_preconditions.size();
         ++index) {
        if (!restates_parameters(projected.precondition_names[index], written_preconditions[index]->location,
                                 Restated::Parameters,
                                 "the precondition of verified function '" + function.qualified_name + "'")) {
            return;
        }
    }

    // Each clause is read back and checked at its own location; the
    // postcondition is their conjunction in source order (SPEC.md CONTRACT-024).
    std::vector<std::pair<vir::Expr, source::SourceLocation>> parts;
    for (const auto& [probe, written] : stated_postconditions) {
        std::optional<vir::Expr> clause = convert_projected(
            request, probe, written, next_expression_id,
            "the postcondition of verified function '" + function.qualified_name + "'", engine, arguments);
        if (!clause.has_value()) {
            return;
        }
        if (function.result.kind == clangbridge::TypeKind::Void &&
            !leave_result_position(*clause, static_cast<std::uint32_t>(function.parameters.size()), 0)) {
            report(engine, diagnostics::Category::UnsupportedSemantics, written,
                   "the postcondition of verified function '" + function.qualified_name +
                       "' nests more deeply than this implementation follows");
            return;
        }
        parts.emplace_back(std::move(*clause), written);
    }

    // CONTRACT-016. Reuse the resolved entry probe so 'result' cannot
    // capture a name. Give the exit occurrence fresh expression identities
    // and reserve the postcondition result slot even for a non-void function.
    // Both lifetime checks below must see the expanded postcondition.
    const auto conjoin = [&](vir::Expr left, vir::Expr right) {
        vir::Expr both;
        both.id = vir::ExprId{next_expression_id++};
        both.type = vir::Type::proposition();
        both.provenance = right.provenance;
        both.node = vir::Connective{vir::Connective::Kind::Conjunction, {std::move(left), std::move(right)}};
        return both;
    };
    if (invariant != declaration.clauses.end()) {
        const auto found = std::ranges::find(written_preconditions, &*invariant);
        const auto slot = static_cast<std::size_t>(found - written_preconditions.begin());
        if (found == written_preconditions.end() || slot >= projected.precondition_names.size()) {
            report(engine, diagnostics::Category::Elaboration, invariant->location,
                   "the function invariant has no entry predicate");
            return;
        }
        const auto& name = projected.precondition_names[slot];
        const auto* probe = proposition_function(request, name, invariant->location, arguments);
        if (probe && !probe->capabilities.empty()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, invariant->location,
                   "a function invariant cannot grant a memory capability (SPEC.md CONTRACT-016)");
            return;
        }
        auto exit = convert_projected(request, name, invariant->location, next_expression_id,
                                      "the invariant of verified function '" + function.qualified_name + "'", engine,
                                      arguments);
        if (!exit)
            return;
        if (!leave_result_position(*exit, static_cast<std::uint32_t>(function.parameters.size()), 0)) {
            report(engine, diagnostics::Category::UnsupportedSemantics, invariant->location,
                   "the function invariant nests more deeply than this implementation follows");
            return;
        }
        if (postcondition == nullptr) {
            parts.clear();
        }
        parts.emplace_back(std::move(*exit), postcondition_location);
    }

    // A destructor's object is dead where it returns, so its postcondition
    // reads a member only as `old(...)`, the value it held on entry (SPEC.md
    // CONTRACT-012, CLASS-005).
    const auto a_destroyed_member = [&](std::uint32_t parameter) {
        return parameter < function.destructed.value_or(0);
    };
    // A constructor's members have no value on its entry, before it
    // initializes them, so `old(member)` names no value (SPEC.md CONTRACT-011).
    const auto a_constructed_member = [&](std::uint32_t parameter) {
        return parameter < converted.constructed.value_or(0);
    };
    // A constructor's postcondition describes the object its construction
    // initialized, so it reads only the members that construction gives a
    // value: any other is indeterminate where the constructor returns (SPEC.md
    // CONTRACT-011, CLASS-004).
    const std::vector<bool>& initialized = function.initialized_members;
    const auto left_indeterminate = [&](std::uint32_t parameter) {
        return parameter < initialized.size() && !initialized[parameter];
    };
    // Each clause is checked at its own location.
    for (const auto& [part, stated_at] : parts) {
        if (const vir::ParameterRef* member = reads_parameter(part, a_destroyed_member, Read::OutsideEntryState);
            member != nullptr) {
            report(engine, diagnostics::Category::UnsupportedSemantics, stated_at,
                   "the postcondition of destructor '" + function.qualified_name + "' reads member '" + member->name +
                       "', whose lifetime has ended where the destructor returns",
                   "a destructor's ensures clause reads a member of its object only as `old(...)`, the value it "
                   "held when the destructor was entered (SPEC.md CONTRACT-012, CLASS-005)");
            return;
        }
        if (const vir::ParameterRef* member = reads_parameter(part, a_constructed_member, Read::InEntryState);
            member != nullptr) {
            report(engine, diagnostics::Category::UnsupportedSemantics, stated_at,
                   "the postcondition of constructor '" + function.qualified_name + "' reads member '" + member->name +
                       "' in its entry state, where it holds no value",
                   "`old(member)` is invalid in a constructor: no member of its object holds a value before the "
                   "constructor initializes it (SPEC.md CONTRACT-011)");
            return;
        }
        if (const vir::ParameterRef* member =
                converted.constructed.has_value() && initialized.size() == *converted.constructed
                    ? reads_parameter(part, left_indeterminate)
                    : nullptr;
            member != nullptr) {
            report(engine, diagnostics::Category::UnsupportedSemantics, stated_at,
                   "the postcondition of constructor '" + function.qualified_name + "' reads member '" + member->name +
                       "', which its construction leaves without a value",
                   "a constructor's ensures clause describes the object it initialized: the members a "
                   "mem-initializer or a default member initializer gives a value and those its body writes; any "
                   "other holds an indeterminate value (SPEC.md CONTRACT-011, CLASS-004)");
            return;
        }
    }
    vir::Expr ensured = std::move(parts.front().first);
    for (std::size_t index = 1; index < parts.size(); ++index) {
        ensured = conjoin(std::move(ensured), std::move(parts[index].first));
    }

    vir::Contract contract;
    contract.postcondition = std::move(ensured);
    contract.range.begin =
        !postcondition && invariant != declaration.clauses.end() ? invariant->location : postcondition_location;
    if (!projected.dependent_result.name.empty()) {
        if (converted.result.is_void() ||
            !restates_parameters(projected.dependent_result.name, projected.dependent_result.location,
                                 Restated::ParametersAndResult, "dependent result membership"))
            return;
        auto membership =
            convert_projected(request, projected.dependent_result.name, projected.dependent_result.location,
                              next_expression_id, "dependent result membership", engine, arguments);
        if (!membership)
            return;
        auto* call = std::get_if<vir::Call>(&membership->node);
        auto* self =
            call && !call->arguments.empty() ? std::get_if<vir::ParameterRef>(&call->arguments.back().node) : nullptr;
        if (!call || !call->formal_membership || call->dependent_equality || !self ||
            self->parameter != converted.parameters.size() ||
            !(call->arguments.back().type.erased() == converted.result.erased())) {
            report(engine, diagnostics::Category::Elaboration, declaration.function_location,
                   "dependent result membership does not name this function's result carrier");
            return;
        }
        self->name = "result"; // the probe binds the value under a generated name
        contract.postcondition = conjoin(std::move(*membership), std::move(contract.postcondition));
    }
    for (const auto& [name, location] : projected.dependent_parameters) {
        if (!restates_parameters(name, location, Restated::UpToOne, "dependent parameter membership"))
            return;
    }
    auto dependent_inputs = convert_dependent_parameters(request, projected.dependent_parameters, converted.parameters,
                                                         next_expression_id, engine, arguments);
    if (!dependent_inputs)
        return;
    contract.preconditions = std::move(*dependent_inputs);
    const auto memberships = contract.preconditions.size();

    const std::vector<const frontend::Clause*> preconditions = declaration.preconditions();
    if (preconditions.size() != projected.precondition_names.size()) {
        report(engine, diagnostics::Category::Elaboration, declaration.function_location,
               "the preconditions of verified function '" + function.qualified_name + "' were not all projected");
        return;
    }
    for (std::size_t index = 0; index < preconditions.size(); ++index) {
        const std::string subject = "the precondition of verified function '" + function.qualified_name + "'";
        // A memory capability is a precondition the caller owes, but it is not a
        // proposition: it leaves on the capability channel so it never reaches
        // the kernel (RFC 0014 §10).
        // Whether this clause's own capabilities failed to read is what decides
        // here. An error reported anywhere earlier in the unit says nothing
        // about this contract, and must not drop it unread.
        std::optional<std::vector<vir::Capability>> capabilities =
            convert_capabilities(request, projected.precondition_names[index], preconditions[index]->location,
                                 next_expression_id, subject, engine, arguments);
        if (!capabilities.has_value()) {
            return;
        }
        const auto first_request = preconditions.size() - declaration.memory_requests.size();
        if (index >= first_request) {
            const auto& use = declaration.memory_requests[index - first_request];
            const auto reject = [&](const std::string& reason) {
                report(engine, diagnostics::Category::UnsupportedSemantics, use.access.location,
                       "memory request by '" + use.law + "': " + reason);
            };
            const auto* probe =
                proposition_function(request, projected.precondition_names[index], use.access.location, arguments);
            if (!probe || probe->returned_value || capabilities->size() != 1 || capabilities->front().nullable ||
                declaration.member || converted.purity == vir::Purity::Pure || converted.defined_elsewhere ||
                !converted.returned_value || converted.definition) {
                reject("expected one unguarded pointer capability in a verified function definition");
                return;
            }
            const auto& syntax = request.syntax;
            const auto named = [&](const auto& item) {
                return item.name == use.law;
            };
            const auto law = std::ranges::find_if(syntax.laws, named);
            if (law == syntax.laws.end() || !law->trusted || law->owner || law->keyword.offset >= use.erased.offset ||
                std::ranges::count_if(syntax.laws, named) != 1 || std::ranges::any_of(syntax.proofs, named)) {
                reject("expected one unambiguous earlier trusted memory Law");
                return;
            }
            const auto path = [&](std::size_t offset) {
                std::vector<frontend::NamespaceStep> result;
                for (const auto& scope : syntax.namespaces)
                    if (scope.body.offset <= offset && offset < scope.body.end() && scope.path.size() > result.size())
                        result = scope.path;
                return result;
            };
            if (path(law->keyword.offset) != path(use.erased.offset)) {
                reject("the trusted Law must be in the same namespace");
                return;
            }
            vir::MemoryUse grant;
            grant.requested = std::move(capabilities->front());
            grant.requested.origin = vir::CapabilityOrigin::TrustedLaw;
            grant.requested.trusted_law = use.law;
            for (const auto& argument : use.arguments) {
                const auto found = std::ranges::find(converted.parameters, argument, &vir::Parameter::name);
                if (found == converted.parameters.end() ||
                    converted.parameters.size() > std::numeric_limits<std::uint32_t>::max()) {
                    reject("'" + argument + "' must name a function parameter");
                    return;
                }
                grant.arguments.push_back(static_cast<std::uint32_t>(found - converted.parameters.begin()));
            }
            converted.memory_uses.push_back(std::move(grant));
            continue;
        }
        // Override substitution compares the separate resource channel
        // after Clang's receiver embedding has been validated (CLASS-018).
        if (!capabilities->empty()) {
            contract.capabilities.insert(contract.capabilities.end(), std::make_move_iterator(capabilities->begin()),
                                         std::make_move_iterator(capabilities->end()));
            // A clause conjoining capabilities with ordinary predicates states
            // those predicates too, as a precondition like any other
            // (SPEC.md STDMODEL-016).
            const clangbridge::Function* stated = proposition_function(request, projected.precondition_names[index],
                                                                       preconditions[index]->location, arguments);
            if (stated == nullptr || !stated->returned_value.has_value()) {
                continue;
            }
        }
        std::optional<vir::Expr> expected =
            convert_projected(request, projected.precondition_names[index], preconditions[index]->location,
                              next_expression_id, subject, engine, arguments, true);
        if (!expected.has_value()) {
            return;
        }
        // A constructor's precondition is evaluated before the object is
        // initialized, so it reads only what holds a value there: its
        // parameters, never a member (SPEC.md CONTRACT-011).
        if (const vir::ParameterRef* member = reads_parameter(*expected, a_constructed_member); member != nullptr) {
            report(engine, diagnostics::Category::UnsupportedSemantics, preconditions[index]->location,
                   "the precondition of constructor '" + function.qualified_name + "' reads member '" + member->name +
                       "', which holds no value before the object is initialized",
                   "a constructor's expects clause is evaluated before its object is initialized, using only values "
                   "valid in that entry state: its parameters (SPEC.md CONTRACT-011)");
            return;
        }
        // Keep dependent memberships separate. The ordinary entry
        // predicate must have precisely the shape of an explicit P && I
        // for guarded definedness and declaration matching (CONTRACT-016).
        if (preconditions[index]->kind == frontend::ClauseKind::Invariant &&
            contract.preconditions.size() > memberships) {
            auto& ordinary = contract.preconditions.back();
            ordinary = conjoin(std::move(ordinary), std::move(*expected));
        } else {
            contract.preconditions.push_back(std::move(*expected));
        }
    }

    // A `decreases` clause asks that the function terminate (SPEC.md
    // TERMINATION-004, TERMINATION-006): each component is read back as a term
    // over the parameters, of a specialization the one at its own arguments.
    if (const frontend::Clause* measure = declaration.measure(); measure != nullptr) {
        if (projected.measure_names.empty()) {
            report(engine, diagnostics::Category::Elaboration, measure->location,
                   "the measure of verified function '" + function.qualified_name + "' was not projected");
            return;
        }
        for (const std::string& name : projected.measure_names) {
            if (!restates_parameters(name, measure->location, Restated::Parameters,
                                     "the measure of verified function '" + function.qualified_name + "'")) {
                return;
            }
            std::optional<vir::Expr> component = convert_projected(
                request, name, measure->location, next_expression_id,
                "the measure of verified function '" + function.qualified_name + "'", engine, arguments);
            if (!component.has_value()) {
                return;
            }
            // TERMINATION-008 reads every component at entry, even on a
            // nonrecursive path. Delegation and base initialization have
            // not established any of the receiver's values at that point.
            if (const auto* member = reads_parameter(*component, a_constructed_member)) {
                report(engine, diagnostics::Category::UnsupportedSemantics, measure->location,
                       "the measure of constructor '" + function.qualified_name + "' reads member '" + member->name +
                           "' before initialization",
                       "a constructor's decreases clause may use its parameters at entry, before any member "
                       "has a value (SPEC.md CONTRACT-011, TERMINATION-008)");
                return;
            }
            contract.measures.push_back(std::move(*component));
        }
        contract.measure_range.begin = measure->location;
    }

    converted.contract = std::move(contract);
}

// A law whose conclusion is a memory proposition, `readable(p)` or
// `writable(p, n)` (SPEC.md TRUSTED-003, VERIFIED-044).
//
// Only a trusted law may state one. A capability is a property of the execution
// state, not a proposition the kernel checks (RFC 0014 §10), so no proof can
// establish it and an ordinary law stating one could never be proven. A trusted
// one is recorded as an explicit assumption on the capability channel, with the
// law's identity and location attached, and the trust report names it; nothing
// lowers it to a kernel proposition.
void elaborate_memory_assumption(const Request& request, const frontend::SpecificationFunction& specification,
                                 const frontend::LawDeclaration& declaration, const clangbridge::Function& function,
                                 std::uint32_t& next_expression_id, Result& result, diagnostics::Engine& engine) {
    const source::SourceLocation stated =
        declaration.proposition() != nullptr ? declaration.proposition()->location : declaration.range.begin;
    if (!declaration.trusted) {
        report(engine, diagnostics::Category::UnsupportedSemantics, stated,
               "law '" + declaration.name + "' states a memory proposition, which no proof can establish",
               "'readable' and 'writable' are not propositions the kernel checks; only a trusted law may admit one, as "
               "an explicit assumption (SPEC.md TRUSTED-003, VERIFIED-044)");
        return;
    }
    const std::string subject = "trusted law '" + declaration.name + "'";
    const std::optional<std::vector<vir::Parameter>> parameters = convert_parameters(function, engine, subject);
    if (!parameters.has_value()) {
        return;
    }
    vir::MemoryAssumption assumption;
    assumption.name = declaration.name;
    assumption.parameters = *parameters;
    auto dependent = convert_dependent_parameters(request, specification.dependent_parameters, *parameters,
                                                  next_expression_id, engine);
    if (!dependent)
        return;
    assumption.dependent_parameters = std::move(*dependent);
    assumption.range = declaration.range;
    if (!convert_premises(request, specification, declaration, next_expression_id, subject, engine,
                          assumption.premise)) {
        return;
    }
    std::optional<std::vector<vir::Capability>> capabilities =
        convert_stated_capabilities(function, stated, vir::CapabilityOrigin::TrustedLaw, declaration.name,
                                    next_expression_id, request.cplusplus, subject, engine);
    if (!capabilities.has_value()) {
        return;
    }
    assumption.capabilities = std::move(*capabilities);
    result.module.memory_assumptions.push_back(std::move(assumption));
}

bool convert_premises(const Request& request, const frontend::SpecificationFunction& specification,
                      const frontend::LawDeclaration& declaration, std::uint32_t& next_expression_id,
                      const std::string& subject, diagnostics::Engine& engine, std::optional<vir::Expr>& premise) {
    std::size_t further = 0;
    for (const frontend::Clause& clause : declaration.clauses) {
        if (clause.kind != frontend::ClauseKind::Expects) {
            continue;
        }
        const std::string* probe = &specification.premise_name;
        if (premise.has_value()) {
            if (further == specification.further_premise_names.size()) {
                report(engine, diagnostics::Category::Elaboration, clause.location,
                       "the precondition of " + subject + " was not projected");
                return false;
            }
            probe = &specification.further_premise_names[further++];
        }
        std::optional<vir::Expr> stated = convert_projected(request, *probe, clause.location, next_expression_id,
                                                            "the precondition of " + subject, engine);
        if (!stated.has_value() ||
            refuse_value_function(*stated, clause.location, "the precondition of " + subject, engine)) {
            return false;
        }
        if (!premise.has_value()) {
            premise = std::move(*stated);
            continue;
        }
        vir::Expr both;
        both.id = vir::ExprId{next_expression_id++};
        both.type = vir::Type::proposition();
        both.provenance = stated->provenance;
        both.node = vir::Connective{vir::Connective::Kind::Conjunction, {std::move(*premise), std::move(*stated)}};
        premise = std::move(both);
    }
    if (further != specification.further_premise_names.size()) {
        report(engine, diagnostics::Category::Elaboration, declaration.range.begin,
               "the preconditions of " + subject + " were not all projected");
        return false;
    }
    return true;
}

} // namespace detail::elaborator

} // namespace cppl::elaboration
