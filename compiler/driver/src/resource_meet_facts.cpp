#include "resource_meet_facts.hpp"

#include "cppl/automation/evidence.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace cppl::driver::detail {

namespace {

// The node a route leaving `node` comes from: past the `Assign`s that name
// a meet's contents, which stand where the meet does, to the operation that
// precedes them.
std::uint32_t route_source(const resource::Function& function, std::uint32_t node) {
    for (std::size_t step = 0; step < function.nodes.size(); ++step) {
        if (node >= function.nodes.size() ||
            !std::holds_alternative<resource::Assign>(function.nodes[node].operation)) {
            return node;
        }
        std::optional<std::uint32_t> before;
        for (std::uint32_t index = 0; index < function.nodes.size(); ++index) {
            for (const resource::Edge& edge : function.nodes[index].edges) {
                if (edge.target == node) {
                    if (before) {
                        return node;
                    }
                    before = index;
                }
            }
        }
        if (!before) {
            return node;
        }
        node = *before;
    }
    return node;
}

// The C++ name of each logical variable that names the contents an object
// holds at `node`: the object's name, as the lowering gives it (MEM-062).
std::map<std::uint32_t, std::string> names_at(const clangbridge::ResourceProgram& lowered,
                                              const resource::Function& function, std::uint32_t node) {
    std::map<std::uint32_t, std::string> names;
    if (node >= lowered.live.size()) {
        return names;
    }
    for (const clangbridge::LiveObject& object : lowered.live[node]) {
        for (const resource::Contents& named : function.contents) {
            if (named.version == object.version && !object.name.empty() && object.runs.empty()) {
                names.emplace(named.value.value, object.name);
            }
        }
    }
    return names;
}

// A term as C++ would spell it, each variable `names` holds by its C++ name
// and the others as `#n`; a form this does not spell as the kernel does.
// Diagnostic text only: nothing decides by it.
std::string spelled(const kernel::Term& term, const std::map<std::uint32_t, std::string>& names) {
    if (const auto* variable = std::get_if<kernel::Var>(&term.node)) {
        const auto found = names.find(variable->index.value);
        return found != names.end() ? found->second : "#" + std::to_string(variable->index.value);
    }
    if (const auto* literal = std::get_if<kernel::Literal>(&term.node)) {
        if (literal->type == kernel::kBoolean) {
            return literal->value != 0 ? "true" : "false";
        }
        return kernel::describe(literal->value);
    }
    const auto* primitive = std::get_if<kernel::Prim>(&term.node);
    if (primitive == nullptr) {
        return kernel::describe(term);
    }
    const std::vector<kernel::Term>& arguments = primitive->arguments;
    const auto binary = [&](std::string_view op) {
        return "(" + spelled(arguments[0], names) + " " + std::string(op) + " " + spelled(arguments[1], names) + ")";
    };
    switch (arguments.size() == 2 ? primitive->op : kernel::PrimOp::Convert) {
        case kernel::PrimOp::AddWrap:
            return binary("+");
        case kernel::PrimOp::SubWrap:
            return binary("-");
        case kernel::PrimOp::MulWrap:
            return binary("*");
        case kernel::PrimOp::Quotient:
            return binary("/");
        case kernel::PrimOp::Remainder:
            return binary("%");
        case kernel::PrimOp::Equal:
            return binary("==");
        case kernel::PrimOp::NotEqual:
            return binary("!=");
        case kernel::PrimOp::Less:
            return binary("<");
        case kernel::PrimOp::LessEqual:
            return binary("<=");
        case kernel::PrimOp::Greater:
            return binary(">");
        case kernel::PrimOp::GreaterEqual:
            return binary(">=");
        default:
            break;
    }
    if (primitive->op == kernel::PrimOp::Convert && arguments.size() == 1) {
        return spelled(arguments[0], names);
    }
    if (primitive->op == kernel::PrimOp::Not && arguments.size() == 1) {
        return "!" + spelled(arguments[0], names);
    }
    return kernel::describe(term);
}

// A proposition as C++ would spell it, `==>` for an implication; one under a
// quantifier as the kernel does, since its variables are bound there.
std::string spelled(const kernel::Proposition& fact, const std::map<std::uint32_t, std::string>& names) {
    if (const auto* implication = std::get_if<kernel::Implies>(&fact.node)) {
        return "(" + spelled(*implication->premise, names) + " ==> " + spelled(*implication->conclusion, names) + ")";
    }
    if (const auto* conjunction = std::get_if<kernel::And>(&fact.node)) {
        return "(" + spelled(*conjunction->left, names) + " && " + spelled(*conjunction->right, names) + ")";
    }
    if (const auto* disjunction = std::get_if<kernel::Or>(&fact.node)) {
        return "(" + spelled(*disjunction->left, names) + " || " + spelled(*disjunction->right, names) + ")";
    }
    if (std::holds_alternative<kernel::Falsity>(fact.node)) {
        return "false";
    }
    const auto* equality = std::get_if<kernel::Eq>(&fact.node);
    if (equality == nullptr) {
        return kernel::describe(fact);
    }
    if (equality->rhs == kernel::Term::literal(kernel::kBoolean, 1)) {
        return spelled(equality->lhs, names);
    }
    return spelled(equality->lhs, names) + " == " + spelled(equality->rhs, names);
}

} // namespace

obligations::Entailment kernel_entailment(const kernel::Context& context) {
    return [&context](const kernel::Proposition& goal) {
        const auto candidate = automation::propose(context, goal);
        if (!candidate) {
            return false;
        }
        const auto checked = kernel::check(context, goal, candidate->proof, kernel::CoreLimits{});
        return checked.has_value() && checked->matches_context(context) && checked->proposition() == goal;
    };
}

std::string unkept_fact(const clangbridge::ResourceProgram& lowered, const resource::Function& function,
                        const obligations::ProducedCertificate& produced, const obligations::Entailment& entails) {
    const auto needed = obligations::needed_fact(function, produced, entails);
    if (!needed || needed->meet >= lowered.locations.size()) {
        return {};
    }
    const std::uint32_t from = route_source(function, needed->from);
    if (from >= lowered.locations.size()) {
        return {};
    }
    // The fact as C++ spells it, its variables by the names of the objects
    // whose contents they are at the head (MEM-061); text only.
    return "; the head of the loop at " + source::describe(lowered.locations[needed->meet]) + " does not keep " +
           spelled(needed->fact, names_at(lowered, function, needed->meet)) + ": the route from " +
           source::describe(lowered.locations[from]) + " does not bring it (SPEC.md MEM-061)";
}

} // namespace cppl::driver::detail
