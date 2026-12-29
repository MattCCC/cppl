#include "distinct_objects.hpp"

#include "access.hpp"
#include "array_addresses.hpp"
#include "call_objects.hpp"
#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/storage.hpp"
#include "places.hpp"
#include "pointee_values.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "specification_effects.hpp"
#include "symbols.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// Parameters a precondition states to be different objects (SPEC.md
// STORAGE-012, RFC 0073): which conjuncts state it, the truth value each is
// read as, and where that value stands among the parameters of the function
// and of the clauses restating them.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

constexpr unsigned kMaxConjunctionDepth = 256;
constexpr unsigned kMaxExpressionDepth = 4096;

// A conjunct is read before its clause knows how many parameters stand before
// the truth value, so it names the value from the end of the index range, and
// `restate` gives it its position.
constexpr std::uint32_t kStated = std::numeric_limits<std::uint32_t>::max();

// Whether two live objects of `type` at different addresses share no storage:
// a scalar holds no other object and is held whole ([intro.object]).
bool scalar_object(CXType type) {
    if (clang_isVolatileQualifiedType(type) != 0) {
        return false;
    }
    switch (type.kind) {
        case CXType_Bool:
        case CXType_Char_U:
        case CXType_UChar:
        case CXType_Char16:
        case CXType_Char32:
        case CXType_UShort:
        case CXType_UInt:
        case CXType_ULong:
        case CXType_ULongLong:
        case CXType_Char_S:
        case CXType_SChar:
        case CXType_WChar:
        case CXType_Short:
        case CXType_Int:
        case CXType_Long:
        case CXType_LongLong:
        case CXType_Float:
        case CXType_Double:
        case CXType_Enum:
            return true;
        default:
            return false;
    }
}

// The object type parameter `declaration` designates by lvalue reference.
std::optional<CXType> designated(CXCursor declaration) {
    const CXType written = clang_getCanonicalType(clang_getCursorType(declaration));
    if (written.kind != CXType_LValueReference) {
        return std::nullopt;
    }
    const CXType object = clang_getCanonicalType(clang_getPointeeType(written));
    return scalar_object(object) ? std::optional(clang_getUnqualifiedType(object)) : std::nullopt;
}

// The parameter whose address `operand` takes, by its position.
std::optional<std::uint32_t> addressed(CXCursor operand, const std::vector<CXCursor>& parameters) {
    const CXCursor value = strip_parens(operand);
    if (clang_getCursorKind(value) != CXCursor_UnaryOperator ||
        clang_getCursorUnaryOperatorKind(value) != CXUnaryOperator_AddrOf) {
        return std::nullopt;
    }
    const std::vector<CXCursor> parts = children_of(value);
    if (parts.size() != 1) {
        return std::nullopt;
    }
    const CXCursor named = strip_parens(parts.front());
    if (clang_getCursorKind(named) != CXCursor_DeclRefExpr) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getCursorReferenced(named);
    for (std::size_t index = 0; index < parameters.size(); ++index) {
        if (clang_equalCursors(parameters[index], declaration) != 0) {
            return designated(declaration).has_value() ? std::optional(static_cast<std::uint32_t>(index))
                                                       : std::nullopt;
        }
    }
    return std::nullopt;
}

// Whether a type a probe names is indexed by terms, which may name what
// stands after the parameters.
bool indexed(const Type& type) {
    return std::ranges::any_of(type.refinements,
                               [](const Refinement& refinement) {
                                   return !refinement.arguments.empty() || !refinement.bindings.empty();
                               }) ||
           std::ranges::any_of(type.projections, indexed);
}

// A name a clause gives a parameter standing after those the function writes,
// before its position is known, is no smaller than this.
constexpr std::uint32_t kUnplaced = 0x80000000U;

struct Restated {
    std::uint32_t parameters = 0; // the parameters the function writes
    std::uint32_t stated = 0;     // the parameters now taking their place after them
    std::uint32_t last = 0;       // the name the first of those was given, the rest below it
    bool moved = false;           // something the clause names stands after them
    bool indexed = false;
    bool deep = false;
};

// Gives every name in `expression` the position it has once the truth values
// stand after the parameters.
void restate_names(Expr& expression, Restated& restated, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        restated.deep = true;
        return;
    }
    restated.indexed = restated.indexed || indexed(expression.type);
    if (auto* named = std::get_if<ParameterRef>(&expression.node)) {
        if (named->index <= restated.last && named->index > restated.last - restated.stated) {
            named->index = restated.parameters + (restated.last - named->index);
        } else if (named->index >= restated.parameters && named->index < kUnplaced) {
            named->index += restated.stated;
            restated.moved = true;
        }
    }
    std::visit(
        [&](auto& node) {
            const auto each = [&](std::vector<Expr>& children) {
                for (Expr& child : children) {
                    restate_names(child, restated, depth + 1);
                }
            };
            if constexpr (requires { node.operands; }) {
                each(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                each(node.arguments);
            }
            if constexpr (requires { node.extent; }) {
                each(node.extent);
            }
            if constexpr (requires { node.body; }) {
                each(node.body);
            }
            if constexpr (requires { node.binders; }) {
                restated.indexed = restated.indexed || std::ranges::any_of(node.binders, indexed);
            }
        },
        expression.node);
}

// A body states, where it returns, the value it leaves in each parameter after
// its result: each truth value is left as it was taken, after the `written`
// parameters and before what stands after them (pointee_values.hpp).
void return_stated(Expr& expression, const std::vector<Expr>& stated, std::size_t written, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return;
    }
    if (auto* returned = std::get_if<ReturnState>(&expression.node)) {
        const std::size_t after = std::min(returned->operands.size(), written + 1);
        returned->operands.insert(returned->operands.begin() + static_cast<std::ptrdiff_t>(after), stated.begin(),
                                  stated.end());
        return;
    }
    std::visit(
        [&](auto& node) {
            const auto each = [&](std::vector<Expr>& children) {
                for (Expr& child : children) {
                    return_stated(child, stated, written, depth + 1);
                }
            };
            if constexpr (requires { node.operands; }) {
                each(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                each(node.arguments);
            }
            if constexpr (requires { node.extent; }) {
                each(node.extent);
            }
            if constexpr (requires { node.body; }) {
                each(node.body);
            }
        },
        expression.node);
}

} // namespace

DistinctObjects::DistinctObjects(const Collector& collector, const Selection& selection) {
    for (const Selection::ClauseOwner& clause : selection.precondition_probes) {
        for (const CXCursor& at : collector.selected) {
            // A member's probe is a member and a template's is instantiated
            // with it; neither is read.
            if (clang_getCursorKind(at) != CXCursor_FunctionDecl || specialized_template(at).has_value() ||
                take(clang_getCursorSpelling(at)) != clause.probe) {
                continue;
            }
            const CXCursor defined = clang_getCursorDefinition(at);
            if (clang_Cursor_isNull(defined) == 0) {
                read(clause.function_offset, defined);
            }
        }
    }
    // The function each contract belongs to, as a call names it. A contract
    // no plain function of the unit carries states nothing.
    for (std::size_t index = 0; index < contracts_.size(); ++index) {
        for (const CXCursor& at : collector.selected) {
            if (clang_getCursorKind(at) == CXCursor_FunctionDecl && !specialized_template(at).has_value() &&
                physical_offset(at) == contracts_[index].offset && !generated_name(at, selection)) {
                named_.emplace_back(symbol_of(at), index);
                break;
            }
        }
    }
    const auto named = [&](std::size_t contract) {
        return std::ranges::find(named_, contract, &std::pair<std::string, std::size_t>::second) != named_.end();
    };
    std::erase_if(conjuncts_, [&](const Conjunct& conjunct) { return !named(conjunct.contract); });
}

void DistinctObjects::read(std::size_t offset, CXCursor probe) {
    const std::vector<CXCursor> parameters = parameters_of(probe);
    for (const CXCursor child : children_of(probe)) {
        if (clang_getCursorKind(child) != CXCursor_CompoundStmt) {
            continue;
        }
        const std::vector<CXCursor> statements = stated_statements(child);
        if (statements.size() != 1 || clang_getCursorKind(statements.front()) != CXCursor_ReturnStmt) {
            return;
        }
        const std::vector<CXCursor> values = children_of(statements.front());
        if (values.size() != 1) {
            return;
        }
        auto known = std::ranges::find(contracts_, offset, &Contract::offset);
        if (known == contracts_.end()) {
            contracts_.push_back(Contract{offset, parameters.size(), {}});
            known = std::prev(contracts_.end());
        }
        if (known->parameters != parameters.size()) {
            return;
        }
        conjuncts(values.front(), parameters, *known, static_cast<std::size_t>(known - contracts_.begin()), 0);
        if (known->premises.empty() && std::next(known) == contracts_.end()) {
            contracts_.pop_back();
        }
        return;
    }
}

void DistinctObjects::conjuncts(CXCursor expression, const std::vector<CXCursor>& parameters, Contract& contract,
                                std::size_t index, unsigned depth) {
    if (depth > kMaxConjunctionDepth) {
        return;
    }
    const CXCursor value = strip_parens(expression);
    if (clang_getCursorKind(value) != CXCursor_BinaryOperator) {
        return;
    }
    const std::vector<CXCursor> parts = children_of(value);
    if (parts.size() != 2) {
        return;
    }
    const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(value);
    if (op == CXBinaryOperator_LAnd) {
        conjuncts(parts.front(), parameters, contract, index, depth + 1);
        conjuncts(parts.back(), parameters, contract, index, depth + 1);
        return;
    }
    if (op != CXBinaryOperator_NE) {
        return;
    }
    const std::optional<std::uint32_t> first = addressed(parts.front(), parameters);
    const std::optional<std::uint32_t> second = addressed(parts.back(), parameters);
    if (!first || !second || *first == *second) {
        return;
    }
    // Two objects of one type at different addresses are different objects;
    // of two types, one may hold the other.
    const std::optional<CXType> one = designated(parameters[*first]);
    const std::optional<CXType> other = designated(parameters[*second]);
    if (!one || !other || clang_equalTypes(*one, *other) == 0) {
        return;
    }
    if (std::ranges::any_of(conjuncts_,
                            [&](const Conjunct& known) { return clang_equalCursors(known.expression, value) != 0; })) {
        return;
    }
    const std::uint32_t left = std::min(*first, *second);
    const std::uint32_t right = std::max(*first, *second);
    const auto premise =
        std::ranges::lower_bound(contract.premises, std::pair(left, right), {},
                                 [](const Contract::Premise& known) { return std::pair(known.left, known.right); });
    if (premise == contract.premises.end() || premise->left != left || premise->right != right) {
        contract.premises.insert(premise,
                                 Contract::Premise{left, right,
                                                   "&" + take(clang_getCursorSpelling(parameters[left])) + " != &" +
                                                       take(clang_getCursorSpelling(parameters[right]))});
    }
    conjuncts_.push_back(Conjunct{value, index, left, right});
}

const DistinctObjects::Contract* DistinctObjects::at(std::size_t offset) const {
    const auto named = std::ranges::find_if(named_, [&](const std::pair<std::string, std::size_t>& known) {
        return contracts_[known.second].offset == offset;
    });
    return named == named_.end() ? nullptr : &contracts_[named->second];
}

const DistinctObjects::Contract* DistinctObjects::of(const std::string& usr) const {
    const auto named = std::ranges::find(named_, usr, &std::pair<std::string, std::size_t>::first);
    return named == named_.end() ? nullptr : &contracts_[named->second];
}

std::optional<Expr> DistinctObjects::stated(CXCursor conjunct) const {
    if (conjuncts_.empty()) {
        return std::nullopt;
    }
    const CXCursor value = strip_parens(conjunct);
    if (clang_getCursorKind(value) != CXCursor_BinaryOperator) {
        return std::nullopt;
    }
    for (const Conjunct& known : conjuncts_) {
        if (clang_equalCursors(known.expression, value) == 0) {
            continue;
        }
        const std::vector<Contract::Premise>& premises = contracts_[known.contract].premises;
        const auto premise = std::ranges::find_if(premises, [&](const Contract::Premise& stated) {
            return stated.left == known.left && stated.right == known.right;
        });
        Expr read;
        read.type = boolean_type();
        read.location = presumed_location(clang_getCursorLocation(value));
        read.node = ParameterRef{kStated - static_cast<std::uint32_t>(premise - premises.begin()), premise->spelling};
        return read;
    }
    return std::nullopt;
}

bool DistinctContract::apart(const std::vector<CXCursor>& written, CXCursor left, CXCursor right) const {
    if (written.size() != parameters) {
        return false;
    }
    const auto position = [&](CXCursor declaration) {
        const auto found = std::ranges::find_if(
            written, [&](CXCursor parameter) { return clang_equalCursors(parameter, declaration) != 0; });
        return static_cast<std::uint32_t>(found - written.begin());
    };
    const std::uint32_t one = position(left);
    const std::uint32_t other = position(right);
    const std::uint32_t first = std::min(one, other);
    const std::uint32_t second = std::max(one, other);
    return second < written.size() &&
           std::ranges::any_of(
               premises, [&](const Premise& stated) { return stated.left == first && stated.right == second; });
}

bool take_after(Function& function, std::uint32_t written, std::uint32_t taken, std::uint32_t last) {
    Restated restated{written, taken, last};
    if (function.returned_value.has_value()) {
        restate_names(*function.returned_value, restated, 0);
    }
    for (Capability& capability : function.capabilities) {
        for (Expr& extent : capability.extent) {
            restate_names(extent, restated, 0);
        }
    }
    // A term indexing a type is read by position too, and is not followed.
    return !restated.deep && !(restated.moved && restated.indexed);
}

void DistinctObjects::restate(Function& function, const Selection& selection) const {
    if (named_.empty()) {
        return;
    }
    const bool probe =
        !selection.specification_prefix.empty() && function.name.starts_with(selection.specification_prefix);
    const Contract* contract = nullptr;
    if (!probe) {
        contract = function.primary_usr.empty() ? at(function.analysis_offset) : nullptr;
    } else if (!std::ranges::contains(selection.prefix_probes, function.name)) {
        const auto stating =
            std::ranges::find(selection.contract_probes, function.name, &Selection::ClauseOwner::probe);
        contract = stating == selection.contract_probes.end() ? nullptr : at(stating->function_offset);
    }
    if (contract == nullptr || function.parameters.size() < contract->parameters) {
        return;
    }
    if (probe && !take_after(function, static_cast<std::uint32_t>(contract->parameters),
                             static_cast<std::uint32_t>(contract->premises.size()), kStated)) {
        function.returned_value.reset();
        function.capabilities.clear();
        function.body_rejection = "a clause of a contract stating that two parameters are different objects names an "
                                  "indexed refinement, which is not modeled beside it (SPEC.md STORAGE-012)";
    }
    std::vector<Parameter> stated;
    std::vector<Expr> left;
    for (const Contract::Premise& premise : contract->premises) {
        Expr taken;
        taken.type = boolean_type();
        taken.location = function.location;
        taken.node = ParameterRef{static_cast<std::uint32_t>(contract->parameters + stated.size()), premise.spelling};
        left.push_back(std::move(taken));
        stated.push_back(Parameter{premise.spelling, boolean_type(), source::ParameterPassing::Value});
    }
    if (!probe && function.returned_value.has_value()) {
        return_stated(*function.returned_value, left, contract->parameters, 0);
    }
    function.parameters.insert(function.parameters.begin() + static_cast<std::ptrdiff_t>(contract->parameters),
                               std::make_move_iterator(stated.begin()), std::make_move_iterator(stated.end()));
}

namespace {

// The object of the calling body `argument` names: a variable or a by-value
// parameter of its own, which no reference designates. A reference a call
// binds to such a name designates that object, or a temporary converted from
// it, which no other name designates either.
std::optional<CXCursor> named_local(CXCursor argument, const Locals& locals) {
    const CXCursor named = strip_parens(argument);
    if (clang_getCursorKind(named) != CXCursor_DeclRefExpr) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getCursorReferenced(named);
    const CXCursorKind kind = clang_getCursorKind(declaration);
    const CXTypeKind type = clang_getCanonicalType(clang_getCursorType(declaration)).kind;
    if ((kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl) || type == CXType_LValueReference ||
        type == CXType_RValueReference) {
        return std::nullopt;
    }
    return find_binding(locals, declaration).has_value() ? std::optional(declaration) : std::nullopt;
}

} // namespace

std::optional<std::string> complete_arguments(const Signature& signature, const Locals& locals, Call& call,
                                              CXCursor callee, CXCursor at) {
    if (const DistinctObjects::Contract* stated =
            signature.distinct != nullptr ? signature.distinct->of(call.callee_usr) : nullptr) {
        for (const DistinctContract::Premise& premise : stated->premises) {
            const std::optional<CXCursor> left = named_local(call_argument(at, callee, premise.left), locals);
            const std::optional<CXCursor> right = named_local(call_argument(at, callee, premise.right), locals);
            const bool apart = left && right && clang_equalCursors(*left, *right) == 0;
            call.arguments.push_back(boolean_literal(apart, at));
        }
    }
    if (std::optional<std::string> unfollowed = pointee_arguments(signature, locals, call, callee, at)) {
        return unfollowed;
    }
    return ended_capability(signature, locals, call, callee);
}

std::optional<Expr> address_observation(CXCursor cursor, const Signature& signature, const Locals& locals) {
    if (signature.clause && signature.distinct != nullptr) {
        if (std::optional<Expr> stated = signature.distinct->stated(cursor)) {
            return stated;
        }
    }
    if (signature.clause && signature.pointees != nullptr) {
        if (std::optional<Expr> spoken = signature.pointees->stated(cursor)) {
            return spoken;
        }
    }
    return local_address_observation(cursor, locals);
}

} // namespace cppl::clangbridge::detail
