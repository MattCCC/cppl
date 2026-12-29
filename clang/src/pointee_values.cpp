#include "pointee_values.hpp"

#include "access.hpp"
#include "call_objects.hpp"
#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/storage.hpp"
#include "distinct_objects.hpp"
#include "entry_values.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "symbols.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iterator>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// The objects a contract speaks of through its pointer parameters (SPEC.md
// STORAGE-013, RFC 0074): which dereferences in its clauses read one, the
// parameter each is read as, the place a body holds it in, and what a call
// hands and takes back for it.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

constexpr unsigned kMaxClauseDepth = 4096;

// A dereference is read before its clause knows where the object's value
// stands among the parameters, so it names the value from below the truth
// values a contract states (distinct_objects.cpp), and `restate` gives it its
// position.
constexpr std::uint32_t kObserved = std::numeric_limits<std::uint32_t>::max() - 0x10000U;

// Whether a value of `kind` is one integer or truth value.
bool integral(CXTypeKind kind) {
    switch (kind) {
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
            return true;
        default:
            return false;
    }
}

// The type of the object pointer parameter `parameter` designates, where its
// value is one a clause may speak of.
std::optional<CXType> value_object(CXCursor parameter, bool refinements) {
    const CXType declared = clang_getCursorType(parameter);
    const CXType canonical = clang_getCanonicalType(declared);
    if (canonical.kind != CXType_Pointer) {
        return std::nullopt;
    }
    const CXType object = clang_getPointeeType(canonical);
    if (clang_isVolatileQualifiedType(object) != 0 || !integral(object.kind)) {
        return std::nullopt;
    }
    // A refinement is named through an alias, so where the unit declares any
    // the object's type is read only where it is written as the type itself.
    if (refinements && (declared.kind != CXType_Pointer || !integral(clang_getPointeeType(declared).kind))) {
        return std::nullopt;
    }
    return object;
}

// The pointer parameter of the calling body `argument` names.
std::optional<CXCursor> handed_parameter(CXCursor argument, const std::vector<CXCursor>& parameters) {
    const CXCursor named = strip_parens(argument);
    if (clang_getCursorKind(named) != CXCursor_DeclRefExpr) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getCursorReferenced(named);
    const bool own = std::ranges::any_of(
        parameters, [&](CXCursor parameter) { return clang_equalCursors(parameter, declaration) != 0; });
    return own && clang_getCanonicalType(clang_getCursorType(declaration)).kind == CXType_Pointer
               ? std::optional(declaration)
               : std::nullopt;
}

// The place of the one object `pointer`, a parameter of `body`, designates:
// the one formed earlier, or a new one.
std::optional<std::size_t> object_place(BodyLowering& body, Locals& state, CXCursor pointer) {
    const auto root = pointer_root(state, body.parameters, pointer);
    if (!root) {
        return std::nullopt;
    }
    if (const std::optional<std::size_t> formed = find_deref(state, root->first, root->second, {}, {})) {
        return formed;
    }
    std::expected<CXType, std::string> written = body.pointee_type(pointer);
    if (!written) {
        body.rejection = std::move(written.error());
        return std::nullopt;
    }
    Local entry;
    entry.declaration = pointer;
    entry.version = body.next_version++;
    entry.type = convert_type(*written, 0, ReferenceModel::Opaque, body.refinements);
    entry.pointer = root->first;
    entry.pointer_version = root->second;
    entry.spelling = "*" + take(clang_getCursorSpelling(pointer));
    entry.refinement_owed = entry.version;
    state.push_back(std::move(entry));
    return state.size() - 1;
}

std::string unfollowed(CXCursor callee, const PointeeContract::Pointee& pointee) {
    return "the contract of '" + take(clang_getCursorSpelling(callee)) + "' speaks of '" + pointee.spelling +
           "', and this call hands it a pointer that is no pointer parameter of the calling function, whose "
           "object is not followed (SPEC.md STORAGE-013)";
}

} // namespace

void PointeeValues::read(const Collector& collector, const Selection& selection, const std::vector<Grant>& grants) {
    refinements_ = !selection.refinements.empty();
    if (grants.empty()) {
        return;
    }
    // The plain functions of the unit: no member's probe and no template's is
    // read, as neither is the function a contract read here belongs to.
    std::vector<CXCursor> plain;
    for (const CXCursor& at : collector.selected) {
        if (clang_getCursorKind(at) == CXCursor_FunctionDecl && !specialized_template(at).has_value()) {
            plain.push_back(at);
        }
    }
    for (const Selection::ClauseOwner& stating : selection.contract_probes) {
        if (std::ranges::contains(selection.prefix_probes, stating.probe) ||
            std::ranges::none_of(grants, [&](const Grant& grant) { return grant.offset == stating.function_offset; })) {
            continue;
        }
        const auto function = std::ranges::find_if(plain, [&](CXCursor at) {
            return physical_offset(at) == stating.function_offset && !generated_name(at, selection);
        });
        if (function == plain.end()) {
            continue;
        }
        auto known = std::ranges::find(contracts_, stating.function_offset, &Contract::offset);
        if (known == contracts_.end()) {
            contracts_.push_back(Contract{stating.function_offset, parameters_of(*function).size(), {}});
            named_.emplace_back(symbol_of(*function), contracts_.size() - 1);
            known = std::prev(contracts_.end());
        }
        Clause clause;
        clause.contract = static_cast<std::size_t>(known - contracts_.begin());
        // A proposition a clause states apart from its condition is read as
        // the clause it belongs to.
        const auto proposition =
            std::ranges::find(selection.proposition_probes, stating.probe, &Selection::PropositionProbe::name);
        const std::string& written =
            proposition == selection.proposition_probes.end() ? stating.probe : proposition->owner;
        const auto precondition =
            std::ranges::find(selection.precondition_probes, written, &Selection::ClauseOwner::probe);
        clause.is_precondition = precondition != selection.precondition_probes.end();
        clause.precondition = static_cast<std::size_t>(precondition - selection.precondition_probes.begin());
        clause.is_postcondition = std::ranges::contains(selection.postcondition_probes, written);
        for (const CXCursor& at : plain) {
            if (take(clang_getCursorSpelling(at)) != stating.probe) {
                continue;
            }
            const CXCursor defined = clang_getCursorDefinition(at);
            if (clang_Cursor_isNull(defined) != 0) {
                continue;
            }
            clause.parameters = parameters_of(defined);
            if (clause.parameters.size() < contracts_[clause.contract].parameters) {
                continue;
            }
            for (const CXCursor child : children_of(defined)) {
                if (clang_getCursorKind(child) == CXCursor_CompoundStmt) {
                    scan(child, clause, grants, selection, false, 0);
                }
            }
        }
    }
    std::erase_if(named_, [&](const std::pair<std::string, std::size_t>& named) {
        return contracts_[named.second].pointees.empty();
    });
}

void PointeeValues::scan(CXCursor expression, const Clause& clause, const std::vector<Grant>& grants,
                         const Selection& selection, bool entry, unsigned depth) {
    if (depth > kMaxClauseDepth) {
        return;
    }
    const CXCursorKind kind = clang_getCursorKind(expression);
    const std::vector<CXCursor> parts = children_of(expression);
    // `old(e)` reads `e` as the call found it.
    const bool snapshot = kind == CXCursor_CallExpr && entry_marker(clang_getCursorReferenced(expression));
    for (const CXCursor part : parts) {
        scan(part, clause, grants, selection, entry || snapshot, depth + 1);
    }
    if (kind != CXCursor_UnaryOperator || clang_getCursorUnaryOperatorKind(expression) != CXUnaryOperator_Deref ||
        parts.size() != 1) {
        return;
    }
    const CXCursor named = strip_parens(parts.front());
    if (clang_getCursorKind(named) != CXCursor_DeclRefExpr) {
        return;
    }
    Contract& contract = contracts_[clause.contract];
    const CXCursor declaration = clang_getCursorReferenced(named);
    const auto position = std::ranges::find_if(
        clause.parameters, [&](CXCursor parameter) { return clang_equalCursors(parameter, declaration) != 0; });
    const auto parameter = static_cast<std::size_t>(position - clause.parameters.begin());
    if (parameter >= contract.parameters) {
        return;
    }
    const std::optional<CXType> object = value_object(declaration, refinements_);
    if (!object) {
        return;
    }
    // A clause is well defined under the clauses before it (SPEC.md
    // CONTRACT-024): a precondition under the capabilities the preconditions
    // before it state, any other clause under those of every precondition.
    const auto granted = [&](bool readable) {
        return std::ranges::any_of(grants, [&](const Grant& grant) {
            if (grant.offset != contract.offset || grant.parameter != parameter || grant.readable != readable) {
                return false;
            }
            if (!clause.is_precondition) {
                return true;
            }
            const auto stated =
                std::ranges::find(selection.precondition_probes, grant.clause, &Selection::ClauseOwner::probe);
            return static_cast<std::size_t>(stated - selection.precondition_probes.begin()) < clause.precondition;
        });
    };
    // What the function leaves in an object it may write is there to be spoken
    // of where it returns; what the call found is only where it may be read.
    const bool left = clause.is_postcondition && !entry;
    if (!granted(true) && !(left && granted(false))) {
        return;
    }
    const auto known = std::ranges::lower_bound(contract.pointees, parameter, {}, &Contract::Pointee::parameter);
    if (known == contract.pointees.end() || known->parameter != parameter) {
        contract.pointees.insert(known, Contract::Pointee{static_cast<std::uint32_t>(parameter),
                                                          clang_isConstQualifiedType(*object) == 0,
                                                          convert_type(clang_getUnqualifiedType(*object)),
                                                          "*" + take(clang_getCursorSpelling(declaration))});
    }
    reads_.push_back(Read{expression, clause.contract, static_cast<std::uint32_t>(parameter)});
}

const PointeeValues::Contract* PointeeValues::at(std::size_t offset) const {
    const auto named = std::ranges::find_if(named_, [&](const std::pair<std::string, std::size_t>& known) {
        return contracts_[known.second].offset == offset;
    });
    return named == named_.end() ? nullptr : &contracts_[named->second];
}

const PointeeValues::Contract* PointeeValues::of(const std::string& usr) const {
    const auto named = std::ranges::find(named_, usr, &std::pair<std::string, std::size_t>::first);
    return named == named_.end() ? nullptr : &contracts_[named->second];
}

std::optional<Expr> PointeeValues::stated(CXCursor read) const {
    if (reads_.empty() || clang_getCursorKind(read) != CXCursor_UnaryOperator) {
        return std::nullopt;
    }
    for (const Read& known : reads_) {
        if (clang_equalCursors(known.expression, read) == 0) {
            continue;
        }
        const std::vector<Contract::Pointee>& pointees = contracts_[known.contract].pointees;
        const auto pointee = std::ranges::find(pointees, known.parameter, &Contract::Pointee::parameter);
        Expr value;
        value.type = pointee->type;
        value.location = presumed_location(clang_getCursorLocation(read));
        value.node =
            ParameterRef{kObserved - static_cast<std::uint32_t>(pointee - pointees.begin()), pointee->spelling};
        return value;
    }
    return std::nullopt;
}

void PointeeValues::restate(Function& function, const Selection& selection) const {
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
                             static_cast<std::uint32_t>(contract->pointees.size()), kObserved)) {
        function.returned_value.reset();
        function.capabilities.clear();
        function.body_rejection = "a clause of a contract speaking of the object a pointer parameter designates "
                                  "names an indexed refinement, which is not modeled beside it (SPEC.md STORAGE-013)";
    }
    std::vector<Parameter> taken;
    taken.reserve(contract->pointees.size());
    for (const Contract::Pointee& pointee : contract->pointees) {
        taken.push_back(Parameter{pointee.spelling, pointee.type,
                                  pointee.written ? source::ParameterPassing::MutableReference
                                                  : source::ParameterPassing::ConstReference});
    }
    function.parameters.insert(function.parameters.begin() + static_cast<std::ptrdiff_t>(contract->parameters),
                               std::make_move_iterator(taken.begin()), std::make_move_iterator(taken.end()));
}

bool reads_pointee_value(CXCursor cursor, const Signature& signature) {
    return signature.clause && signature.pointees != nullptr && signature.pointees->stated(cursor).has_value();
}

std::uint32_t pointee_position(const Signature& signature, const std::string& usr, const PointeeContract& contract,
                               std::size_t index) {
    const DistinctContract* stated = signature.distinct != nullptr ? signature.distinct->of(usr) : nullptr;
    return static_cast<std::uint32_t>(contract.parameters + (stated != nullptr ? stated->premises.size() : 0) + index);
}

bool enter_pointees(BodyLowering& body, Locals& entry) {
    if (body.signature.observed == nullptr) {
        return true;
    }
    return std::ranges::all_of(body.signature.observed->pointees, [&](const PointeeContract::Pointee& pointee) {
        return pointee.parameter < body.parameters.size() &&
               object_place(body, entry, body.parameters[pointee.parameter]).has_value();
    });
}

std::optional<Expr> entered_pointee(const BodyLowering& body, const Local& local,
                                    const source::SourceLocation& location) {
    const PointeeContract* contract = body.signature.observed;
    if (contract == nullptr || !local.is_deref() || !local.path.empty()) {
        return std::nullopt;
    }
    for (std::size_t index = 0; index < contract->pointees.size(); ++index) {
        const PointeeContract::Pointee& pointee = contract->pointees[index];
        if (pointee.parameter >= body.parameters.size() ||
            clang_equalCursors(body.parameters[pointee.parameter], local.declaration) == 0) {
            continue;
        }
        const std::size_t stated =
            body.signature.stated_distinct != nullptr ? body.signature.stated_distinct->premises.size() : 0;
        Expr value;
        value.type = pointee.type;
        value.location = location;
        value.node = ParameterRef{static_cast<std::uint32_t>(contract->parameters + stated + index), pointee.spelling};
        return value;
    }
    return std::nullopt;
}

bool return_pointees(const BodyLowering& body, const Locals& locals, CXCursor at, std::vector<Expr>& operands) {
    if (body.signature.observed == nullptr) {
        return true;
    }
    for (const PointeeContract::Pointee& pointee : body.signature.observed->pointees) {
        const std::optional<std::size_t> place =
            pointee.parameter < body.parameters.size()
                ? pointee_place(locals, body.parameters, body.parameters[pointee.parameter], {}, {})
                : std::nullopt;
        if (!place) {
            return false;
        }
        operands.push_back(read_place(locals, *place, at));
    }
    return true;
}

bool hand_pointees(BodyLowering& body, CXCursor call, Locals& state) {
    if (body.signature.clause || body.signature.pointees == nullptr) {
        return true;
    }
    const CXCursor callee = clang_getCursorReferenced(call);
    const PointeeContract* contract =
        clang_Cursor_isNull(callee) != 0 ? nullptr : body.signature.pointees->of(symbol_of(callee));
    if (contract == nullptr) {
        return true;
    }
    for (const PointeeContract::Pointee& pointee : contract->pointees) {
        const std::optional<CXCursor> pointer =
            handed_parameter(call_argument(call, callee, pointee.parameter), body.parameters);
        if (!pointer) {
            body.rejection = unfollowed(callee, pointee);
            return false;
        }
        if (!object_place(body, state, *pointer)) {
            return false;
        }
    }
    return true;
}

std::optional<std::string> pointee_arguments(const Signature& signature, const Locals& locals, Call& call,
                                             CXCursor callee, CXCursor at) {
    const PointeeContract* contract = signature.pointees != nullptr ? signature.pointees->of(call.callee_usr) : nullptr;
    if (contract == nullptr) {
        return std::nullopt;
    }
    for (const PointeeContract::Pointee& pointee : contract->pointees) {
        const std::optional<CXCursor> pointer =
            signature.clause ? std::nullopt
                             : handed_parameter(call_argument(at, callee, pointee.parameter), signature.parameters);
        const std::optional<std::size_t> place =
            pointer ? pointee_place(locals, signature.parameters, *pointer, {}, {}) : std::nullopt;
        if (!place) {
            return unfollowed(callee, pointee);
        }
        call.arguments.push_back(read_place(locals, *place, at));
    }
    return std::nullopt;
}

std::optional<std::vector<HandedPointee>> handed_pointees(const BodyLowering& body, const Locals& state, CXCursor call,
                                                          CXCursor callee, const Call& lowered) {
    std::vector<HandedPointee> handed;
    const PointeeContract* contract =
        body.signature.pointees != nullptr ? body.signature.pointees->of(lowered.callee_usr) : nullptr;
    if (contract == nullptr) {
        return handed;
    }
    for (std::size_t index = 0; index < contract->pointees.size(); ++index) {
        const PointeeContract::Pointee& pointee = contract->pointees[index];
        const std::optional<CXCursor> pointer =
            handed_parameter(call_argument(call, callee, pointee.parameter), body.parameters);
        const std::optional<std::size_t> place =
            pointer ? pointee_place(state, body.parameters, *pointer, {}, {}) : std::nullopt;
        if (!place) {
            return std::nullopt;
        }
        handed.push_back(HandedPointee{pointee_position(body.signature, lowered.callee_usr, *contract, index), *place,
                                       pointee.written});
    }
    return handed;
}

} // namespace cppl::clangbridge::detail
