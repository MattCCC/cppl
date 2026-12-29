#include "bound_members.hpp"

#include "access.hpp"
#include "collect.hpp"
#include "constructors.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/storage.hpp"
#include "distinct_objects.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinement_scope.hpp"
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

// The reference members a destructor writes through (SPEC.md CLASS-044, RFC
// 0076): which members of a class are followed, the parameter a constructor
// binds each to, the parameter a destructor takes each as, the place its body
// holds it in, and the entry a local of the class records its binding in.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::record_fields;
using bridge::record_has_base;
using bridge::strip_parens;
using bridge::take;

namespace {

// A member is read in a clause before the clause knows where the object's
// value stands among the parameters, so it names the value from below the
// values a contract speaks of through its pointers (pointee_values.cpp), and
// `restate` gives it its position.
constexpr std::uint32_t kBound = std::numeric_limits<std::uint32_t>::max() - 0x20000U;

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

// How often anything inside `root` names `declaration`.
struct Uses {
    CXCursor declaration = clang_getNullCursor();
    unsigned count = 0;
};

unsigned uses_of(CXCursor root, CXCursor declaration) {
    Uses uses{declaration};
    clang_visitChildren(
        root,
        [](CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
            auto& counting = *static_cast<Uses*>(data);
            if (clang_getCursorKind(cursor) == CXCursor_DeclRefExpr &&
                clang_equalCursors(clang_getCursorReferenced(cursor), counting.declaration) != 0) {
                ++counting.count;
            }
            return CXChildVisit_Recurse;
        },
        &uses);
    return uses.count;
}

// The name `value` is, through the parentheses, the braces and the conversions
// that hold nothing else.
CXCursor sole_name(CXCursor value) {
    CXCursor current = strip_parens(value);
    for (unsigned depth = 0; depth < kMaxPlaceDepth; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(current);
        if (kind != CXCursor_UnexposedExpr && kind != CXCursor_InitListExpr && kind != CXCursor_ParenExpr) {
            break;
        }
        const std::vector<CXCursor> inner = children_of(current);
        if (inner.size() != 1) {
            break;
        }
        current = strip_parens(inner.front());
    }
    return current;
}

} // namespace

std::vector<BoundMember> bound_members(CXType record, const RefinementScope* refinements) {
    const CXType canonical = clang_getCanonicalType(record);
    const CXCursor declaration = clang_getTypeDeclaration(canonical);
    if (canonical.kind != CXType_Record || clang_getCursorKind(declaration) == CXCursor_UnionDecl ||
        record_has_base(canonical)) {
        return {};
    }
    // A refinement is named through an alias, so where the unit declares any
    // the object's type is read only where it is written as the type itself.
    const bool refined = refinements != nullptr && refinements->begin() != refinements->end();
    std::vector<BoundMember> members;
    const std::vector<CXCursor> fields = record_fields(canonical);
    for (std::size_t ordinal = 0; ordinal < fields.size(); ++ordinal) {
        const CXType declared = clang_getCursorType(fields[ordinal]);
        const CXType written = clang_getCanonicalType(declared);
        if (written.kind == CXType_RValueReference) {
            return {};
        }
        if (written.kind != CXType_LValueReference) {
            continue;
        }
        const CXType object = clang_getPointeeType(written);
        if (clang_isConstQualifiedType(object) != 0 || clang_isVolatileQualifiedType(object) != 0 ||
            !integral(object.kind) ||
            (refined && (declared.kind != CXType_LValueReference || !integral(clang_getPointeeType(declared).kind)))) {
            return {};
        }
        Type type = convert_type(object, 0, ReferenceModel::Opaque, refinements);
        if ((type.kind != TypeKind::Int && type.kind != TypeKind::Bool) || !type.refinements.empty()) {
            return {};
        }
        members.push_back(BoundMember{fields[ordinal], static_cast<std::uint32_t>(ordinal), std::move(type),
                                      take(clang_getCursorSpelling(fields[ordinal]))});
    }
    // Beside such members the class holds nothing: its object has no place of
    // its own, so no value of the class is ever stated without them.
    if (members.size() != fields.size()) {
        return {};
    }
    return members;
}

std::expected<std::vector<std::uint32_t>, std::string> bound_parameters(CXCursor definition,
                                                                        const std::vector<BoundMember>& members) {
    const std::expected<ConstructorParts, std::string> parts = constructor_parts(definition);
    if (!parts) {
        return std::unexpected(parts.error());
    }
    if (parts->delegation.has_value()) {
        return std::unexpected("it delegates to another constructor, and a reference member is bound only by the "
                               "constructor that names it (SPEC.md CLASS-044)");
    }
    const std::vector<CXCursor> parameters = parameters_of(definition);
    std::vector<std::uint32_t> bound;
    bound.reserve(members.size());
    for (const BoundMember& member : members) {
        const std::string refusal =
            "its reference member '" + member.spelling +
            "' is bound to anything but a parameter the constructor takes by reference to the member's type and "
            "names nowhere else (SPEC.md CLASS-044)";
        const auto initializer = std::ranges::find_if(parts->references, [&](const MemberInitializer& stated) {
            return clang_equalCursors(stated.field, member.field) != 0;
        });
        if (initializer == parts->references.end()) {
            return std::unexpected(refusal);
        }
        const CXCursor named = sole_name(initializer->value);
        const CXCursor declaration = clang_getCursorReferenced(named);
        const auto parameter = std::ranges::find_if(
            parameters, [&](CXCursor candidate) { return clang_equalCursors(candidate, declaration) != 0; });
        if (clang_getCursorKind(named) != CXCursor_DeclRefExpr || parameter == parameters.end()) {
            return std::unexpected(refusal);
        }
        const CXType taken = clang_getCanonicalType(clang_getCursorType(*parameter));
        const CXType designated = clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(member.field)));
        if (taken.kind != CXType_LValueReference || clang_equalTypes(clang_getPointeeType(taken), designated) == 0 ||
            uses_of(definition, *parameter) != 1) {
            return std::unexpected(refusal);
        }
        bound.push_back(static_cast<std::uint32_t>(parameter - parameters.begin()));
    }
    return bound;
}

bool binds_member(CXCursor parameter, const RefinementScope* refinements) {
    const CXCursor constructor = clang_getCursorSemanticParent(parameter);
    if (clang_getCursorKind(constructor) != CXCursor_Constructor || clang_isCursorDefinition(constructor) == 0) {
        return false;
    }
    const std::vector<BoundMember> members =
        bound_members(clang_getCursorType(enclosing_record(constructor)), refinements);
    if (members.empty()) {
        return false;
    }
    const std::expected<std::vector<std::uint32_t>, std::string> bound = bound_parameters(constructor, members);
    const std::vector<CXCursor> parameters = parameters_of(constructor);
    const auto own = std::ranges::find_if(
        parameters, [&](CXCursor candidate) { return clang_equalCursors(candidate, parameter) != 0; });
    return bound.has_value() && own != parameters.end() &&
           std::ranges::contains(*bound, static_cast<std::uint32_t>(own - parameters.begin()));
}

void BoundMembers::read(const Collector& collector, const RefinementScope* refinements) {
    for (const CXCursor& at : collector.selected) {
        if (clang_getCursorKind(at) != CXCursor_Destructor) {
            continue;
        }
        std::vector<BoundMember> members = bound_members(clang_getCursorType(enclosing_record(at)), refinements);
        const std::expected<Receiver, std::string> receiver = receiver_of(at, refinements);
        const std::size_t offset = physical_offset(at);
        if (members.empty() || !receiver.has_value() || this->at(offset) != nullptr) {
            continue;
        }
        contracts_.push_back(BoundContract{offset, receiver->leaves.size(), std::move(members)});
        named_.emplace_back(symbol_of(at), contracts_.size() - 1);
    }
}

const BoundContract* BoundMembers::at(std::size_t offset) const {
    const auto found = std::ranges::find(contracts_, offset, &BoundContract::offset);
    return found == contracts_.end() ? nullptr : &*found;
}

const BoundContract* BoundMembers::of(const std::string& usr) const {
    const auto found = std::ranges::find(named_, usr, &std::pair<std::string, std::size_t>::first);
    return found == named_.end() ? nullptr : &contracts_[found->second];
}

const BoundContract* BoundMembers::standing(const Function& function, const Selection& selection) const {
    if (contracts_.empty()) {
        return nullptr;
    }
    const bool probe =
        !selection.specification_prefix.empty() && function.name.starts_with(selection.specification_prefix);
    if (!probe) {
        return function.primary_usr.empty() ? at(function.analysis_offset) : nullptr;
    }
    if (std::ranges::contains(selection.prefix_probes, function.name)) {
        return nullptr;
    }
    const auto stating = std::ranges::find(selection.contract_probes, function.name, &Selection::ClauseOwner::probe);
    return stating == selection.contract_probes.end() ? nullptr : at(stating->function_offset);
}

void BoundMembers::restate(Function& function, const Selection& selection) const {
    const BoundContract* contract = standing(function, selection);
    if (contract == nullptr || function.parameters.size() < contract->parameters) {
        return;
    }
    const bool probe =
        !selection.specification_prefix.empty() && function.name.starts_with(selection.specification_prefix);
    if (probe && !take_after(function, static_cast<std::uint32_t>(contract->parameters),
                             static_cast<std::uint32_t>(contract->members.size()), kBound)) {
        function.returned_value.reset();
        function.capabilities.clear();
        function.body_rejection = "a clause of a destructor's contract speaking of the object a reference member "
                                  "designates names an indexed refinement, which is not modeled beside it (SPEC.md "
                                  "CLASS-044)";
    }
    std::vector<Parameter> taken;
    taken.reserve(contract->members.size());
    for (const BoundMember& member : contract->members) {
        taken.push_back(Parameter{member.spelling, member.type, source::ParameterPassing::MutableReference});
    }
    function.parameters.insert(function.parameters.begin() + static_cast<std::ptrdiff_t>(contract->parameters),
                               std::make_move_iterator(taken.begin()), std::make_move_iterator(taken.end()));
}

std::optional<std::size_t> bound_member_named(CXCursor cursor, const BoundContract& contract) {
    const CXCursor named = strip_parens(cursor);
    if (clang_getCursorKind(named) != CXCursor_MemberRefExpr || !on_implicit_object(named)) {
        return std::nullopt;
    }
    const CXCursor field = clang_getCursorReferenced(named);
    const auto member = std::ranges::find_if(
        contract.members, [&](const BoundMember& bound) { return clang_equalCursors(bound.field, field) != 0; });
    return member == contract.members.end()
               ? std::nullopt
               : std::optional<std::size_t>{static_cast<std::size_t>(member - contract.members.begin())};
}

std::optional<Expr> stated_bound_member(CXCursor cursor, const Signature& signature) {
    if (!signature.clause || signature.bound_stated == nullptr) {
        return std::nullopt;
    }
    const std::optional<std::size_t> member = bound_member_named(cursor, *signature.bound_stated);
    if (!member.has_value()) {
        return std::nullopt;
    }
    const BoundMember& bound = signature.bound_stated->members[*member];
    Expr read;
    read.type = bound.type;
    read.location = bridge::presumed_location(clang_getCursorLocation(cursor));
    read.node = ParameterRef{kBound - static_cast<std::uint32_t>(*member), bound.spelling};
    return read;
}

std::optional<std::size_t> bound_place(CXCursor cursor, const Locals& locals, const Signature& signature) {
    if (signature.clause || signature.bound == nullptr) {
        return std::nullopt;
    }
    const std::optional<std::size_t> member = bound_member_named(cursor, *signature.bound);
    return member.has_value() ? find_local(locals, signature.bound->members[*member].field, {}) : std::nullopt;
}

void enter_bound(BodyLowering& body, Locals& entry) {
    if (body.signature.bound == nullptr) {
        return;
    }
    for (const BoundMember& member : body.signature.bound->members) {
        Local place;
        place.declaration = member.field;
        place.version = body.next_version++;
        place.type = member.type;
        place.external = true;
        place.spelling = member.spelling;
        place.refinement_owed = place.version;
        body.valid_versions.insert(place.version);
        entry.push_back(std::move(place));
    }
}

std::optional<Expr> entered_bound(const BodyLowering& body, const Local& local,
                                  const source::SourceLocation& location) {
    const BoundContract* contract = body.signature.bound;
    if (contract == nullptr || !local.path.empty() || local.is_deref()) {
        return std::nullopt;
    }
    for (std::size_t index = 0; index < contract->members.size(); ++index) {
        if (clang_equalCursors(contract->members[index].field, local.declaration) == 0) {
            continue;
        }
        Expr value;
        value.type = contract->members[index].type;
        value.location = location;
        value.node =
            ParameterRef{static_cast<std::uint32_t>(contract->parameters + index), contract->members[index].spelling};
        return value;
    }
    return std::nullopt;
}

bool return_bound(const BodyLowering& body, const Locals& locals, CXCursor at, std::vector<Expr>& operands) {
    if (body.signature.bound == nullptr) {
        return true;
    }
    for (const BoundMember& member : body.signature.bound->members) {
        const std::optional<std::size_t> place = find_local(locals, member.field, {});
        if (!place.has_value()) {
            return false;
        }
        operands.push_back(read_place(locals, *place, at));
    }
    return true;
}

std::optional<std::size_t> bound_referent(const Locals& locals, CXCursor declaration, std::uint32_t ordinal) {
    for (const Local& local : locals) {
        if (local.referent.has_value() && local.path.size() == 1 && local.path.front().kind == PlaceStep::Kind::Field &&
            local.path.front().index == ordinal && clang_equalCursors(local.declaration, declaration) != 0) {
            return local.referent;
        }
    }
    return std::nullopt;
}

} // namespace cppl::clangbridge::detail
