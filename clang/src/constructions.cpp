#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "constructors.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/storage.hpp"
#include "default_arguments.hpp"
#include "defaulted_members.hpp"
#include "expressions.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "static_storage.hpp"
#include "types.hpp"
#include "unsafe.hpp"
#include "write_scan.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// Construction by a constructor the program provides (SPEC.md CONTRACT-011,
// CLASS-004, REFINEOBL-007, DEFINEDBEHAVIOR-010).
//
// A constructor initializes its object in the order C++ runs it: each data
// member, in declaration order, from its mem-initializer when one is written,
// else from its default member initializer when it has one, else not at all;
// then the body (C++ [class.base.init]). A member nothing initializes holds an
// indeterminate value, exactly as a member of a local default-initialized does,
// so it is a place with a flag false until a write assigns it.
//
// The places a construction initializes are its summary to a caller: those a
// mem-initializer or a default member initializer gives a value, and those the
// body may write. The constructor owes each of them assigned on every path that
// returns normally, and the caller supposes each assigned and every other place
// of the object indeterminate. Nothing is ever supposed initialized that the
// constructor was not checked to have initialized.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::record_fields;
using bridge::take;

namespace {

// A member's value as the receiver spells it, `this->m.x`, as a local `t`
// spells it, `t.m.x`.
std::string member_of(const std::string& local, const std::string& receiver_spelling) {
    constexpr std::string_view kObject = "this->";
    const std::string member =
        receiver_spelling.starts_with(kObject) ? receiver_spelling.substr(kObject.size()) : receiver_spelling;
    return local + "." + member;
}

// The constant Clang evaluates `value` to, when it is an integer.
std::optional<std::int64_t> evaluated_constant(CXCursor value) {
    CXEvalResult result = clang_Cursor_Evaluate(value);
    if (result == nullptr) {
        return std::nullopt;
    }
    std::optional<std::int64_t> constant;
    if (clang_EvalResult_getKind(result) == CXEval_Int && clang_EvalResult_isUnsignedInt(result) == 0) {
        constant = clang_EvalResult_getAsLongLong(result);
    } else if (clang_EvalResult_getKind(result) == CXEval_Int && clang_EvalResult_getAsUnsigned(result) == 0) {
        constant = 0;
    }
    clang_EvalResult_dispose(result);
    return constant;
}

// Whether `cursor` names the variable `declaration` anywhere inside it.
bool names(CXCursor cursor, CXCursor declaration) {
    struct Search {
        CXCursor declaration = clang_getNullCursor();
        bool found = false;
    };
    Search search{.declaration = declaration};
    const auto visit = [](CXCursor child, CXCursor, CXClientData data) {
        auto& state = *static_cast<Search*>(data);
        if (clang_getCursorKind(child) == CXCursor_DeclRefExpr &&
            clang_equalCursors(clang_getCursorReferenced(child), state.declaration) != 0) {
            state.found = true;
            return CXChildVisit_Break;
        }
        return CXChildVisit_Recurse;
    };
    if (visit(cursor, clang_getNullCursor(), &search) == CXChildVisit_Break) {
        return true;
    }
    clang_visitChildren(cursor, visit, &search);
    return search.found;
}

// What the argument of a delegating or a base initializer may evaluate.
struct ArgumentScan {
    CXCursor owner = clang_getNullCursor(); // the constructor whose initializer holds it
    UnsafeEffects* unsafe = nullptr;        // which functions may write storage nothing names
    std::size_t remaining = 4096;
};

std::optional<std::string> argument_refusal(CXCursor construction, CXCursor target, unsigned index, ArgumentScan& scan,
                                            unsigned depth);

// Whether `constructor` takes a parameter by reference to const that its unsafe
// code may write through (TRUST.md TCB-UNSAFE-004).
bool writes_read_only_parameter(UnsafeEffects* effects, CXCursor constructor) {
    return writes_unsafely(effects, constructor) &&
           std::ranges::any_of(parameters_of(constructor), [](CXCursor parameter) {
               return source::aliases_storage(passing_of(clang_getCursorType(parameter)));
           });
}

// Whether `record` has a direct base other than `constructed`, every one where
// that is null, whose destruction runs a destructor of the program's.
bool other_base_destroyed(CXType record, std::optional<CXType> constructed) {
    struct Search {
        std::optional<CXType> constructed;
        bool found = false;
    };
    Search search{.constructed = constructed};
    clang_visitCXXBaseClasses(
        record,
        [](CXCursor base, CXClientData data) {
            auto& state = *static_cast<Search*>(data);
            const CXType type = clang_getCanonicalType(clang_getCursorType(base));
            if (state.constructed.has_value() && clang_equalTypes(*state.constructed, type) != 0) {
                return CXVisit_Continue;
            }
            state.found = requires_program_destruction(type);
            return state.found ? CXVisit_Break : CXVisit_Continue;
        },
        &search);
    return search.found;
}

// Why the call `cursor`, in such an argument, is not one that only yields a
// value: one that runs on an object, which here could only be the one under
// construction, or that may write storage it is handed or storage nothing
// names. What it returns is what its callee's contract states, or its value
// where the callee is pure; any other callee is refused where the argument is
// lowered, as every call is (SPEC.md CLASS-019, CONTRACTCOMP-001).
std::optional<std::string> called_refusal(CXCursor cursor, ArgumentScan& scan, unsigned depth) {
    const CXCursor callee = clang_getCursorReferenced(cursor);
    if (clang_Cursor_isNull(callee) != 0 ||
        (clang_getCursorKind(callee) != CXCursor_FunctionDecl && clang_getCursorKind(callee) != CXCursor_CXXMethod) ||
        has_implicit_object(callee) || explicit_object_member(callee)) {
        return "it calls what is not a function named without an object";
    }
    if (writes_of(cursor, scan.unsafe).has_value()) {
        return "it calls '" + qualified_name_of(callee) + "', which may write storage";
    }
    const int count = call_argument_count(cursor, callee);
    if (count < 0 || count > 256 || operator_form(cursor, callee) || static_operator_form(cursor, callee)) {
        return "the arguments of its call of '" + qualified_name_of(callee) + "' are not resolved";
    }
    for (int index = 0; index < count; ++index) {
        if (std::optional<std::string> refused =
                argument_refusal(cursor, callee, static_cast<unsigned>(index), scan, depth + 1)) {
            return refused;
        }
    }
    return std::nullopt;
}

// Why `cursor` is not a value the argument of a delegating or a base
// initializer may be, where it is not. The argument is evaluated before any
// member of this object is initialized, in an order C++ leaves open among the
// arguments, so it may read the constructor's own parameters and
// constants and call functions that write nothing: each order then yields the
// same values. The ordinary expression lowering still owes all arithmetic
// definedness and each called function's precondition.
std::optional<std::string> value_refusal(CXCursor cursor, ArgumentScan& scan, unsigned depth) {
    if (depth > kMaxExpressionDepth || scan.remaining == 0) {
        return "it nests deeper than this implementation reads";
    }
    --scan.remaining;
    const char* const other = "it is not an expression of the constructor's parameters, constants and calls alone";
    if (clang_isVolatileQualifiedType(clang_getCursorType(cursor)) != 0) {
        return "it reads a volatile object";
    }
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_IntegerLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_CXXBoolLiteralExpr:
        case CXCursor_TypeRef:
        case CXCursor_NamespaceRef:
        case CXCursor_TemplateRef:
            break;
        case CXCursor_CallExpr:
            // A copy C++ defines memberwise is the value it copies.
            if (clang_getCursorKind(clang_getCursorReferenced(cursor)) == CXCursor_Constructor) {
                if (const std::expected<CXCursor, std::string> copied = aggregates::copied_operand(cursor)) {
                    return value_refusal(*copied, scan, depth + 1);
                }
            }
            return called_refusal(cursor, scan, depth);
        // A member of a parameter's object; one named alone is the receiver's.
        case CXCursor_MemberRefExpr: {
            const std::vector<CXCursor> parts = children_of(cursor);
            const auto object = std::ranges::find_if(
                parts, [](CXCursor part) { return clang_isExpression(clang_getCursorKind(part)) != 0; });
            if (clang_getCursorKind(clang_getCursorReferenced(cursor)) != CXCursor_FieldDecl || object == parts.end() ||
                clang_getCanonicalType(clang_getCursorType(*object)).kind != CXType_Record) {
                return other;
            }
            break;
        }
        case CXCursor_DeclRefExpr: {
            const CXCursor declaration = clang_getCursorReferenced(cursor);
            if (clang_getCursorKind(declaration) == CXCursor_EnumConstantDecl) {
                break;
            }
            // A constant of static storage is its value (expressions.cpp); any
            // other may be changed by any code that can name it.
            if (std::optional<std::string> shared = shared_storage_refusal(declaration)) {
                return shared;
            }
            if (clang_getCursorKind(declaration) == CXCursor_VarDecl &&
                clang_Cursor_hasVarDeclGlobalStorage(declaration) != 0) {
                break;
            }
            if (clang_getCursorKind(declaration) != CXCursor_ParmDecl ||
                clang_equalCursors(clang_getCanonicalCursor(clang_getCursorSemanticParent(declaration)),
                                   clang_getCanonicalCursor(scan.owner)) == 0) {
                return other;
            }
            const CXType type = clang_getCanonicalType(clang_getCursorType(declaration));
            const bool reference = type.kind == CXType_LValueReference || type.kind == CXType_RValueReference;
            if (reference ? source::may_write(passing_of(type)) ||
                                clang_isVolatileQualifiedType(clang_getPointeeType(type)) != 0
                          : clang_isVolatileQualifiedType(type) != 0) {
                return "it reads parameter '" + take(clang_getCursorSpelling(declaration)) +
                       "', a reference to storage its caller holds and may change";
            }
            break;
        }
        case CXCursor_BinaryOperator: {
            const auto operation = clang_getCursorBinaryOperatorKind(cursor);
            if (operation == CXBinaryOperator_Assign || operation == CXBinaryOperator_Comma ||
                operation == CXBinaryOperator_Invalid) {
                return other;
            }
            break;
        }
        case CXCursor_UnaryOperator: {
            const auto operation = clang_getCursorUnaryOperatorKind(cursor);
            if (operation != CXUnaryOperator_Plus && operation != CXUnaryOperator_Minus &&
                operation != CXUnaryOperator_Not && operation != CXUnaryOperator_LNot) {
                return other;
            }
            break;
        }
        case CXCursor_ParenExpr:
        case CXCursor_UnexposedExpr:
        case CXCursor_ConditionalOperator:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
            break;
        default:
            return other;
    }
    for (const CXCursor child : children_of(cursor)) {
        if (std::optional<std::string> refused = value_refusal(child, scan, depth + 1)) {
            return refused;
        }
    }
    return std::nullopt;
}

// Why argument `index` of `construction`, a call of `target`, is not such a
// value, where it is not. A default is read as `target` states it, since the
// call does not show it (SPEC.md R.16).
std::optional<std::string> argument_refusal(CXCursor construction, CXCursor target, unsigned index, ArgumentScan& scan,
                                            unsigned depth) {
    const CXCursor argument = clang_Cursor_getArgument(construction, index);
    if (!is_default_argument(argument)) {
        return value_refusal(argument, scan, depth);
    }
    const std::expected<CXCursor, std::string> stated = default_argument_of(target, index);
    if (!stated) {
        return stated.error();
    }
    std::optional<std::string> refused = value_refusal(*stated, scan, depth);
    return refused ? std::optional<std::string>("the default argument of " + default_owner(target, index) +
                                                " is no such value: " + *refused)
                   : std::nullopt;
}

} // namespace

std::expected<BodyLowering::ConstructionPlan, std::string> BodyLowering::plan_construction(CXCursor definition,
                                                                                           const Receiver& receiver,
                                                                                           unsigned delegation_depth) {
    if (delegation_depth >= 32)
        return std::unexpected("constructor delegation exceeds the supported depth");
    const std::expected<ConstructorParts, std::string> parts = constructor_parts(definition);
    if (!parts) {
        return std::unexpected(parts.error());
    }
    ConstructionPlan plan;
    plan.initialized.assign(receiver.leaves.size(), false);
    const CXType record = clang_getCanonicalType(clang_getCursorType(receiver.record));
    if (parts->delegation) {
        const auto construction = *parts->delegation;
        const auto target = clang_getCursorReferenced(construction);
        const auto target_definition = clang_getCursorDefinition(target);
        if (clang_Cursor_isNull(target_definition) || !signature.verified ||
            !std::ranges::contains(*signature.verified, physical_offset(clang_getCanonicalCursor(target))))
            return std::unexpected("delegation requires a verified target definition in this unit");
        auto target_receiver = receiver_of(target, refinements);
        if (!target_receiver || !clang_equalCursors(target_receiver->record, receiver.record) ||
            target_receiver->leaves.size() != receiver.leaves.size())
            return std::unexpected("the target constructor has a different receiver model");
        for (std::size_t i = 0; i < receiver.leaves.size(); ++i) {
            const auto& a = receiver.leaves[i];
            const auto& b = target_receiver->leaves[i];
            if (a.path != b.path || !same_modeled_value(a.type, b.type) || a.type.refinements != b.type.refinements)
                return std::unexpected("the delegated receiver does not identify the same typed subobjects");
        }
        const int count = clang_Cursor_getNumArguments(construction);
        if (count < 0 || count != clang_Cursor_getNumArguments(target) || count > 256)
            return std::unexpected("the delegated constructor has unresolved arguments");
        if (writes_read_only_parameter(unsafe_effects, target))
            return std::unexpected("the target constructor's unsafe code may write storage it is handed by "
                                   "reference to const (TRUST.md TCB-UNSAFE-004)");
        ArgumentScan scan{.owner = definition, .unsafe = unsafe_effects};
        for (int i = 0; i < count; ++i) {
            if (std::optional<std::string> refused =
                    argument_refusal(construction, target, static_cast<unsigned>(i), scan, 0))
                return std::unexpected(
                    "a delegated argument may read the constructing receiver or have an unmodeled effect: " + *refused +
                    " (SPEC.md CLASS-019)");
        }
        auto target_plan = plan_construction(target_definition, *target_receiver, delegation_depth + 1);
        if (!target_plan)
            return std::unexpected("delegated construction: " + target_plan.error());
        if (target_plan->initialized.size() != receiver.leaves.size())
            return std::unexpected("the delegated initialization summary has a different receiver domain");
        plan.initialized = std::move(target_plan->initialized);
        ConstructionStep action;
        action.at = construction;
        action.subobject_call = construction;
        for (std::size_t i = 0; i < plan.initialized.size(); ++i)
            action.receiver_embedding.emplace_back(i, plan.initialized[i]);
        plan.steps.push_back(std::move(action));
        // The target may leave some scalar members indeterminate. Only the
        // normal-return summary of the target is assumed at the start of this
        // constructor's body. This body's own writes may extend the final
        // initialized set, and every such flag is owed at its normal returns.
        Locals places;
        for (const auto& leaf : receiver.leaves)
            places.push_back(
                Local{.declaration = receiver.record, .type = leaf.type, .path = leaf.path, .spelling = leaf.spelling});
        std::vector<bool> written(places.size(), false);
        mark_writes(parts->body, places, written);
        for (std::size_t i = 0; i < written.size(); ++i)
            plan.initialized[i] = plan.initialized[i] || written[i];
        plan.delegation = construction;
        return plan;
    }
    const std::vector<CXCursor> fields = record_fields(record);
    // Record the exact receiver-field embedding of each explicit base
    // initializer. For a nonvirtual hierarchy the base's complete ordered
    // receiver is embedded as a contiguous field range. Its own constructor
    // plan is checked recursively, including each ancestor's initialization.
    if (effectful_base_construction(record)) {
        const auto decomposed = bridge::decomposed_bases(record);
        if (decomposed.empty())
            return std::unexpected("effectful base construction has no structural embedding");
        for (const auto base : decomposed) {
            if ((user_constructor(base) || effectful_base_construction(base)) &&
                std::ranges::none_of(parts->bases, [&](const BaseInitializer& init) {
                    return init.provided && clang_equalTypes(init.type, base);
                }))
                return std::unexpected("a provided base constructor has no explicit call in the construction plan");
        }
    }
    struct BasePlan {
        const BaseInitializer* written;
        std::vector<std::size_t> positions;
    };
    std::vector<BasePlan> bases;
    std::size_t empty_calls = 0;
    std::vector<bool> explicit_field(fields.size(), false);
    for (const auto& base : parts->bases) {
        auto positions = bridge::base_positions(base.type, record);
        if (!positions || positions->size() != record_fields(base.type).size())
            return std::unexpected("an explicit base has no exact receiver-field embedding");
        if (positions->empty()) {
            if (base.provided) {
                ++empty_calls;
                continue;
            }
            const auto list = aggregates::braced_list(base.value);
            if (!base.value_initialized && (clang_Cursor_isNull(list) || !children_of(list).empty()))
                return std::unexpected("an empty base initializer is not an empty aggregate list");
            continue;
        }
        for (std::size_t i = 0; i < positions->size(); ++i) {
            const auto at = (*positions)[i];
            if (at >= fields.size() || explicit_field[at] || at != positions->front() + i)
                return std::unexpected("explicit base fields overlap or are not in construction order");
            explicit_field[at] = true;
        }
        bases.push_back(BasePlan{&base, std::move(*positions)});
    }
    // CLASS-019. Constructor parameters for the receiver are in the target's
    // leaf order. A base renumbers its fields, a member adds one path step.
    const auto append_call = [&](CXCursor construction, CXType type, const std::vector<std::size_t>& positions,
                                 bool member) -> std::expected<void, std::string> {
        if (member && positions.size() != 1)
            return std::unexpected("a member construction has no unique field");
        const auto target = clang_getCursorReferenced(construction);
        const auto target_definition = clang_getCursorDefinition(target);
        if (clang_Cursor_isNull(target_definition) || !signature.verified ||
            !std::ranges::contains(*signature.verified, physical_offset(clang_getCanonicalCursor(target))))
            return std::unexpected(member ? "a member constructor must have a verified local definition"
                                          : "a provided base constructor must have a verified local definition");
        auto subobject = receiver_of(target, refinements);
        if (!subobject || !clang_equalTypes(clang_getCanonicalType(clang_getCursorType(subobject->record)), type))
            return std::unexpected("the provided subobject constructor has a different receiver type");
        const int count = clang_Cursor_getNumArguments(construction);
        if (count < 0 || count != clang_Cursor_getNumArguments(target) || count > 256)
            return std::unexpected("the subobject constructor's arguments are not resolved");
        if (writes_read_only_parameter(unsafe_effects, target))
            return std::unexpected("the subobject constructor's unsafe code may write storage it is handed by "
                                   "reference to const (TRUST.md TCB-UNSAFE-004)");
        ArgumentScan scan{.owner = definition, .unsafe = unsafe_effects};
        for (int i = 0; i < count; ++i) {
            if (std::optional<std::string> refused =
                    argument_refusal(construction, target, static_cast<unsigned>(i), scan, 0))
                return std::unexpected("a subobject constructor argument may access the receiver or have an effect: " +
                                       *refused + " (SPEC.md CLASS-019)");
        }
        auto target_plan = plan_construction(target_definition, *subobject, delegation_depth + 1);
        if (!target_plan || target_plan->initialized.size() != subobject->leaves.size())
            return std::unexpected("the subobject constructor's initialization summary is unresolved");
        ConstructionStep call;
        call.at = construction;
        call.subobject_call = construction;
        std::vector<bool> mapped(receiver.leaves.size(), false);
        for (std::size_t i = 0; i < subobject->leaves.size(); ++i) {
            const auto& leaf = subobject->leaves[i];
            auto path = leaf.path;
            if (member) {
                path.insert(path.begin(),
                            PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(positions.front())});
            } else {
                if (path.empty() || path.front().kind != PlaceStep::Kind::Field ||
                    path.front().index >= positions.size())
                    return std::unexpected("a subobject receiver leaf has no field embedding");
                path.front().index = static_cast<std::uint32_t>(positions[path.front().index]);
            }
            const auto at = receiver.leaf_at(path);
            if (!at || mapped[*at] || plan.initialized[*at] ||
                !same_modeled_value(receiver.leaves[*at].type, leaf.type) ||
                receiver.leaves[*at].type.refinements != leaf.type.refinements)
                return std::unexpected("a subobject receiver leaf has no unique typed enclosing storage");
            mapped[*at] = true;
            const bool ready = target_plan->initialized[i];
            call.receiver_embedding.emplace_back(*at, ready);
            plan.initialized[*at] = ready;
        }
        for (std::size_t i = 0; i < receiver.leaves.size(); ++i) {
            const auto& path = receiver.leaves[i].path;
            if (!path.empty() && path.front().kind == PlaceStep::Kind::Field &&
                std::ranges::contains(positions, path.front().index) && !mapped[i])
                return std::unexpected("the subobject constructor receiver omits a tracked leaf");
        }
        plan.steps.push_back(std::move(call));
        return {};
    };
    // Marks the steps that construct the subobject of `type` planned last with
    // whether an exception leaving one would run a destructor of the program's:
    // that of a base or a member C++ constructed before it, or, where its own
    // constructor does not see to them, of a part of it (SPEC.md CLASS-004,
    // CLASS-020).
    std::size_t marked = 0;
    bool members_destroyed = false;
    const auto constructed = [&](CXType type, bool base, bool called) {
        const bool destroyed = requires_program_destruction(type);
        const bool earlier = other_base_destroyed(record, base ? std::optional<CXType>(type) : std::nullopt) ||
                             (!base && members_destroyed);
        for (; marked < plan.steps.size(); ++marked) {
            plan.steps[marked].unwinds = earlier || (destroyed && !called);
        }
        members_destroyed = members_destroyed || (!base && destroyed);
    };
    // Empty bases still run code. Place them in declaration order before
    // the next nonempty base or the first direct member, even for an object
    // with no scalar leaves at all.
    std::vector<std::pair<std::size_t, const BaseInitializer*>> empty;
    if (empty_calls != 0) {
        std::size_t next = 0;
        for (const auto type : bridge::decomposed_bases(record)) {
            const auto positions = bridge::base_positions(type, record);
            if (!positions)
                return std::unexpected("the direct bases have no exact construction order");
            if (!positions->empty()) {
                for (const auto at : *positions)
                    if (at != next++)
                        return std::unexpected("the direct bases have overlapping or unordered storage");
                continue;
            }
            for (const auto& init : parts->bases)
                if (init.provided && clang_equalTypes(init.type, type))
                    empty.emplace_back(next, &init);
        }
        if (empty.size() != empty_calls || next > fields.size())
            return std::unexpected("an empty base has no unique construction position");
    }
    for (std::size_t index = 0; index <= fields.size(); ++index) {
        for (const auto& [position, init] : empty) {
            if (position == index) {
                if (auto added = append_call(*init->provided, init->type, {}, false); !added)
                    return std::unexpected(added.error());
                constructed(init->type, true, true);
            }
        }
        if (index == fields.size())
            break;
        if (explicit_field[index]) {
            const auto base = std::ranges::find_if(
                bases, [&](const BasePlan& candidate) { return candidate.positions.front() == index; });
            if (base == bases.end())
                continue; // remaining fields of this base
            if (base->written->provided) {
                if (auto added = append_call(*base->written->provided, base->written->type, base->positions, false);
                    !added)
                    return std::unexpected(added.error());
                constructed(base->written->type, true, true);
                continue;
            }
            const auto model =
                convert_type(base->written->type, 0, ReferenceModel::Opaque, refinements, DestructorModel::Scoped);
            const auto spelled = "base " + take(clang_getTypeSpelling(base->written->type));
            std::vector<AggregateLeaf> leaves;
            auto refusal = base->written->value_initialized
                               ? value_initialized(base->written->type, model, spelled, leaves)
                               : collect_leaves(model, base->written->value, spelled, {}, leaves);
            if (refusal)
                return std::unexpected(*refusal);
            std::vector<bool> seen(receiver.leaves.size(), false);
            for (const auto& inner : leaves) {
                auto path = inner.path;
                if (path.empty() || path.front().kind != PlaceStep::Kind::Field ||
                    path.front().index >= base->positions.size() || inner.indeterminate)
                    return std::unexpected("an explicit base initializer has an unmodeled leaf");
                path.front().index = static_cast<std::uint32_t>(base->positions[path.front().index]);
                const auto at = receiver.leaf_at(path);
                if (!at || *at >= seen.size() || seen[*at] || plan.initialized[*at])
                    return std::unexpected("an explicit base initializer does not identify a unique receiver leaf");
                seen[*at] = true;
                ConstructionStep step{*at, inner.initializer, std::nullopt, base->written->value};
                if (inner.value_initialized || inner.member_initializer.has_value()) {
                    step.written = clang_getNullCursor();
                    step.constant = inner.member_initializer.value_or(0);
                }
                plan.steps.push_back(step);
                plan.initialized[*at] = true;
            }
            for (std::size_t i = 0; i < receiver.leaves.size(); ++i) {
                const auto& path = receiver.leaves[i].path;
                if (!path.empty() && path.front().kind == PlaceStep::Kind::Field &&
                    std::ranges::contains(base->positions, path.front().index) && !seen[i])
                    return std::unexpected("an explicit base initializer omits a receiver leaf");
            }
            constructed(base->written->type, true, false);
            continue;
        }
        const CXCursor field = fields[index];
        const std::vector<PlaceStep> path{PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(index)}};
        const std::string spelled = "this->" + take(clang_getCursorSpelling(field));
        const std::optional<std::size_t> leaf = receiver.leaf_at(path);
        const auto written = std::ranges::find_if(parts->members, [&](const MemberInitializer& member) {
            return clang_equalCursors(member.field, field) != 0;
        });
        if (written != parts->members.end()) {
            const auto type = clang_getCanonicalType(clang_getCursorType(field));
            if (type.kind == CXType_Record) {
                if (const auto ctor = provided_construction(written->value)) {
                    if (auto added = append_call(*ctor, type, {index}, true); !added)
                        return std::unexpected(added.error());
                    constructed(type, false, true);
                    continue;
                }
            }
            // A member of class or array type a braced list initializes takes
            // each of its leaves from the list as a local of its type does: an
            // element, a default member initializer or the zero of its type.
            // All are initializations of the one member, so it is complete
            // after the last.
            if (!leaf.has_value()) {
                const auto field_type = clang_getCursorType(field);
                const Type model =
                    convert_type(field_type, 0, ReferenceModel::Opaque, refinements, DestructorModel::Scoped);
                std::vector<AggregateLeaf> leaves;
                const bool zero = implicitly_value_initializes(written->value);
                if (type.kind == CXType_Record && !zero && aggregates::initializes_whole(written->value)) {
                    if (!aggregates::structural(model)) {
                        return std::unexpected("its mem-initializer of member '" + spelled + "' is of type '" +
                                               model.spelling + "', whose members are not all modeled");
                    }
                    ConstructionStep step{0, written->value, std::nullopt, written->value};
                    for (std::size_t at = 0; at < receiver.leaves.size(); ++at) {
                        const std::vector<PlaceStep>& reached = receiver.leaves[at].path;
                        if (!reached.empty() && reached.front() == path.front()) {
                            step.whole.push_back(at);
                            plan.initialized[at] = true;
                        }
                    }
                    if (step.whole.empty()) {
                        return std::unexpected("its member '" + spelled + "' has no place of its object");
                    }
                    plan.steps.push_back(std::move(step));
                    constructed(type, false, false);
                    continue;
                }
                auto refused = zero ? left_out(field_type, model, spelled, path, 0, false,
                                               "its value-initialized member leaves ", leaves)
                                    : collect_leaves(model, written->value, spelled, path, leaves);
                if (refused) {
                    return std::unexpected("its mem-initializer of member '" + spelled +
                                           "' is not modeled: " + *refused);
                }
                for (const AggregateLeaf& inner : leaves) {
                    const std::optional<std::size_t> at = receiver.leaf_at(inner.path);
                    if (!at.has_value() || inner.indeterminate) {
                        return std::unexpected("its member '" + inner.spelling + "' is not one of its object's places");
                    }
                    ConstructionStep step{*at, inner.initializer, std::nullopt, written->value};
                    if (inner.value_initialized || inner.member_initializer.has_value()) {
                        step.written = clang_getNullCursor();
                        step.constant = inner.member_initializer.value_or(0);
                    }
                    plan.steps.push_back(step);
                    plan.initialized[*at] = true;
                }
                constructed(type, false, false);
                continue;
            }
            ConstructionStep step{*leaf, written->value, std::nullopt, written->value};
            // `m{v}` initializes `m` as `m(v)` does, and `m{}` and `m()` give
            // it the zero of its type (C++ [dcl.init]).
            if (clang_getCursorKind(written->value) == CXCursor_InitListExpr) {
                const std::vector<CXCursor> elements = children_of(written->value);
                if (elements.size() > 1) {
                    return std::unexpected("its mem-initializer of member '" + spelled + "' is not one value");
                }
                if (elements.empty()) {
                    step.constant = 0;
                } else {
                    step.written = elements.front();
                }
            } else if (children_of(written->value).empty() &&
                       clang_getCursorKind(written->value) == CXCursor_UnexposedExpr) {
                step.constant = evaluated_constant(written->value);
                if (step.constant != std::optional<std::int64_t>{0}) {
                    return std::unexpected("its mem-initializer of member '" + spelled + "' could not be resolved");
                }
            }
            if (step.constant.has_value()) {
                step.written = clang_getNullCursor();
            }
            plan.steps.push_back(step);
            plan.initialized[*leaf] = true;
            constructed(type, false, false);
            continue;
        }
        if (leaf.has_value()) {
            if (has_default_member_initializer(field)) {
                const std::optional<std::int64_t> constant =
                    constant_member_initializer(field, receiver.leaves[*leaf].type);
                if (constant.has_value()) {
                    plan.steps.push_back(ConstructionStep{*leaf, clang_getNullCursor(), constant, field});
                } else {
                    const auto declaring = clang_getCanonicalCursor(clang_getCursorSemanticParent(field));
                    const auto constructing = clang_getCanonicalCursor(receiver.record);
                    const auto initializer = default_member_expression(field);
                    if (!initializer || !clang_equalCursors(declaring, constructing))
                        return std::unexpected("member '" + spelled + "' has an unmodeled default initializer");
                    plan.steps.push_back(ConstructionStep{*leaf, *initializer, std::nullopt, field});
                }
                plan.initialized[*leaf] = true;
            }
            constructed(clang_getCursorType(field), false, false);
            continue;
        }
        // A member of class or array type no mem-initializer names is
        // default-initialized: each scalar inside it is indeterminate unless a
        // default member initializer of its own class gives it a constant.
        const CXType written_type = clang_getCursorType(field);
        const Type model = convert_type(written_type, 0, ReferenceModel::Opaque, refinements);
        std::vector<AggregateLeaf> leaves;
        if (std::optional<std::string> refused =
                left_out(written_type, model, spelled, path, 0, true,
                         "its member '" + spelled + "' is default-initialized, and leaves ", leaves)) {
            return std::unexpected(std::move(*refused));
        }
        for (const AggregateLeaf& inner : leaves) {
            const std::optional<std::size_t> at = receiver.leaf_at(inner.path);
            if (!at.has_value()) {
                return std::unexpected("its member '" + inner.spelling + "' is not one of its object's places");
            }
            if (inner.member_initializer.has_value()) {
                plan.steps.push_back(ConstructionStep{*at, clang_getNullCursor(), inner.member_initializer, field});
                plan.initialized[*at] = true;
            }
        }
        constructed(written_type, false, false);
    }
    // Whatever place the body may write is initialized where it returns, or the
    // constructor is not shown to return normally.
    Locals places;
    for (const ReceiverLeaf& leaf : receiver.leaves) {
        places.push_back(
            Local{.declaration = receiver.record, .type = leaf.type, .path = leaf.path, .spelling = leaf.spelling});
    }
    std::vector<bool> written(places.size(), false);
    mark_writes(parts->body, places, written);
    for (std::size_t leaf = 0; leaf < written.size(); ++leaf) {
        if (written[leaf]) {
            plan.initialized[leaf] = true;
        }
    }
    return plan;
}

// Every constructor call on enclosing storage uses the ordinary verified-call
// protocol. Old receiver slots are storage placeholders (not reads), the
// target's CallEffects provide new versions, and the continuation begins
// only on normal return. Bind each initialization flag after the call so
// the existing read and return checks see exactly the lifetime transition.
std::optional<Expr> BodyLowering::lower_subobject_construction(const ConstructionPlan& plan, std::size_t step,
                                                               const std::vector<CXCursor>& statements,
                                                               const Locals& locals) {
    const auto* action = step < plan.steps.size() ? &plan.steps[step] : nullptr;
    if (!signature.receiver || action == nullptr || !action->subobject_call)
        return reject("a subobject construction step has no resolved receiver");
    const auto construction = *action->subobject_call;
    const auto target = clang_getCursorReferenced(construction);
    const auto& receiver = *signature.receiver;
    Locals after = locals;
    Call call;
    call.callee_usr = take(clang_getCursorUSR(target));
    call.callee_name = qualified_name_of(target);
    if (call.callee_usr.empty())
        return reject("a subobject constructor has no resolved symbol");
    std::vector<std::size_t> flags;
    std::vector<std::size_t> entries;
    for (const auto& [leaf, ready] : action->receiver_embedding) {
        if (leaf >= receiver.leaves.size())
            return reject("a subobject constructor names an invalid receiver leaf");
        const auto entry = find_local(locals, receiver.record, receiver.leaves[leaf].path);
        if (!entry || *entry >= after.size() || std::ranges::contains(entries, *entry))
            return reject("a subobject constructor does not name unique uninitialized storage");
        auto& member = after[*entry];
        if (member.assigned || member.destroyed || !member.initialization)
            return reject("a subobject constructor does not name unique uninitialized storage");
        const auto flag = *member.initialization;
        entries.push_back(*entry);
        if (flag >= after.size() || !after[flag].tracks_initialization || std::ranges::contains(flags, flag))
            return reject("a subobject constructor has an invalid initialization flag");
        Expr place;
        place.type = member.type;
        place.location = presumed_location(clang_getCursorLocation(construction));
        place.node = PlaceRef{member.version, place_of(locals, *entry)};
        call.arguments.push_back(std::move(place));
        const auto version = next_version++;
        call.effects.push_back(CallEffect{static_cast<std::uint32_t>(call.arguments.size() - 1), version, member.type});
        member.version = version;
        member.assigned = ready;
        member.left_by_constructor = !ready;
        if (ready) {
            valid_versions.insert(version);
            after[flag].version = next_version++;
            flags.push_back(flag);
        } else {
            member.refinement_owed.reset();
        }
    }
    // What the target wrote may be what a reference parameter designates.
    std::vector<std::size_t> reached;
    for (const std::size_t entry : entries) {
        for (const std::size_t changed : invalidate_aliases(entry, after)) {
            if (!std::ranges::contains(reached, changed))
                reached.push_back(changed);
        }
    }
    const int count = clang_Cursor_getNumArguments(construction);
    if (count < 0 || count != clang_Cursor_getNumArguments(target))
        return reject("a subobject constructor's arguments differ from the resolved declaration");
    for (int i = 0; i < count; ++i) {
        const auto argument = clang_Cursor_getArgument(construction, static_cast<unsigned>(i));
        auto value =
            is_default_argument(argument)
                ? lower_default_argument(construction, target, static_cast<unsigned>(i), argument, signature, 0)
                : runtime_value(build_expression(argument, signature, locals, 0, false), signature.clause);
        if (const auto* unsupported = std::get_if<Unsupported>(&value.node))
            return reject("an unmodeled subobject constructor argument: " + unsupported->reason);
        call.arguments.push_back(std::move(value));
    }
    auto body = owing_objects(after, construction, [&](const Locals& settled) {
        return lower_construction(plan, step + 1, statements, settled);
    });
    if (!body)
        return std::nullopt;
    for (const auto flag : std::ranges::reverse_view(flags))
        body = bind(after[flag].version, place_of(after, flag), boolean_literal(true, construction), std::move(*body),
                    construction, boolean_type());
    for (const auto changed : reached)
        body = unknown(after, changed, std::move(*body), construction);
    Expr value;
    value.type = convert_type(clang_getCursorResultType(target));
    value.location = presumed_location(clang_getCursorLocation(construction));
    value.node = std::move(call);
    return bind(next_version++, anonymous_place("subobject construction"), std::move(value), std::move(*body),
                construction);
}

// A member of class type initialized from another object of its type, or from a
// call's result: the value is evaluated once, and each of the member's places
// takes its member of it (SPEC.md CLASS-004, TRUST.md TCB-AGGREGATE-001).
std::optional<Expr> BodyLowering::lower_whole_member(const ConstructionPlan& plan, std::size_t step,
                                                     const std::vector<CXCursor>& statements, const Locals& locals) {
    const ConstructionStep& member = plan.steps[step];
    if (!signature.receiver.has_value()) {
        return reject("a constructor's implicit object is not one this implementation models");
    }
    const Receiver& receiver = *signature.receiver;
    std::vector<std::size_t> places;
    for (const std::size_t leaf : member.whole) {
        const std::optional<std::size_t> place = leaf < receiver.leaves.size()
                                                     ? find_local(locals, receiver.record, receiver.leaves[leaf].path)
                                                     : std::nullopt;
        if (!place.has_value()) {
            return reject("a member's place is not tracked where its constructor initializes it");
        }
        places.push_back(*place);
    }
    const std::vector<CXCursor> fields = record_fields(clang_getCanonicalType(clang_getCursorType(receiver.record)));
    const std::uint32_t index = receiver.leaves[member.whole.front()].path.front().index;
    if (index >= fields.size()) {
        return reject("a member's place names no member of its object");
    }
    const CXCursor field = fields[index];
    StructHooks hooks(*this);
    return aggregates::lower_member_initialization(
        hooks, "this->" + take(clang_getCursorSpelling(field)), convert_type(clang_getCursorType(field)), places, 1,
        member.written, member.at, locals, [&](const Locals& initialized) {
            return owing_objects(initialized, member.at, [&](const Locals& owed) {
                return lower_construction(plan, step + 1, statements, owed);
            });
        });
}

// Each initialization the plan makes, from `step` on, then the body.
std::optional<Expr> BodyLowering::lower_construction(const ConstructionPlan& plan, std::size_t step,
                                                     const std::vector<CXCursor>& statements, const Locals& locals) {
    if (plan.delegation && (plan.steps.size() != 1 || !plan.steps.front().subobject_call || step > 1))
        return reject("malformed delegating construction plan");
    if (step == 0 && !plan.delegation) {
        if (std::optional<std::string> refused = default_initialized_member(plan, locals)) {
            return reject(std::move(*refused));
        }
    }
    if (step == plan.steps.size()) {
        return lower_statements(Continuation{nullptr, &statements, 0}, locals, 0);
    }
    const ConstructionStep& initialization = plan.steps[step];
    if (initialization.subobject_call)
        return lower_subobject_construction(plan, step, statements, locals);
    if (!initialization.whole.empty())
        return lower_whole_member(plan, step, statements, locals);
    if (!signature.receiver.has_value()) {
        return reject("a constructor's implicit object is not one this implementation models");
    }
    const ReceiverLeaf& leaf = signature.receiver->leaves[initialization.leaf];
    const std::optional<std::size_t> local = find_local(locals, signature.receiver->record, leaf.path);
    if (!local.has_value()) {
        return reject("the implicit object's '" + leaf.spelling +
                      "' is not tracked where its constructor initializes it");
    }
    Locals state = locals;
    Expr value;
    if (initialization.constant.has_value()) {
        value.type = leaf.type;
        value.type.refinements.clear(); // a value is not the storage's type
        value.location = presumed_location(clang_getCursorLocation(initialization.at));
        value.node = IntLiteral{*initialization.constant};
    } else {
        std::vector<std::size_t> invalidated;
        std::optional<Expr> evaluated = evaluate(initialization.written, state, invalidated);
        if (!evaluated) {
            return std::nullopt;
        }
        if (!invalidated.empty()) {
            return reject("the mem-initializer of '" + leaf.spelling +
                          "' makes a call with uncertain aliases, which is not modeled there");
        }
        if (!std::holds_alternative<Unsupported>(evaluated->node) && !same_modeled_value(leaf.type, evaluated->type)) {
            if (!integral(leaf.type) || !integral(evaluated->type))
                return reject("initializing '" + leaf.spelling + "' of type '" + leaf.type.spelling + "' from '" +
                              evaluated->type.spelling + "' is a conversion that is not modeled");
            Type member = leaf.type;
            member.refinements.clear();
            member.bit_width = 0;
            evaluated = integral_conversion(std::move(*evaluated), std::move(member), initialization.written, false);
            if (!evaluated)
                return std::nullopt;
        }
        value = std::move(*evaluated);
    }
    // The last initialization of a member completes it, and a member whose
    // type states a refinement of the whole owes it there (refined_objects.cpp).
    const bool completes =
        step + 1 == plan.steps.size() || clang_equalCursors(plan.steps[step + 1].at, initialization.at) == 0;
    return write_then(*local, std::move(value), initialization.at, state, [&](const Locals& written) {
        if (!completes) {
            return lower_construction(plan, step + 1, statements, written);
        }
        return owing_objects(written, initialization.at,
                             [&](const Locals& owed) { return lower_construction(plan, step + 1, statements, owed); });
    });
}

// `T t(a);`, `T t{a};`, `T t;` and `T t = T(a);` call the constructor on the
// object `t` is: a call whose implicit object is `t`'s places, each entering at
// a value nothing states and leaving at the value the constructor's
// postcondition describes. The caller owes the precondition and supposes the
// postcondition, as of any call (SPEC.md CONTRACT-011). Each place the
// construction initializes is assigned afterwards, and every other one holds
// an indeterminate value that a read owes a write before (DEFINEDBEHAVIOR-010).
std::optional<Expr> BodyLowering::lower_constructed(CXCursor declaration, const std::string& name,
                                                    CXCursor construction, const Locals& locals, const Branch& rest,
                                                    unsigned depth) {
    const CXCursor constructor = clang_getCursorReferenced(construction);
    // A reference bound to the temporary the constructor makes names it.
    const CXType written = clang_getCanonicalType(clang_getCursorType(declaration));
    const bool reference = written.kind == CXType_LValueReference || written.kind == CXType_RValueReference;
    const CXCursor constructed = clang_getCanonicalCursor(
        clang_getTypeDeclaration(reference ? clang_getCanonicalType(clang_getPointeeType(written)) : written));
    // A constructor a class inherits is declared in it, `using B::B;`, under
    // its base's name rather than its own.
    const std::string record_name = take(clang_getCursorSpelling(constructed));
    const std::string spelled = take(clang_getCursorSpelling(constructor));
    if (clang_equalCursors(enclosing_record(constructor), constructed) == 0 ||
        spelled != record_name.substr(0, record_name.find('<'))) {
        return reject("local '" + name + "' is initialized by '" + qualified_name_of(constructor) +
                      "', a constructor its class inherits, and inherited construction is not modeled (SPEC.md "
                      "CONTRACT-011, CLASS-015)");
    }
    std::expected<Receiver, std::string> receiver = receiver_of(constructor, refinements);
    if (!receiver) {
        return reject("local '" + name + "' is initialized by '" + qualified_name_of(constructor) +
                      "', whose object is not one this implementation models: " + receiver.error() +
                      " (SPEC.md CLASS-015)");
    }
    // Which places the construction initializes. A constructor defined in
    // another unit initializes none this unit can tell, so none is supposed.
    std::vector<bool> initialized(receiver->leaves.size(), false);
    if (const CXCursor definition = clang_getCursorDefinition(constructor); clang_Cursor_isNull(definition) == 0) {
        std::expected<ConstructionPlan, std::string> plan = plan_construction(definition, *receiver);
        if (!plan) {
            return reject("local '" + name + "' is initialized by '" + qualified_name_of(constructor) +
                          "', which is not modeled: " + plan.error());
        }
        initialized = std::move(plan->initialized);
    }

    // The arguments are evaluated before the object's lifetime begins, and C++
    // puts the object in scope inside them: its storage holds no value yet, and
    // a member function called on it is undefined ([basic.life],
    // DEFINEDBEHAVIOR-010). An argument naming it is refused, and the
    // arguments see none of its places.
    Locals state = locals;
    std::vector<Expr> passed;
    const int count = clang_Cursor_getNumArguments(construction);
    if (count < 0) {
        return reject("the arguments of the construction of '" + name + "' could not be resolved");
    }
    if (writes_read_only_parameter(unsafe_effects, constructor)) {
        return reject("local '" + name + "' is initialized by '" + qualified_name_of(constructor) +
                      "', whose unsafe code may write storage it is handed by reference to const, and what a "
                      "construction leaves there is not modeled (TRUST.md TCB-UNSAFE-004)");
    }
    for (int position = 0; position < count; ++position) {
        const CXCursor argument = clang_Cursor_getArgument(construction, static_cast<unsigned>(position));
        if (names(argument, declaration)) {
            return reject("local '" + name + "' is named in the arguments of its own construction, before its " +
                          "lifetime begins: no member of it holds a value and no member function may be called on " +
                          "it there (SPEC.md CONTRACT-011, DEFINEDBEHAVIOR-010)");
        }
        if (is_default_argument(argument)) {
            passed.push_back(lower_default_argument(construction, constructor, static_cast<unsigned>(position),
                                                    argument, signature, depth));
            continue;
        }
        if (!form_places(argument, state)) {
            return std::nullopt;
        }
        passed.push_back(runtime_value(build_expression(argument, signature, state, 0, false), signature.clause));
    }
    // The object's places as the call enters: storage nothing has given a value.
    Locals before = state;
    std::vector<std::size_t> entries;
    for (const ReceiverLeaf& leaf : receiver->leaves) {
        entries.push_back(before.size());
        before.push_back(Local{.declaration = declaration,
                               .version = next_version++,
                               .type = leaf.type,
                               .path = leaf.path,
                               .spelling = member_of(name, leaf.spelling)});
    }
    Call call;
    call.callee_usr = take(clang_getCursorUSR(constructor));
    call.callee_name = qualified_name_of(constructor);
    for (const std::size_t entry : entries) {
        Expr place;
        place.type = before[entry].type;
        place.location = presumed_location(clang_getCursorLocation(construction));
        place.node = PlaceRef{before[entry].version, place_of(before, entry)};
        call.arguments.push_back(std::move(place));
    }
    for (Expr& argument : passed) {
        call.arguments.push_back(std::move(argument));
    }
    // The object's places as the call leaves them: each holds what the
    // constructor's postcondition describes, its refinement owed by the
    // constructor where it returns (REFINEOBL-007).
    Locals declaring = before;
    std::vector<std::size_t> flags;
    for (std::size_t leaf = 0; leaf < entries.size(); ++leaf) {
        const std::uint32_t version = next_version++;
        valid_versions.insert(version);
        call.effects.push_back(CallEffect{static_cast<std::uint32_t>(leaf), version, before[entries[leaf]].type});
        declaring[entries[leaf]].version = version;
    }
    for (std::size_t leaf = 0; leaf < entries.size(); ++leaf) {
        if (initialized[leaf]) {
            continue;
        }
        Local& member = declaring[entries[leaf]];
        member.assigned = false;
        member.left_by_constructor = true;
        member.initialization = declaring.size();
        flags.push_back(declaring.size());
        Local flag{.declaration = declaration,
                   .version = next_version++,
                   .type = boolean_type(),
                   .path = member.path,
                   .spelling = "whether '" + member.spelling + "' has been assigned"};
        flag.tracks_initialization = true;
        declaring.push_back(std::move(flag));
    }

    std::optional<Expr> body = rest(declaring);
    if (!body) {
        return std::nullopt;
    }
    for (const std::size_t flag : std::ranges::reverse_view(flags)) {
        body = bind(declaring[flag].version, place_of(declaring, flag), boolean_literal(false, declaration),
                    std::move(*body), declaration, boolean_type());
    }
    Expr value;
    value.type = convert_type(clang_getCursorResultType(constructor));
    value.location = presumed_location(clang_getCursorLocation(construction));
    value.node = std::move(call);
    body = bind(next_version++, anonymous_place("the construction of '" + name + "'"), std::move(value),
                std::move(*body), construction);
    for (const std::size_t entry : std::ranges::reverse_view(entries)) {
        body = unknown(before, entry, std::move(*body), declaration);
    }
    return body;
}

} // namespace cppl::clangbridge::detail
