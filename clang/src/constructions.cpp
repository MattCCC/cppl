#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "constructors.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/storage.hpp"
#include "default_arguments.hpp"
#include "defaulted_members.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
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
#include <string>
#include <utility>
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
using bridge::record_fields;
using bridge::take;

namespace {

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

// What the argument of a delegating or a base initializer may evaluate.
struct ArgumentScan {
    CXCursor owner = clang_getNullCursor(); // the constructor whose initializer holds it
    UnsafeEffects* unsafe = nullptr;        // which functions may write storage nothing names
    std::size_t remaining = 4096;
};

std::optional<std::string> argument_refusal(CXCursor construction, CXCursor target, unsigned index, ArgumentScan& scan,
                                            unsigned depth);

// The base specifiers of `record`, in declaration order.
std::vector<CXCursor> direct_bases(CXType record) {
    std::vector<CXCursor> bases;
    clang_visitCXXBaseClasses(
        record,
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXCursor>*>(data)->push_back(base);
            return CXVisit_Continue;
        },
        &bases);
    return bases;
}

// Whether an object of `type` has a direct part, a base, a member or an
// element, whose destruction runs a destructor of the program's.
bool holds_destroyed_part(CXType type) {
    const CXType object = clang_getCanonicalType(type);
    if (object.kind == CXType_ConstantArray) {
        return requires_program_destruction(clang_getArrayElementType(object));
    }
    const auto destroyed = [](CXCursor part) {
        return requires_program_destruction(clang_getCanonicalType(clang_getCursorType(part)));
    };
    return object.kind == CXType_Record && (std::ranges::any_of(direct_bases(object), destroyed) ||
                                            std::ranges::any_of(record_fields(object), destroyed));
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
        // A construct libclang does not expose is not the value it holds.
        case CXCursor_UnexposedExpr:
            if (!bridge::implicit_operand(cursor).has_value()) {
                return other;
            }
            break;
        case CXCursor_ParenExpr:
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
// call does not show it (SPEC.md R.16), and a call no expression makes, whose
// `construction` is null, takes only defaults.
std::optional<std::string> argument_refusal(CXCursor construction, CXCursor target, unsigned index, ArgumentScan& scan,
                                            unsigned depth) {
    if (clang_Cursor_isNull(construction) == 0) {
        const CXCursor argument = clang_Cursor_getArgument(construction, index);
        if (!is_default_argument(argument)) {
            return value_refusal(argument, scan, depth);
        }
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

// Where the constructor call `called` on the subobject `declared` declares
// stands: at the expression that makes it, or at the subobject's declaration
// where none does.
CXCursor call_site(const SubobjectCall& called, CXCursor declared) {
    return clang_Cursor_isNull(called.construction) == 0 ? called.construction : declared;
}

} // namespace

std::expected<ConstructionPlan, std::string> BodyLowering::plan_construction(CXCursor definition,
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
        action.subobject_call = SubobjectCall{target, construction};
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
                    return init.call.has_value() && clang_equalTypes(init.type, base);
                }))
                return std::unexpected("a provided base constructor has no call in the construction plan");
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
            if (base.call) {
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
    // leaf order. A base renumbers its fields by `positions`, and an object at
    // `prefix`, a member or an element of one, adds the steps to it.
    const auto append_call = [&](const SubobjectCall& called, CXCursor at, CXType type,
                                 const std::vector<std::size_t>& positions,
                                 const std::vector<PlaceStep>& prefix) -> std::expected<void, std::string> {
        const bool member = !prefix.empty();
        const CXCursor construction = called.construction;
        const bool implicit = clang_Cursor_isNull(construction) != 0;
        const auto target = called.constructor;
        const auto target_definition = clang_getCursorDefinition(target);
        if (clang_Cursor_isNull(target_definition) || clang_CXXMethod_isDefaulted(target_definition) != 0 ||
            !signature.verified ||
            !std::ranges::contains(*signature.verified, physical_offset(clang_getCanonicalCursor(target))))
            return std::unexpected(member ? "a member constructor must have a verified local definition"
                                          : "a provided base constructor must have a verified local definition");
        auto subobject = receiver_of(target, refinements);
        // A `const` member is constructed as any other is.
        const CXType object = clang_isVolatileQualifiedType(type) != 0 ? type : clang_getUnqualifiedType(type);
        if (!subobject || !clang_equalTypes(clang_getCanonicalType(clang_getCursorType(subobject->record)), object))
            return std::unexpected("the provided subobject constructor has a different receiver type");
        const int count = clang_Cursor_getNumArguments(implicit ? target : construction);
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
        call.at = at;
        call.subobject_call = called;
        std::vector<bool> mapped(receiver.leaves.size(), false);
        for (std::size_t i = 0; i < subobject->leaves.size(); ++i) {
            const auto& leaf = subobject->leaves[i];
            auto path = leaf.path;
            if (member) {
                path.insert(path.begin(), prefix.begin(), prefix.end());
            } else {
                if (path.empty() || path.front().kind != PlaceStep::Kind::Field ||
                    path.front().index >= positions.size())
                    return std::unexpected("a subobject receiver leaf has no field embedding");
                path.front().index = static_cast<std::uint32_t>(positions[path.front().index]);
            }
            const auto held = receiver.leaf_at(path);
            if (!held || mapped[*held] || plan.initialized[*held] ||
                !same_modeled_value(receiver.leaves[*held].type, leaf.type) ||
                receiver.leaves[*held].type.refinements != leaf.type.refinements)
                return std::unexpected("a subobject receiver leaf has no unique typed enclosing storage");
            mapped[*held] = true;
            const bool ready = target_plan->initialized[i];
            call.receiver_embedding.emplace_back(*held, ready);
            plan.initialized[*held] = ready;
        }
        for (std::size_t i = 0; i < receiver.leaves.size(); ++i) {
            const auto& path = receiver.leaves[i].path;
            const bool inside =
                member ? path.size() >= prefix.size() && std::equal(prefix.begin(), prefix.end(), path.begin())
                       : !path.empty() && path.front().kind == PlaceStep::Kind::Field &&
                             std::ranges::contains(positions, path.front().index);
            if (inside && !mapped[i])
                return std::unexpected("the subobject constructor receiver omits a tracked leaf");
        }
        plan.steps.push_back(std::move(call));
        return {};
    };
    // Records that the base or member `declared` declares, of `type`, or the
    // element of it at `object`, is constructed by the steps planned since the
    // last one recorded. `at_once` is whether it is constructed by one
    // initialization that completes it or constructs nothing: a constructor
    // call, whose own constructor destroys what it constructed where it throws,
    // or a whole value.
    std::size_t recorded = 0;
    const auto constructed = [&](CXCursor declared, CXType type, bool at_once, std::vector<PlaceStep> object) {
        for (; recorded < plan.steps.size(); ++recorded)
            plan.steps[recorded].partial = !at_once && holds_destroyed_part(type);
        if (requires_program_destruction(clang_getCanonicalType(type)))
            plan.parts.push_back(ConstructedPart{declared, std::move(object), plan.steps.size()});
    };
    // The call on the member `field` at `prefix`, or on each element of an
    // array there, the first first ([dcl.init.general], [class.base.init]).
    const auto append_member_calls = [&](const auto& each, const SubobjectCall& called, CXCursor field, CXCursor at,
                                         CXType type,
                                         const std::vector<PlaceStep>& prefix) -> std::expected<void, std::string> {
        const CXType object = clang_getCanonicalType(type);
        if (object.kind != CXType_ConstantArray) {
            if (auto added = append_call(called, at, object, {}, prefix); !added)
                return added;
            constructed(field, object, true, prefix);
            return {};
        }
        const long long extent = clang_getArraySize(object);
        if (extent < 0 || extent > 256 || prefix.size() >= kMaxPlaceDepth)
            return std::unexpected("an array of constructed elements has no bounded resolved extent");
        for (long long element = 0; element < extent; ++element) {
            if (plan.steps.size() >= kMaxExpressionDepth)
                return std::unexpected("its construction calls more constructors than are modeled");
            std::vector<PlaceStep> path = prefix;
            path.push_back(PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(element)});
            if (auto added = each(each, called, field, at, clang_getArrayElementType(object), path); !added)
                return added;
        }
        return {};
    };
    // The direct bases in the order C++ constructs them, each with the members of
    // the object it holds, which stand before the class's own. An empty one still
    // runs its constructor, between the members of those around it.
    struct OrderedBase {
        CXCursor specifier;
        CXType type;
        std::size_t begin;
        std::size_t end;
    };
    std::vector<OrderedBase> ordered;
    bool in_order = true;
    std::size_t held = 0;
    // [class.base.init] Direct virtual bases precede every nonvirtual
    // base. A base containing virtual bases itself needs a distinct
    // subobject plan: its complete receiver includes shared fields.
    auto direct = direct_bases(record);
    std::stable_partition(direct.begin(), direct.end(), [](CXCursor base) { return clang_isVirtualBase(base) != 0; });
    for (const CXCursor specifier : direct) {
        const CXType type = clang_getCanonicalType(clang_getCursorType(specifier));
        const auto positions = bridge::base_positions(type, record);
        const std::size_t begin = held;
        in_order = in_order && positions.has_value() &&
                   std::ranges::all_of(*positions, [&](std::size_t at) { return at == held++; });
        ordered.push_back(OrderedBase{specifier, type, begin, held});
    }
    in_order = in_order && held <= fields.size();
    if (!in_order && std::ranges::any_of(parts->bases, [](const BaseInitializer& init) {
            return clang_isVirtualBase(init.specifier) != 0;
        }))
        return std::unexpected("an explicit virtual base has no unique construction order");
    if (!in_order && empty_calls != 0)
        return std::unexpected("the direct bases have no exact construction order");
    const auto own = [&](CXCursor field) {
        return clang_equalCursors(clang_getCanonicalCursor(clang_getCursorSemanticParent(field)),
                                  clang_getCanonicalCursor(receiver.record)) != 0;
    };
    std::size_t complete = 0;
    for (std::size_t index = 0; index <= fields.size(); ++index) {
        // A base is constructed once each member it holds is.
        for (; in_order && complete < ordered.size() && ordered[complete].end == index; ++complete) {
            const OrderedBase& base = ordered[complete];
            const auto named = std::ranges::find_if(
                parts->bases, [&](const BaseInitializer& init) { return clang_equalTypes(init.type, base.type) != 0; });
            const SubobjectCall* call = named != parts->bases.end() && named->call ? &*named->call : nullptr;
            if (call != nullptr && base.begin == base.end) {
                if (auto added = append_call(*call, call_site(*call, base.specifier), base.type, {}, {}); !added)
                    return std::unexpected(added.error());
            }
            // Virtual subobjects have a single declaration identity even
            // when reached through multiple specifiers (destructions.cpp).
            const auto part = clang_isVirtualBase(base.specifier)
                                  ? clang_getCanonicalCursor(clang_getTypeDeclaration(base.type))
                                  : base.specifier;
            constructed(part, base.type, call != nullptr, {});
        }
        if (index == fields.size())
            break;
        if (explicit_field[index]) {
            const auto base = std::ranges::find_if(
                bases, [&](const BasePlan& candidate) { return candidate.positions.front() == index; });
            if (base == bases.end())
                continue; // remaining fields of this base
            if (base->written->call) {
                const SubobjectCall& called = *base->written->call;
                if (auto added = append_call(called, call_site(called, base->written->specifier), base->written->type,
                                             base->positions, {});
                    !added)
                    return std::unexpected(added.error());
                continue;
            }
            const auto model =
                convert_type(base->written->type, 0, ReferenceModel::Opaque, refinements, DestructorModel::Scoped);
            const auto spelled = "base " + take(clang_getTypeSpelling(base->written->type));
            std::vector<AggregateLeaf> leaves;
            auto refusal = base->written->value_initialized
                               ? value_initialized(base->written->type, model, spelled, leaves)
                               : collect_leaves(model, base->written->value, spelled, {}, leaves, base->written->type);
            if (refusal)
                return std::unexpected(*refusal);
            std::vector<bool> seen(receiver.leaves.size(), false);
            for (const auto& inner : leaves) {
                auto path = inner.path;
                if (path.empty() || path.front().kind != PlaceStep::Kind::Field ||
                    path.front().index >= base->positions.size() || inner.indeterminate || inner.through)
                    return std::unexpected("an explicit base initializer has an unmodeled leaf");
                path.front().index = static_cast<std::uint32_t>(base->positions[path.front().index]);
                const auto at = receiver.leaf_at(path);
                if (!at || *at >= seen.size() || seen[*at] || plan.initialized[*at])
                    return std::unexpected("an explicit base initializer does not identify a unique receiver leaf");
                seen[*at] = true;
                ConstructionStep step{*at, inner.initializer, std::nullopt, base->written->value};
                step.selected = inner.selected;
                step.beside = inner.beside;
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
            continue;
        }
        const CXCursor field = fields[index];
        const std::vector<PlaceStep> path{PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(index)}};
        const std::string spelled = "this->" + take(clang_getCursorSpelling(field));
        const std::optional<std::size_t> leaf = receiver.leaf_at(path);
        // What binds a reference member initializes no place of the object
        // (bound_members.hpp, SPEC.md CLASS-044).
        if (std::ranges::any_of(parts->references, [&](const MemberInitializer& bound) {
                return clang_equalCursors(bound.field, field) != 0;
            })) {
            continue;
        }
        const auto written = std::ranges::find_if(parts->members, [&](const MemberInitializer& member) {
            return clang_equalCursors(member.field, field) != 0;
        });
        if (written != parts->members.end()) {
            const auto type = clang_getCanonicalType(clang_getCursorType(field));
            if (written->call) {
                const CXCursor at = written->in_class ? field : call_site(*written->call, field);
                if (auto added = append_member_calls(append_member_calls, *written->call, field, at, type, path);
                    !added)
                    return std::unexpected(added.error());
                continue;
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
                    constructed(field, type, true, path);
                    continue;
                }
                auto refused = zero ? left_out(field_type, model, spelled, path, 0, false,
                                               "its value-initialized member leaves ", leaves)
                                    : collect_leaves(model, written->value, spelled, path, leaves, field_type);
                if (refused) {
                    return std::unexpected("its mem-initializer of member '" + spelled +
                                           "' is not modeled: " + *refused);
                }
                for (const AggregateLeaf& inner : leaves) {
                    const std::optional<std::size_t> at = receiver.leaf_at(inner.path);
                    if (!at.has_value() || inner.indeterminate) {
                        return std::unexpected("its member '" + inner.spelling + "' is not one of its object's places");
                    }
                    if (inner.through) {
                        return std::unexpected("its member '" + inner.spelling + "' is converted from a component of " +
                                               "another pair or tuple, which is not modeled in a mem-initializer");
                    }
                    ConstructionStep step{*at, inner.initializer, std::nullopt, written->value};
                    step.selected = inner.selected;
                    step.beside = inner.beside;
                    if (inner.value_initialized || inner.member_initializer.has_value()) {
                        step.written = clang_getNullCursor();
                        step.constant = inner.member_initializer.value_or(0);
                    }
                    plan.steps.push_back(step);
                    plan.initialized[*at] = true;
                }
                constructed(field, type, false, path);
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
            constructed(field, type, true, path);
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
            if (own(field))
                constructed(field, clang_getCursorType(field), true, path);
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
            if (inner.member_initializer.has_value() || inner.value_initialized) {
                plan.steps.push_back(
                    ConstructionStep{*at, clang_getNullCursor(), inner.member_initializer.value_or(0), field});
                plan.initialized[*at] = true;
            }
        }
        // What a base holds is constructed with the base.
        if (own(field))
            constructed(field, written_type, false, path);
    }
    // Where the order of the bases is not resolved, which of them an exception
    // finds constructed is not known.
    if (!in_order &&
        std::ranges::any_of(ordered, [](const OrderedBase& base) { return requires_program_destruction(base.type); })) {
        for (ConstructionStep& step : plan.steps)
            step.partial = true;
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

} // namespace cppl::clangbridge::detail
