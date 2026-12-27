// Elaborating expressions into VIR, with the places, types and operators
// they convert to.

#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/structure.hpp"
#include "cppl/vir/types.hpp"
#include "elaborate_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::elaboration {

using detail::elaborator::convert_operator;
using detail::elaborator::convert_place;
using detail::elaborator::convert_type;
using detail::elaborator::ExpressionElaborator;
using detail::elaborator::ResolvedClaim;

namespace detail::elaborator {

// The bridge's place, as VIR carries it. Both layers describe the same storage
// (SPEC.md 12.10); they are separate types because the bridge boundary does not
// let a Clang-facing structure reach the logical core (ARCHITECTURE.md 11).
vir::Place convert_place(const clangbridge::Place& place) {
    using From = clangbridge::PlaceRoot::Kind;
    using To = vir::PlaceRoot::Kind;
    vir::Place converted;
    switch (place.root.kind) {
        case From::Parameter:
            converted.root.kind = To::Parameter;
            break;
        case From::Deref:
            converted.root.kind = To::Deref;
            break;
        case From::Local:
            converted.root.kind = To::Local;
            break;
    }
    converted.root.id = place.root.id;
    converted.root.version = place.root.version;
    converted.spelling = place.spelling;
    converted.path.reserve(place.path.size());
    for (const auto& step : place.path) {
        vir::PlaceStep converted_step;
        switch (step.kind) {
            case clangbridge::PlaceStep::Kind::Element:
                converted_step.kind = vir::PlaceStep::Kind::Element;
                break;
            case clangbridge::PlaceStep::Kind::SymbolicElement:
                converted_step.kind = vir::PlaceStep::Kind::SymbolicElement;
                break;
            case clangbridge::PlaceStep::Kind::Field:
                converted_step.kind = vir::PlaceStep::Kind::Field;
                break;
        }
        converted_step.index = step.index;
        converted_step.symbol = step.symbol;
        converted.path.push_back(converted_step);
    }
    return converted;
}

std::optional<vir::Type> convert_type(const clangbridge::Type& type) {
    std::optional<vir::Type> converted;
    switch (type.kind) {
        case clangbridge::TypeKind::Void:
            converted = vir::Type::void_type();
            break;
        case clangbridge::TypeKind::Int:
            // A bit-field narrower than its declared type holds the integers
            // of its own width and the declared signedness, and is stated as
            // that type, which nothing beside it needs to bound (SPEC.md
            // DECLCOVER-011). It is no enumeration's representation: reading
            // it widens it to its declared type, which is.
            if (type.bit_width != 0) {
                vir::Type storage = vir::Type::integer(type.bit_width, type.is_signed);
                storage.representation.name = type.spelling;
                converted = std::move(storage);
                break;
            }
            converted = vir::Type::integer(type.width, type.is_signed);
            break;
        case clangbridge::TypeKind::Bool:
            converted = vir::Type::boolean();
            break;
        case clangbridge::TypeKind::Proposition:
            converted = vir::Type::proposition();
            break;
        case clangbridge::TypeKind::Value:
            converted = vir::Type::value();
            for (const auto& projection : type.projections) {
                auto component = convert_type(projection);
                if (!component)
                    return std::nullopt;
                std::get<vir::ValueType>(converted->node).projections.push_back(std::move(*component));
            }
            break;
        case clangbridge::TypeKind::Float:
            if (type.width != 32 && type.width != 64) {
                return std::nullopt;
            }
            converted = vir::Type::floating(type.width);
            break;
        case clangbridge::TypeKind::Unsupported:
            return std::nullopt;
    }
    // The base type is what the value is; the refinements are what is known
    // about it (SPEC.md 17). Both are carried, so verification can tell
    // `Percentage` from `int` while code generation cannot.
    for (const clangbridge::Refinement& refinement : type.refinements) {
        converted->refinements.push_back(
            vir::Refinement{refinement.name, refinement.arguments, refinement.identity, refinement.bindings});
    }
    // Bit-field storage carries the declared refinements, but only the
    // widened read has the declared enumeration's representation.
    if (type.bit_width != 0)
        return converted;
    // What C++ representation the value stands for, when it is one a
    // decomposition provider may model. Nothing is inferred from a spelling:
    // this is the identity Clang resolved (SPEC.md 20.1, 20.4).
    converted->representation.identity = type.representation.identity;
    converted->representation.kind = type.representation.kind;
    converted->representation.components = type.representation.components;
    converted->representation.rejection = type.representation.rejection;
    // The resolved C++ spelling is kept for every type, so a diagnostic can
    // name what the author wrote even when no provider models it.
    converted->representation.name = type.representation.name.empty() ? type.spelling : type.representation.name;
    for (const clangbridge::Enumerator& enumerator : type.representation.enumerators) {
        converted->representation.enumerators.push_back(vir::Enumerator{enumerator.name, enumerator.value});
    }
    return converted;
}

vir::BinaryOp convert_operator(clangbridge::BinaryOp op) {
    switch (op) {
        case clangbridge::BinaryOp::Add:
            return vir::BinaryOp::Add;
        case clangbridge::BinaryOp::Sub:
            return vir::BinaryOp::Sub;
        case clangbridge::BinaryOp::Mul:
            return vir::BinaryOp::Mul;
        case clangbridge::BinaryOp::Div:
            return vir::BinaryOp::Div;
        case clangbridge::BinaryOp::Rem:
            return vir::BinaryOp::Rem;
        case clangbridge::BinaryOp::Equal:
            return vir::BinaryOp::Equal;
        case clangbridge::BinaryOp::NotEqual:
            return vir::BinaryOp::NotEqual;
        case clangbridge::BinaryOp::Less:
            return vir::BinaryOp::Less;
        case clangbridge::BinaryOp::LessEqual:
            return vir::BinaryOp::LessEqual;
        case clangbridge::BinaryOp::Greater:
            return vir::BinaryOp::Greater;
        case clangbridge::BinaryOp::GreaterEqual:
            return vir::BinaryOp::GreaterEqual;
        case clangbridge::BinaryOp::And:
            return vir::BinaryOp::And;
        case clangbridge::BinaryOp::Or:
            return vir::BinaryOp::Or;
        case clangbridge::BinaryOp::ShiftLeft:
            return vir::BinaryOp::ShiftLeft;
        case clangbridge::BinaryOp::ShiftRight:
            return vir::BinaryOp::ShiftRight;
        case clangbridge::BinaryOp::BitAnd:
            return vir::BinaryOp::BitAnd;
        case clangbridge::BinaryOp::BitOr:
            return vir::BinaryOp::BitOr;
        case clangbridge::BinaryOp::BitXor:
            return vir::BinaryOp::BitXor;
        case clangbridge::BinaryOp::AddWrapping:
            return vir::BinaryOp::AddWrapping;
        case clangbridge::BinaryOp::SubWrapping:
            return vir::BinaryOp::SubWrapping;
        case clangbridge::BinaryOp::MulWrapping:
            return vir::BinaryOp::MulWrapping;
        case clangbridge::BinaryOp::AddOverflows:
            return vir::BinaryOp::AddOverflows;
        case clangbridge::BinaryOp::SubOverflows:
            return vir::BinaryOp::SubOverflows;
        case clangbridge::BinaryOp::MulOverflows:
            return vir::BinaryOp::MulOverflows;
        case clangbridge::BinaryOp::Unsupported:
            break;
    }
    return vir::BinaryOp::Add;
}

} // namespace detail::elaborator

namespace {

// FORALL-001, EXISTS-001. A record with a complete product model ranges over its
// components. A refused representation or a missing component cannot
// stand for a record, even when the body reads just one field. Membership
// recursively restricts each component and then the record itself.
bool quantified_record(const vir::Type& type) {
    if (!type.is_value() || type.representation.kind != source::RepresentationKind::Record ||
        !type.representation.rejection.empty()) {
        return false;
    }
    const auto& fields = std::get<vir::ValueType>(type.node).projections;
    return !fields.empty() && fields.size() == type.representation.components.size() &&
           std::ranges::all_of(fields, [](const vir::Type& field) {
               return field.representation.rejection.empty() &&
                      (field.is_integer() || field.is_boolean() || quantified_record(field));
           });
}

} // namespace

std::optional<vir::Expr> ExpressionElaborator::convert(const clangbridge::Expr& expr) {
    const std::optional<vir::Type> type = convert_type(expr.type);
    if (!type.has_value()) {
        failure_ = Failure{"type '" + expr.type.spelling + "' is not modeled. " +
                               detail::elaborator::unmodeled_note(expr.type),
                           expr.location};
        return std::nullopt;
    }

    vir::Expr result;
    result.id = vir::ExprId{next_id_++};
    result.type = *type;
    result.provenance.range.begin = expr.location;

    if (selects_at_term(expr)) {
        const std::optional<clangbridge::Expr> selected = element_at_term(expr);
        if (!selected.has_value()) {
            failure_ = Failure{"an element a term selects of an array held by value is stated only for integers and "
                               "'bool', of an array of bounded extent",
                               expr.location};
            return std::nullopt;
        }
        return convert(*selected);
    }
    if (const auto* projection = std::get_if<clangbridge::Projection>(&expr.node)) {
        if (projection->operands.size() != 1)
            return std::nullopt;
        auto operand = convert(projection->operands[0]);
        if (!operand)
            return std::nullopt;
        result.node = vir::Projection{projection->index, {std::move(*operand)}};
        return result;
    }
    if (const auto* element = std::get_if<clangbridge::Element>(&expr.node)) {
        if (element->operands.size() != 2) {
            failure_ = Failure{"malformed indexed observation", expr.location};
            return std::nullopt;
        }
        auto subject = convert(element->operands[0]);
        auto key = convert(element->operands[1]);
        if (!subject || !key)
            return std::nullopt;
        // An array's element is stated above over its components; only a
        // mathematical collection's lookup is keyed.
        if (source::math_domain(subject->type.representation.identity) != source::MathDomain::Lookup) {
            failure_ = Failure{"this expression form has no formal meaning in this implementation", expr.location};
            return std::nullopt;
        }
        const auto* metadata = std::get_if<vir::ValueType>(&subject->type.node);
        if (metadata == nullptr || metadata->projections.size() != 2 || metadata->projections[0] != key->type ||
            metadata->projections[1] != *type) {
            failure_ = Failure{"lookup does not match its resolved key and value types", expr.location};
            return std::nullopt;
        }
        result.node = vir::Element{{std::move(*subject), std::move(*key)}};
        return result;
    }
    // A struct value assembled from its members keeps one operand per component
    // of its type, in order (TRUST.md TCB-AGGREGATE-001).
    if (const auto* aggregate = std::get_if<clangbridge::Aggregate>(&expr.node)) {
        if (!type->is_value()) {
            failure_ = Failure{"malformed struct value", expr.location};
            return std::nullopt;
        }
        vir::Aggregate converted;
        for (const auto& operand : aggregate->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        if (aggregate->operands.size() != std::get<vir::ValueType>(type->node).projections.size() &&
            !vir::addressed_local(result)) {
            failure_ = Failure{"malformed struct value", expr.location};
            return std::nullopt;
        }
        return result;
    }
    // A universal and an existential are converted alike, each to its own node.
    const auto quantifier = [&]<typename Converted>(const auto& quantified, std::string_view kind) -> bool {
        if (quantified.binders.empty() || quantified.body.size() != 1) {
            failure_ = Failure{"malformed " + std::string(kind) + " proposition", expr.location};
            return false;
        }
        Converted converted;
        for (const auto& binder : quantified.binders) {
            auto binder_type = convert_type(binder);
            // An existing value or a projection can witness a product. As
            // for scalars the witness must satisfy the entire membership.
            if (!binder_type || binder_type->is_proposition() ||
                (binder_type->is_value() && !source::is_math_collection(binder_type->representation.identity) &&
                 !quantified_record(*binder_type))) {
                auto message =
                    "quantifier binder type '" + binder.spelling + "' is not modeled (SPEC.md FORALL-001, EXISTS-001)";
                if (!binder.representation.rejection.empty())
                    message += ". " + binder.representation.rejection;
                failure_ = Failure{std::move(message), expr.location};
                return false;
            }
            converted.binders.push_back(*binder_type);
        }
        auto body = convert(quantified.body[0]);
        if (!body)
            return false;
        converted.body.push_back(std::move(*body));
        result.node = std::move(converted);
        return true;
    };
    if (const auto* quantified = std::get_if<clangbridge::Existential>(&expr.node)) {
        if (!quantifier.template operator()<vir::Existential>(*quantified, "existential"))
            return std::nullopt;
        return result;
    }
    if (const auto* quantified = std::get_if<clangbridge::Universal>(&expr.node)) {
        if (!quantifier.template operator()<vir::Universal>(*quantified, "universal"))
            return std::nullopt;
        return result;
    }
    if (const auto* connective = std::get_if<clangbridge::Connective>(&expr.node)) {
        vir::Connective converted;
        switch (connective->kind) {
            case clangbridge::Connective::Kind::Conjunction:
                converted.kind = vir::Connective::Kind::Conjunction;
                break;
            case clangbridge::Connective::Kind::Disjunction:
                converted.kind = vir::Connective::Kind::Disjunction;
                break;
            case clangbridge::Connective::Kind::Equivalence:
                converted.kind = vir::Connective::Kind::Equivalence;
                break;
        }
        for (const auto& operand : connective->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        return result;
    }
    if (const auto* implication = std::get_if<clangbridge::Implication>(&expr.node)) {
        vir::Implication converted;
        for (const auto& operand : implication->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        return result;
    }

    if (const auto* equality = std::get_if<clangbridge::FormalEquality>(&expr.node)) {
        const auto operand_type = convert_type(equality->operand_type);
        if (!operand_type ||
            (!operand_type->is_integer() && !operand_type->is_boolean() && !operand_type->is_float() &&
             !operand_type->is_value()) ||
            equality->operands.size() != 2) {
            failure_ = Failure{"formal equality requires two operands of a modeled C++ type", expr.location};
            return std::nullopt;
        }
        vir::FormalEquality converted{*operand_type, {}};
        for (const auto& operand : equality->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            if (!(value->type == *operand_type)) {
                failure_ = Failure{"formal equality operand has the wrong type", operand.location};
                return std::nullopt;
            }
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        return result;
    }

    if (const auto* completed = std::get_if<clangbridge::ReturnState>(&expr.node)) {
        vir::ReturnState converted;
        for (const auto& operand : completed->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        return result;
    }
    if (const auto* unknown = std::get_if<clangbridge::UnknownVersion>(&expr.node)) {
        auto value_type = convert_type(unknown->value_type);
        if (!value_type || unknown->operands.size() != 1)
            return std::nullopt;
        auto body = convert(unknown->operands.front());
        if (!body)
            return std::nullopt;
        result.node = vir::UnknownVersion{
            unknown->version, convert_place(unknown->place), *value_type, {std::move(*body)}, unknown->confined};
        return result;
    }

    // An entry value keeps its operand as written; only the statement of a
    // postcondition gives it the entry state (SPEC.md 11.4).
    if (const auto* snapshot = std::get_if<clangbridge::EntryValue>(&expr.node)) {
        if (snapshot->operands.size() != 1)
            return std::nullopt;
        auto value = convert(snapshot->operands.front());
        if (!value)
            return std::nullopt;
        result.node = vir::EntryValue{{std::move(*value)}};
        return result;
    }

    // A read of a local that may not have been assigned keeps the flag it
    // owes beside the value it denotes (SPEC.md DEFINEDBEHAVIOR-010).
    if (const auto* checked = std::get_if<clangbridge::InitializedRead>(&expr.node)) {
        if (checked->operands.size() != 2 || checked->operands[0].type.kind != clangbridge::TypeKind::Bool)
            return std::nullopt;
        auto flag = convert(checked->operands[0]);
        if (!flag)
            return std::nullopt;
        auto value = convert(checked->operands[1]);
        if (!value)
            return std::nullopt;
        result.node = vir::InitializedRead{{std::move(*flag), std::move(*value)},
                                           static_cast<vir::InitializedRead::Site>(checked->site)};
        return result;
    }

    if (const auto* bound = std::get_if<clangbridge::ElementBound>(&expr.node)) {
        if (bound->operands.size() != 2 || bound->extent.size() != 1)
            return std::nullopt;
        auto extent = convert(bound->extent.front());
        if (!extent)
            return std::nullopt;
        auto index = convert(bound->operands[0]);
        if (!index)
            return std::nullopt;
        auto body = convert(bound->operands[1]);
        if (!body)
            return std::nullopt;
        result.node = vir::ElementBound{{std::move(*extent)}, {std::move(*index), std::move(*body)}};
        return result;
    }

    if (const auto* parameter = std::get_if<clangbridge::ParameterRef>(&expr.node)) {
        result.node = vir::ParameterRef{parameter->index, parameter->name};
        return result;
    }

    if (const auto* literal = std::get_if<clangbridge::IntLiteral>(&expr.node)) {
        if (!type->is_integer() && !type->is_boolean() && !type->is_void()) {
            failure_ = Failure{"a literal of non-integer type is not modeled", expr.location};
            return std::nullopt;
        }
        result.node = vir::IntLiteral{literal->value};
        return result;
    }

    if (const auto* call = std::get_if<clangbridge::Call>(&expr.node)) {
        vir::Call converted;
        converted.callee = vir::SymbolId{call->callee_usr};
        converted.callee_name = call->callee_name;
        converted.library = call->library;
        converted.validation = call->validation;
        if (call->validation)
            result.provenance.range.span = call->validation_span;
        converted.formal_membership = call->formal_membership;
        converted.dependent_equality = call->dependent_equality;
        if ((call->dependent_equality && !call->formal_membership) ||
            (call->formal_membership &&
             (!type->is_proposition() || call->library || call->validation || !call->effects.empty() ||
              !call->dispatch.empty() || call->arguments.size() < (call->dependent_equality ? 3u : 2u)))) {
            failure_ = Failure{"malformed proof-only refinement application", expr.location};
            return std::nullopt;
        }
        for (const clangbridge::Expr& argument : call->arguments) {
            std::optional<vir::Expr> converted_argument = convert(argument);
            if (!converted_argument.has_value()) {
                return std::nullopt;
            }
            converted.arguments.push_back(std::move(*converted_argument));
        }
        for (const auto& effect : call->effects) {
            auto declared = convert_type(effect.declared);
            if (!declared)
                return std::nullopt;
            converted.effects.push_back({effect.argument, effect.version, *declared});
        }
        for (const std::string& target : call->dispatch) {
            converted.dispatch.push_back(vir::SymbolId{target});
        }
        result.node = std::move(converted);
        return result;
    }

    if (const auto* binary = std::get_if<clangbridge::Binary>(&expr.node)) {
        if (binary->op == clangbridge::BinaryOp::Unsupported || binary->operands.size() != 2) {
            failure_ = Failure{"this operator is not modeled", expr.location};
            return std::nullopt;
        }
        // C++ computes nothing in a bit-field's storage: a read widens it to
        // its declared type first, and an update computes in the type its width
        // promotes it to (SPEC.md ARITH-013, DECLCOVER-011).
        const bool at_storage = expr.type.bit_width != 0 || binary->operands[0].type.bit_width != 0 ||
                                binary->operands[1].type.bit_width != 0;
        if (at_storage) {
            failure_ = Failure{"an operation is stated at the width of a bit-field's storage, where C++ computes "
                               "nothing (SPEC.md DECLCOVER-011)",
                               expr.location};
            return std::nullopt;
        }
        // Nothing stated of a machine integer applies to a floating value: an
        // operation on one is a `Floating` node, never this (SPEC.md FLOAT-002).
        if (type->is_float() || binary->operands[0].type.kind == clangbridge::TypeKind::Float ||
            binary->operands[1].type.kind == clangbridge::TypeKind::Float) {
            failure_ = Failure{"an integer operation on a floating value is not modeled", expr.location};
            return std::nullopt;
        }
        vir::Binary converted;
        converted.op = convert_operator(binary->op);
        constexpr std::uint32_t kCxx20 = 202002;
        converted.every_operand = cplusplus_ >= kCxx20 && (converted.op == vir::BinaryOp::ShiftLeft ||
                                                           converted.op == vir::BinaryOp::ShiftRight);
        for (const clangbridge::Expr& operand : binary->operands) {
            std::optional<vir::Expr> converted_operand = convert(operand);
            if (!converted_operand.has_value()) {
                return std::nullopt;
            }
            converted.operands.push_back(std::move(*converted_operand));
        }
        result.node = std::move(converted);
        return result;
    }

    if (const auto* negation = std::get_if<clangbridge::Negation>(&expr.node)) {
        vir::Negation converted;
        for (const auto& operand : negation->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        return result;
    }
    // Arithmetic negation and integral conversions keep the one operand the
    // bridge read; both are integers, which the lowering checks again
    // against the types it states them at (SPEC.md ARITH-006, ARITH-008).
    if (const auto* minus = std::get_if<clangbridge::Minus>(&expr.node)) {
        if (minus->operands.size() != 1 || !type->is_integer()) {
            failure_ = Failure{"malformed arithmetic negation", expr.location};
            return std::nullopt;
        }
        auto operand = convert(minus->operands.front());
        if (!operand)
            return std::nullopt;
        result.node = vir::Minus{{std::move(*operand)}};
        return result;
    }
    if (const auto* conversion = std::get_if<clangbridge::Conversion>(&expr.node)) {
        if (conversion->operands.size() != 1 || !type->is_integer()) {
            failure_ = Failure{"malformed integral conversion", expr.location};
            return std::nullopt;
        }
        auto operand = convert(conversion->operands.front());
        if (!operand)
            return std::nullopt;
        if (!operand->type.is_integer() && !operand->type.is_boolean()) {
            failure_ = Failure{"a conversion from '" + describe(operand->type) + "' is not modeled", expr.location};
            return std::nullopt;
        }
        result.node =
            vir::Conversion{{std::move(*operand)}, conversion->written, conversion->stored, conversion->enumerated};
        return result;
    }
    if (const auto* branch = std::get_if<clangbridge::Conditional>(&expr.node)) {
        vir::Conditional converted;
        for (const auto& operand : branch->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        return result;
    }

    if (const auto* floating = std::get_if<clangbridge::Floating>(&expr.node)) {
        return convert_floating(*floating, std::move(result));
    }

    if (const auto* bound = std::get_if<clangbridge::PlaceVersion>(&expr.node)) {
        vir::PlaceVersion converted;
        converted.version = bound->version;
        converted.place = convert_place(bound->place);
        if (const std::optional<vir::Type> declared = convert_type(bound->declared)) {
            converted.declared = *declared;
        }
        for (const auto& operand : bound->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        return result;
    }

    if (const auto* place = std::get_if<clangbridge::PlaceRef>(&expr.node)) {
        result.node = vir::PlaceRef{place->version, convert_place(place->place)};
        return result;
    }

    if (const auto* loop = std::get_if<clangbridge::Loop>(&expr.node)) {
        std::vector<vir::Place> places;
        places.reserve(loop->places.size());
        for (const auto& place : loop->places)
            places.push_back(convert_place(place));
        vir::Loop converted{loop->loop, loop->heads, std::move(places), 0, 0, {}};
        // One surface invariant can state a conjunction. Each conjunct is
        // still an independent entry/preservation obligation of the one
        // loop rule; no new fact is introduced and disjunction is not split.
        const auto append_invariant = [&](auto&& self, vir::Expr value) -> void {
            if (auto* conjunction = std::get_if<vir::Binary>(&value.node);
                conjunction && conjunction->op == vir::BinaryOp::And && conjunction->operands.size() == 2) {
                for (auto& operand : conjunction->operands)
                    self(self, std::move(operand));
            } else {
                ++converted.invariants;
                converted.operands.push_back(std::move(value));
            }
        };
        // The measure and the head follow the invariants, and splitting a
        // conjunction changes how many of those there are, so they are held
        // back and appended once every invariant is in place.
        std::vector<vir::Expr> trailing;
        for (std::size_t index = 0; index < loop->operands.size(); ++index) {
            auto value = convert(loop->operands[index]);
            if (!value)
                return std::nullopt;
            if (index >= loop->heads.size() && index < loop->heads.size() + loop->invariants)
                append_invariant(append_invariant, std::move(*value));
            else if (index < loop->heads.size())
                converted.operands.push_back(std::move(*value));
            else
                trailing.push_back(std::move(*value));
        }
        converted.measures = loop->measures;
        for (auto& value : trailing)
            converted.operands.push_back(std::move(value));
        result.node = std::move(converted);
        return result;
    }

    if (const auto* next = std::get_if<clangbridge::Iterate>(&expr.node)) {
        vir::Iterate converted{next->loop, {}};
        for (const auto& operand : next->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        return result;
    }

    // A claim that this path cannot occur (SPEC.md VERIFIED-023). Only a
    // verified body has one, so only its conversion is given the names.
    if (const auto* claim = std::get_if<clangbridge::PathContradiction>(&expr.node)) {
        const ResolvedClaim* resolved = nullptr;
        if (claims_ != nullptr) {
            if (const auto found = claims_->find(claim->marker); found != claims_->end()) {
                resolved = &found->second;
            }
        }
        if (resolved == nullptr) {
            failure_ = Failure{"a claim that a path cannot occur is written where this implementation does not "
                               "read one",
                               expr.location};
            return std::nullopt;
        }
        vir::PathContradiction converted{resolved->proof, resolved->evidence, {}, resolved->omitted};
        for (const auto& operand : claim->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        return result;
    }
    if (const auto* split = std::get_if<clangbridge::CaseSplit>(&expr.node)) {
        return convert_split(*split, expr, std::move(result));
    }
    // A path that ends by throwing (SPEC.md 33): only the thrown value, when
    // it is modeled, is converted, because its evaluation is still owed.
    if (const auto* thrown = std::get_if<clangbridge::ExceptionalExit>(&expr.node)) {
        vir::ExceptionalExit converted;
        for (const auto& operand : thrown->operands) {
            auto value = convert(operand);
            if (!value)
                return std::nullopt;
            converted.operands.push_back(std::move(*value));
        }
        result.node = std::move(converted);
        return result;
    }
    // A statement that may end by an exception (SPEC.md Annex K.2). Where
    // every site is a call of a function shown not to end by one, only the
    // normal continuation is kept; otherwise both, each a path of its own.
    // Nothing is pruned where no such showing was asked for. An edge without a
    // site is a choice C++ leaves open, so neither path is dropped (EXPR-002).
    if (const auto* edge = std::get_if<clangbridge::ExceptionalEdge>(&expr.node)) {
        const bool order = edge->kind == clangbridge::ExceptionalEdge::Kind::OperandOrder;
        if (edge->operands.size() != 2 || edge->sites.empty() != order) {
            failure_ = Failure{"malformed exceptional edge", expr.location};
            return std::nullopt;
        }
        if (shown_ && !order && std::ranges::all_of(edge->sites, [&](const clangbridge::ThrowingSite& site) {
                return shown_(site.callee_usr);
            })) {
            return convert(edge->operands[0]);
        }
        auto normal = convert(edge->operands[0]);
        if (!normal) {
            return std::nullopt;
        }
        auto exceptional = convert(edge->operands[1]);
        if (!exceptional) {
            return std::nullopt;
        }
        result.node = vir::ExceptionalEdge{{std::move(*normal), std::move(*exceptional)}};
        return result;
    }
    // An unsafe block on this path (SPEC.md 26): no value and no fact, only
    // the rest of the path under the fresh versions the block leaves.
    if (const auto* region = std::get_if<clangbridge::UnsafeRegion>(&expr.node)) {
        if (region->operands.size() != 1) {
            failure_ = Failure{"malformed unsafe region", expr.location};
            return std::nullopt;
        }
        auto continued = convert(region->operands.front());
        if (!continued) {
            return std::nullopt;
        }
        result.node = vir::UnsafeRegion{{std::move(*continued)}};
        return result;
    }
    // A binder of an arm is the value its case exposes. The type Clang
    // resolved for its declaration must be that value's type, or what the
    // arm said about it was resolved at some other type.
    if (const auto* binder = std::get_if<clangbridge::CaseBinder>(&expr.node)) {
        const auto found = binders_.find(std::tuple{binder->marker, binder->arm, binder->index});
        if (found == binders_.end()) {
            failure_ = Failure{"a case binder is read where its arm does not stand", expr.location};
            return std::nullopt;
        }
        if (!(found->second.type == result.type)) {
            failure_ = Failure{"a case binder was resolved at type '" + describe(result.type) +
                                   "', but its case binds a value of type '" + describe(found->second.type) + "'",
                               expr.location};
            return std::nullopt;
        }
        vir::Expr value = found->second;
        value.provenance = result.provenance;
        return value;
    }
    // Every other node kind is refused by name rather than assumed to be
    // `Unsupported`. A kind added to the bridge with no handler here used
    // to reach `std::get` and throw `bad_variant_access` out of the
    // compiler: an unhandled expression form must fail closed, not by
    // exception (`AGENTS.md` 7, 23, 36).
    if (const auto* unsupported = std::get_if<clangbridge::Unsupported>(&expr.node)) {
        failure_ = Failure{unsupported->reason, expr.location};
        return std::nullopt;
    }
    failure_ = Failure{"this expression form has no formal meaning in this implementation", expr.location};
    return std::nullopt;
}

std::optional<vir::Expr> ExpressionElaborator::convert_floating(const clangbridge::Floating& floating,
                                                                vir::Expr result) {
    using Op = vir::Floating::Op;
    const source::SourceLocation location = result.provenance.range.begin;
    const auto malformed = [&]() -> std::optional<vir::Expr> {
        failure_ = Failure{"malformed floating operation", location};
        return std::nullopt;
    };
    vir::Floating converted;
    switch (floating.op) {
        case clangbridge::FloatOperation::Literal:
            converted.op = Op::Literal;
            break;
        case clangbridge::FloatOperation::Add:
            converted.op = Op::Add;
            break;
        case clangbridge::FloatOperation::Sub:
            converted.op = Op::Sub;
            break;
        case clangbridge::FloatOperation::Mul:
            converted.op = Op::Mul;
            break;
        case clangbridge::FloatOperation::Div:
            converted.op = Op::Div;
            break;
        case clangbridge::FloatOperation::Neg:
            converted.op = Op::Neg;
            break;
        case clangbridge::FloatOperation::Equal:
            converted.op = Op::Equal;
            break;
        case clangbridge::FloatOperation::NotEqual:
            converted.op = Op::NotEqual;
            break;
        case clangbridge::FloatOperation::Less:
            converted.op = Op::Less;
            break;
        case clangbridge::FloatOperation::LessEqual:
            converted.op = Op::LessEqual;
            break;
        case clangbridge::FloatOperation::Greater:
            converted.op = Op::Greater;
            break;
        case clangbridge::FloatOperation::GreaterEqual:
            converted.op = Op::GreaterEqual;
            break;
        case clangbridge::FloatOperation::FromInteger:
            converted.op = Op::FromInteger;
            break;
        case clangbridge::FloatOperation::Truncate:
            converted.op = Op::Truncate;
            break;
        case clangbridge::FloatOperation::Convert:
            converted.op = Op::Convert;
            break;
    }
    converted.bits = floating.bits;
    for (const clangbridge::Expr& operand : floating.operands) {
        std::optional<vir::Expr> value = convert(operand);
        if (!value) {
            return std::nullopt;
        }
        converted.operands.push_back(std::move(*value));
    }
    const vir::Type& type = result.type;
    const auto width = [](const vir::Type& checked) -> std::uint16_t {
        const auto* format = std::get_if<vir::FloatType>(&checked.node);
        return format != nullptr ? format->width : std::uint16_t{0};
    };
    const std::size_t count = converted.operands.size();
    const auto operand_width = [&](std::size_t index) {
        return index < count ? width(converted.operands[index].type) : std::uint16_t{0};
    };
    bool shaped = false;
    switch (converted.op) {
        case Op::Literal:
            shaped = count == 0 && width(type) != 0 && (width(type) == 64 || converted.bits >> 32U == 0);
            break;
        case Op::Add:
        case Op::Sub:
        case Op::Mul:
        case Op::Div:
            shaped =
                count == 2 && width(type) != 0 && operand_width(0) == width(type) && operand_width(1) == width(type);
            break;
        case Op::Neg:
            shaped = count == 1 && width(type) != 0 && operand_width(0) == width(type);
            break;
        case Op::Equal:
        case Op::NotEqual:
        case Op::Less:
        case Op::LessEqual:
        case Op::Greater:
        case Op::GreaterEqual:
            shaped = count == 2 && type.is_boolean() && operand_width(0) != 0 && operand_width(0) == operand_width(1);
            break;
        case Op::FromInteger:
            shaped = count == 1 && width(type) != 0 &&
                     ((converted.operands[0].type.is_integer() && !converted.operands[0].type.is_domain() &&
                       converted.operands[0].type.integer_type().width <= 64) ||
                      converted.operands[0].type.is_boolean());
            break;
        case Op::Truncate:
            shaped = count == 1 && operand_width(0) != 0 && type.is_integer() && !type.is_domain() &&
                     type.integer_type().width <= 64;
            break;
        case Op::Convert:
            shaped = count == 1 && width(type) != 0 && operand_width(0) != 0 && operand_width(0) != width(type);
            break;
    }
    if (!shaped) {
        return malformed();
    }
    result.node = std::move(converted);
    return result;
}

} // namespace cppl::elaboration
