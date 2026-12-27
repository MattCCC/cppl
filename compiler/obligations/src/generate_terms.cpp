// Lowering VIR types and values into core types and terms.

#include "bits.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "generate_detail.hpp"
#include "library.hpp"
#include "lowering.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

using detail::generation::fail;
using detail::generation::lower_type;
using detail::generation::TermLowering;

namespace {

using detail::Failure;

} // namespace

namespace detail::generation {

std::unexpected<Failure> fail(std::string reason, const source::SourceLocation& location) {
    return std::unexpected(Failure{std::move(reason), location, {}});
}

std::optional<kernel::Type> lower_type(const vir::Type& type) {
    // C++ `bool` has exactly the two values the core's one-bit unsigned integer
    // has, and no arithmetic on it is modeled: every promotion to `int` is a
    // conversion the bridge already refuses (SPEC.md 29.2).
    if (type.is_boolean() || type.is_void()) {
        return kernel::Type{kernel::kBoolean};
    }
    if (type.is_value()) {
        std::vector<kernel::Type> projections;
        for (const auto& child : std::get<vir::ValueType>(type.node).projections) {
            auto lowered = lower_type(child);
            if (!lowered)
                return std::nullopt;
            projections.push_back(std::move(*lowered));
        }
        return kernel::Type::value(type.representation.identity, std::move(projections));
    }
    if (const auto* floating = std::get_if<vir::FloatType>(&type.node)) {
        if (floating->width != 32 && floating->width != 64) {
            return std::nullopt;
        }
        return kernel::Type::floating(floating->width == 32 ? kernel::FloatFormat::Binary32
                                                            : kernel::FloatFormat::Binary64);
    }
    if (!type.is_integer()) {
        return std::nullopt;
    }
    // `@Z` and `@N` are both the core's integers; what keeps a value of `@N`
    // nonnegative is stated where it is formed and where it is bound.
    if (type.is_domain()) {
        return kernel::Type{kernel::kMathInteger};
    }
    const vir::IntType& integer = type.integer_type();
    return kernel::Type::integer(integer.width,
                                 integer.is_signed ? kernel::Signedness::Signed : kernel::Signedness::Unsigned);
}

} // namespace detail::generation

namespace {

// The indexed domain an array type denotes, for an observation whose index is a
// term (FOUNDATIONS.md 45).
//
// The extent comes from the resolved type, never from which elements happen to
// have been observed already: the type establishes the shape, and element facts
// only describe particular observations of it (ARCHITECTURE.md ARCH-ELEM-004).
// A homogeneous domain also requires that every element lower alike, so a
// signature whose components disagree is not one of these.
std::optional<kernel::Type> lower_indexed_type(const vir::Type& type) {
    // `std::array<T, N>` is observed at an index exactly as `T[N]` is
    // (SPEC.md STDMODEL-011).
    if (!type.is_value() || (type.representation.kind != source::RepresentationKind::Array &&
                             type.representation.kind != source::RepresentationKind::StdArray)) {
        return std::nullopt;
    }
    const auto& projections = std::get<vir::ValueType>(type.node).projections;
    if (projections.empty()) {
        return std::nullopt;
    }
    auto element = lower_type(projections.front());
    if (!element) {
        return std::nullopt;
    }
    for (const auto& child : projections) {
        auto lowered = lower_type(child);
        if (!lowered || !(*lowered == *element))
            return std::nullopt;
    }
    return kernel::Type::indexed(std::move(*element), static_cast<kernel::Wide>(projections.size()));
}

std::optional<kernel::PrimOp> comparison(vir::BinaryOp op) {
    switch (op) {
        case vir::BinaryOp::Equal:
            return kernel::PrimOp::Equal;
        case vir::BinaryOp::NotEqual:
            return kernel::PrimOp::NotEqual;
        case vir::BinaryOp::Less:
            return kernel::PrimOp::Less;
        case vir::BinaryOp::LessEqual:
            return kernel::PrimOp::LessEqual;
        case vir::BinaryOp::Greater:
            return kernel::PrimOp::Greater;
        case vir::BinaryOp::GreaterEqual:
            return kernel::PrimOp::GreaterEqual;
        case vir::BinaryOp::Add:
        case vir::BinaryOp::Sub:
        case vir::BinaryOp::Mul:
        case vir::BinaryOp::Div:
        case vir::BinaryOp::Rem:
        case vir::BinaryOp::And:
        case vir::BinaryOp::Or:
        case vir::BinaryOp::ShiftLeft:
        case vir::BinaryOp::ShiftRight:
        case vir::BinaryOp::BitAnd:
        case vir::BinaryOp::BitOr:
        case vir::BinaryOp::BitXor:
        case vir::BinaryOp::AddWrapping:
        case vir::BinaryOp::SubWrapping:
        case vir::BinaryOp::MulWrapping:
        case vir::BinaryOp::AddOverflows:
        case vir::BinaryOp::SubOverflows:
        case vir::BinaryOp::MulOverflows:
            return std::nullopt;
    }
    return std::nullopt;
}

// The bit operation a C++ `&`, `|` or `^` denotes, at the common type Clang
// gave it after the usual arithmetic conversions (SPEC.md CONSTRUCT-035 to
// CONSTRUCT-037). Each is defined for every operand value.
std::optional<detail::BitOperation> bit_operation(vir::BinaryOp op) {
    switch (op) {
        case vir::BinaryOp::BitAnd:
            return detail::BitOperation::And;
        case vir::BinaryOp::BitOr:
            return detail::BitOperation::Or;
        case vir::BinaryOp::BitXor:
            return detail::BitOperation::Xor;
        default:
            return std::nullopt;
    }
}

// The total core primitive a C++ arithmetic operator is stated with, at the
// common type Clang gave the operation after the integral promotions and the
// usual arithmetic conversions. Where that type is unsigned, C++ defines `+`,
// `-` and `*` modulo 2^width exactly as the wrapping primitives do (SPEC.md
// ARITH-003). Where it is signed, and for `/` and `%` at any type, C++ defines
// the operator only under a condition, which every evaluation owes as an
// obligation of its own (definedness.cpp, SPEC.md ARITH-006, ARITH-007); once
// it is discharged, the linear rule proves the primitive's value is the exact
// C++ result. Stating a term never proves or assumes one.
//
// What `__builtin_*_overflow` stores is that primitive at every operand value,
// owing nothing (SPEC.md ARITH-015).
std::optional<kernel::PrimOp> arithmetic(vir::BinaryOp op) {
    switch (op) {
        case vir::BinaryOp::Add:
        case vir::BinaryOp::AddWrapping:
            return kernel::PrimOp::AddWrap;
        case vir::BinaryOp::Sub:
        case vir::BinaryOp::SubWrapping:
            return kernel::PrimOp::SubWrap;
        case vir::BinaryOp::Mul:
        case vir::BinaryOp::MulWrapping:
            return kernel::PrimOp::MulWrap;
        case vir::BinaryOp::Div:
            return kernel::PrimOp::Quotient;
        case vir::BinaryOp::Rem:
            return kernel::PrimOp::Remainder;
        default:
            return std::nullopt;
    }
}

// The representability primitive whose negation `__builtin_*_overflow`
// returns: whether the exact result of its operands is not a value of their
// type (SPEC.md ARITH-015).
std::optional<kernel::PrimOp> representability(vir::BinaryOp op) {
    switch (op) {
        case vir::BinaryOp::AddOverflows:
            return kernel::PrimOp::AddFits;
        case vir::BinaryOp::SubOverflows:
            return kernel::PrimOp::SubFits;
        case vir::BinaryOp::MulOverflows:
            return kernel::PrimOp::MulFits;
        default:
            return std::nullopt;
    }
}

std::string operation_name(vir::BinaryOp op) {
    switch (op) {
        case vir::BinaryOp::Sub:
            return "subtraction";
        case vir::BinaryOp::Mul:
            return "multiplication";
        case vir::BinaryOp::Div:
            return "division";
        case vir::BinaryOp::Rem:
            return "remainder";
        case vir::BinaryOp::ShiftLeft:
            return "left shift";
        case vir::BinaryOp::ShiftRight:
            return "right shift";
        case vir::BinaryOp::BitAnd:
            return "bitwise and";
        case vir::BinaryOp::BitOr:
            return "bitwise or";
        case vir::BinaryOp::BitXor:
            return "bitwise exclusive or";
        default:
            return "addition";
    }
}

// A read of a local lowers its version's value again and the core has no
// sharing, so locals that each read the previous one twice double the term per
// statement. Past this bound the value is refused rather than expanded.
constexpr std::size_t kMaxTermNodes = std::size_t{1} << 14;

} // namespace

std::expected<kernel::Term, Failure> TermLowering::lower(const vir::Expr& expr) {
    const source::SourceLocation& location = expr.provenance.range.begin;

    // A local denotes the value its current version was given, so lowering
    // a version binds it and lowering a read replays that value here. The
    // value is a term, never a fresh unknown: nothing about the local is
    // assumed. The binding is scoped to the body under the version, so a
    // sibling arm's version cannot be read here even from malformed VIR.
    if (const auto* bound = std::get_if<vir::PlaceVersion>(&expr.node)) {
        if (bound->operands.size() != 2 || versions_.contains(bound->version)) {
            return fail("malformed local version", location);
        }
        // C++ evaluates the value where the local is written, whether or
        // not anything reads it afterwards, so it must be modeled there:
        // an unread signed overflow is still undefined behaviour.
        const std::uint32_t enclosing = replay_bound_;
        replay_bound_ = bound->version;
        auto evaluated = lower(bound->operands[0]);
        replay_bound_ = enclosing;
        if (!evaluated) {
            return evaluated;
        }
        versions_.emplace(bound->version, &bound->operands[0]);
        auto body = lower(bound->operands[1]);
        versions_.erase(bound->version);
        return body;
    }

    // A version's value reads only versions established before it, which
    // are numbered below it. Replaying under that bound makes a cycle
    // through malformed VIR a refusal rather than unbounded recursion.
    if (const auto* local = std::get_if<vir::PlaceRef>(&expr.node)) {
        // A loop's head version is a bound variable: what the path states
        // about it is all that is known.
        if (opaque_ != nullptr) {
            if (const auto head = opaque_->find(local->version); head != opaque_->end()) {
                if (head->second >= parameter_count_ || local->version >= replay_bound_) {
                    return fail("'" + describe(local->place) + "' is read outside the loop that gives it a value",
                                location);
                }
                return kernel::Term::variable(kernel::parameter_reference(parameter_count_, head->second));
            }
        }
        const auto version = versions_.find(local->version);
        if (version == versions_.end() || local->version >= replay_bound_) {
            return fail("'" + describe(local->place) + "' is read outside the path that gives it a value", location);
        }
        const std::uint32_t enclosing = replay_bound_;
        replay_bound_ = local->version;
        auto value = lower(*version->second);
        replay_bound_ = enclosing;
        return value;
    }

    if (++nodes_ > kMaxTermNodes) {
        return fail("this value expands to more than " + std::to_string(kMaxTermNodes) +
                        " core terms: each read of a local repeats the value it was given",
                    location);
    }
    const std::optional<kernel::Type> type = lower_type(expr.type);

    if (const auto* parameter = std::get_if<vir::ParameterRef>(&expr.node)) {
        if (indices_ != nullptr)
            return (*indices_)(expr);
        if (parameter->parameter >= parameter_count_) {
            return fail("parameter reference is outside the declaration's parameter list", location);
        }
        return kernel::Term::variable(kernel::parameter_reference(parameter_count_, parameter->parameter));
    }

    if (const auto* projection = std::get_if<vir::Projection>(&expr.node)) {
        if (projection->operands.size() != 1)
            return fail("malformed logical projection", location);
        auto domain = lower_type(projection->operands[0].type);
        if (!domain || !domain->is_value())
            return fail("projection has no abstract domain", location);
        const auto& signature = std::get<kernel::ValueType>(domain->node).projections;
        if (!type || projection->index >= signature.size() || signature[projection->index] != *type)
            return fail("projection result disagrees with its domain signature", location);
        auto subject = lower(projection->operands[0]);
        if (!subject)
            return subject;
        return kernel::Term::project(*domain, projection->index, std::move(*subject));
    }

    if (const auto* element = std::get_if<vir::Element>(&expr.node)) {
        if (element->operands.size() != 2)
            return fail("malformed element observation", location);
        const bool lookup =
            source::math_domain(element->operands[0].type.representation.identity) == source::MathDomain::Lookup;
        auto domain = lookup ? lower_type(element->operands[0].type) : lower_indexed_type(element->operands[0].type);
        if (!domain)
            return fail("this observation has no modeled indexed or keyed structure", location);
        if (lookup) {
            const auto* signature = std::get_if<kernel::ValueType>(&domain->node);
            const auto key = lower_type(element->operands[1].type);
            if (signature == nullptr || signature->identity != source::kMathLookup ||
                signature->projections.size() != 2 || !key || *key != signature->projections[0] || !type ||
                *type != signature->projections[1])
                return fail("mathematical lookup disagrees with its key/value signature", location);
        } else {
            const auto& observed = std::get<kernel::IndexedType>(domain->node).element.front();
            if (!type || !(observed == *type))
                return fail("element result disagrees with its element type", location);
        }
        auto subject = lower(element->operands[0]);
        if (!subject)
            return subject;
        auto index = lower(element->operands[1]);
        if (!index)
            return index;
        return kernel::Term::element(*domain, std::move(*subject), std::move(*index));
    }

    if (const auto* literal = std::get_if<vir::IntLiteral>(&expr.node)) {
        if (expr.type.is_void() && literal->value != 0)
            return fail("malformed void completion", location);
        if (!type.has_value()) {
            return fail("a literal of type '" + vir::describe(expr.type) + "' has no core representation", location);
        }
        if (!type->is_integer())
            return fail("literal requires an integer domain", location);
        const auto integer = type->integer_type();
        // A u64 literal above the signed range arrives with its bits in a
        // negative `int64_t`. The core denotes the value itself, so the
        // bits are read back as the unsigned value they stand for.
        if (integer.width == 64 && integer.signedness == kernel::Signedness::Unsigned && literal->value < 0) {
            return kernel::Term::literal(integer,
                                         static_cast<kernel::Wide>(static_cast<std::uint64_t>(literal->value)));
        }
        return kernel::Term::literal(integer, literal->value);
    }

    if (const auto* call = std::get_if<vir::Call>(&expr.node)) {
        if (call->formal_membership)
            return fail("a proof-only refinement application is not a value term", location);
        if (calls_ != nullptr) {
            const auto binding = calls_->find(expr.id.value);
            if (binding != calls_->end()) {
                if (binding->second >= parameter_count_) {
                    return fail("call result is outside its logical scope", location);
                }
                return kernel::Term::variable(kernel::parameter_reference(parameter_count_, binding->second));
            }
        }
        // A payload a specification reads is that payload's projection of the
        // value, as the summary of the read states it (TRUST.md TCB-LIB-012);
        // the state it owes is the specification's to state, as it states a
        // nonzero divisor (definedness.cpp). A body's read is the result the
        // path bound above, never this.
        if (call->library.has_value() && source::is_sum(call->library->container) &&
            call->library->operation == source::LibraryOperation::Get && payloads_) {
            if (call->arguments.size() != 1)
                return fail("malformed payload read", location);
            auto domain = lower_type(call->arguments.front().type);
            if (!domain || !domain->is_value())
                return fail("a payload is read of a value with no abstract domain", location);
            const auto& signature = std::get<kernel::ValueType>(domain->node).projections;
            const std::uint32_t read = call->library->projection;
            if (!type || read == 0 || read >= signature.size() || signature[read] != *type)
                return fail("a payload read disagrees with its value's signature", location);
            auto subject = lower(call->arguments.front());
            if (!subject)
                return subject;
            return kernel::Term::project(*domain, read, std::move(*subject));
        }
        // So is the value another reading operation of one states, which owes
        // nothing (TRUST.md TCB-LIB-012).
        if (call->library.has_value() && payloads_ &&
            (source::is_sum(call->library->container) ||
             call->library->operation == source::LibraryOperation::ComputeValue)) {
            if (call->library->container == source::RepresentationKind::BitCeil)
                return fail("'std::bit_ceil' needs a call-site representability obligation", location);
            std::vector<kernel::Type> domains;
            std::vector<kernel::Term> values;
            for (const vir::Expr& argument : call->arguments) {
                const auto domain = lower_type(argument.type);
                auto value = lower(argument);
                if (!value)
                    return value;
                if (!domain)
                    return fail("a value an operation reads has no core representation", location);
                domains.push_back(*domain);
                values.push_back(std::move(*value));
            }
            if (!type || call->arguments.empty())
                return fail("a library observation has no result domain", location);
            auto stated = call->library->operation == source::LibraryOperation::ComputeValue
                              ? detail::computed_value(*call->library, domains, values, *type)
                              : detail::specified_value(*call->library, call->arguments.front().type, domains, values);
            if (!stated)
                return fail("'" + call->callee_name + "' is not modeled for these argument and result types", location);
            return std::move(*stated);
        }
        // What a floating value is classified as is the core's own
        // classification of it, as the summary of the call states it; a body's is
        // the result its path bound above.
        if (call->library.has_value() && payloads_) {
            if (auto classified = lower_classification(expr, *call)) {
                return std::move(*classified);
            }
        }
        // The least or the greatest of values a specification compares is the
        // choice between them [alg.min.max] states, as the summary of the
        // call states it (TRUST.md TCB-LIB-015). A body's is the result the
        // path bound above, never this, and a definition's is refused: what
        // unfolds it would not say what its value rests on.
        if (call->library.has_value() && payloads_ &&
            (call->library->operation == source::LibraryOperation::Min ||
             call->library->operation == source::LibraryOperation::Max)) {
            // Each comparison repeats the choice made so far.
            constexpr std::size_t kMaxCompared = 4;
            if (!type || !type->is_integer() || call->arguments.empty() || call->arguments.size() > kMaxCompared ||
                std::ranges::any_of(call->arguments, [&](const vir::Expr& value) {
                    return !(value.type.erased() == expr.type.erased());
                }))
                return fail("malformed choice of the least or the greatest value", location);
            const kernel::IntType integer = type->integer_type();
            auto chosen = lower(call->arguments.front());
            for (std::size_t next = 1; chosen && next < call->arguments.size(); ++next) {
                auto value = lower(call->arguments[next]);
                if (!value)
                    return value;
                const bool least = call->library->operation == source::LibraryOperation::Min;
                kernel::Term passes = kernel::Term::primitive(kernel::PrimOp::Less, integer,
                                                              least ? std::vector<kernel::Term>{*value, *chosen}
                                                                    : std::vector<kernel::Term>{*chosen, *value});
                chosen = kernel::Term::primitive(kernel::PrimOp::Select, integer,
                                                 {std::move(passes), std::move(*value), std::move(*chosen)});
            }
            return chosen;
        }
        std::optional<kernel::DefId> callee;
        if (const auto definition = definitions_.find(call->callee.usr); definition != definitions_.end()) {
            callee = definition->second;
        } else if (guarded_ != nullptr) {
            // A characterized function has no definition: only a binder a
            // contract clause states it by stands for an application of it
            // (SPEC.md SPECEXPR-006), bound above.
            const auto guarded = std::ranges::find(*guarded_, call->callee.usr, &GuardedDefinition::function);
            if (guarded != guarded_->end() && !guarded->characterized) {
                callee = guarded->definition;
            }
        }
        if (!callee.has_value()) {
            return std::unexpected(
                Failure{"'" + call->callee_name + "' is not available to the formal core as a definition", location,
                        call->callee.usr});
        }
        std::vector<kernel::Term> arguments;
        arguments.reserve(call->arguments.size());
        for (const vir::Expr& argument : call->arguments) {
            std::expected<kernel::Term, Failure> lowered = lower(argument);
            if (!lowered) {
                return lowered;
            }
            arguments.push_back(std::move(*lowered));
        }
        return kernel::Term::call(*callee, std::move(arguments));
    }

    // A struct value assembled from its members is the fresh value the path that
    // evaluates it binds, and nothing anywhere else (TRUST.md TCB-AGGREGATE-001).
    if (std::holds_alternative<vir::Aggregate>(expr.node)) {
        if (calls_ != nullptr) {
            const auto binding = calls_->find(expr.id.value);
            if (binding != calls_->end()) {
                if (binding->second >= parameter_count_) {
                    return fail("an assembled struct value is outside its logical scope", location);
                }
                return kernel::Term::variable(kernel::parameter_reference(parameter_count_, binding->second));
            }
        }
        return fail("a struct value assembled from its members has no term outside a path that evaluates it: "
                    "the formal core builds no value from components, so such a value is verified path by path "
                    "and never unfolded",
                    location);
    }

    if (const auto* binary = std::get_if<vir::Binary>(&expr.node)) {
        // As a value, `a && b` is `a ? b : false` and `a || b` is `a ? true : b`.
        if (binary->op == vir::BinaryOp::And || binary->op == vir::BinaryOp::Or) {
            auto lhs = binary->operands.size() == 2 ? lower(binary->operands[0]) : fail("malformed", location);
            auto rhs = lhs ? lower(binary->operands[1]) : lhs;
            if (!rhs || !type || !expr.type.is_boolean())
                return rhs ? fail("malformed connective", location) : rhs;
            const bool both = binary->op == vir::BinaryOp::And;
            const auto fixed = kernel::Term::literal(type->integer_type(), both ? 0 : 1);
            return kernel::Term::primitive(kernel::PrimOp::Select, type->integer_type(),
                                           {*lhs, both ? *rhs : fixed, both ? fixed : *rhs});
        }
        if (const auto op = comparison(binary->op)) {
            if (binary->operands.size() != 2 || !expr.type.is_boolean()) {
                return fail("malformed comparison", location);
            }
            const auto left = lower_type(binary->operands[0].type);
            const auto right = lower_type(binary->operands[1].type);
            // Two abstract values, pointers among them, have no order and
            // no machine equality the core states: `==` on them is refused,
            // never lowered as an integer comparison of something else.
            if (!left || !right || !(*left == *right) || !left->is_integer()) {
                return fail("comparison requires equal-typed modeled integers", location);
            }
            auto lhs = lower(binary->operands[0]);
            auto rhs = lower(binary->operands[1]);
            if (!lhs || !rhs)
                return std::unexpected(!lhs ? lhs.error() : rhs.error());
            return kernel::Term::primitive(*op, left->integer_type(), {std::move(*lhs), std::move(*rhs)});
        }
        // A shift's count keeps its own promoted type; the shifted operand
        // has the result's (SPEC.md ARITH-005, EXPR-011). The value is the
        // operand times, or truncated over, `2^count`: C++'s wherever the
        // shift's obligations hold (definedness.cpp), which are owed apart.
        if (binary->op == vir::BinaryOp::ShiftLeft || binary->op == vir::BinaryOp::ShiftRight) {
            // Shifts and bit operations are stated over a machine word's
            // bits; `@Z` has none, so neither its operand nor its count is
            // ever lowered here (RFC 0026).
            if (binary->operands.size() != 2 || !type || !type->is_integer() || expr.type.is_boolean() ||
                !kernel::is_machine(type->integer_type()) || binary->operands[0].type.is_boolean() ||
                lower_type(binary->operands[0].type) != type) {
                return fail("a shift requires an integer operand of its own promoted type", location);
            }
            const std::optional<kernel::Type> count_type = lower_type(binary->operands[1].type);
            if (!count_type || !count_type->is_integer() || !kernel::is_machine(count_type->integer_type()) ||
                binary->operands[1].type.is_boolean()) {
                return fail("a shift count requires a modeled integer type", location);
            }
            auto value = lower(binary->operands[0]);
            if (!value) {
                return value;
            }
            auto count = lower(binary->operands[1]);
            if (!count) {
                return count;
            }
            bit_nodes_ += detail::shift_nodes(binary->op == vir::BinaryOp::ShiftLeft, binary->every_operand,
                                              type->integer_type(), *value, *count);
            if (const std::optional<std::string> oversized = detail::oversized_bit_term(bit_nodes_, true)) {
                return fail("'" + vir::describe(expr) + "' is not stated: " + *oversized, location);
            }
            return detail::shifted(binary->op == vir::BinaryOp::ShiftLeft, binary->every_operand, type->integer_type(),
                                   *value, count_type->integer_type(), *count);
        }
        if (const std::optional<detail::BitOperation> bits = bit_operation(binary->op)) {
            if (binary->operands.size() != 2 || !type || !type->is_integer() || expr.type.is_boolean() ||
                !kernel::is_machine(type->integer_type())) {
                return fail(operation_name(binary->op) + " at type '" + vir::describe(expr.type) + "' is not modeled",
                            location);
            }
            std::vector<kernel::Term> operands;
            for (const vir::Expr& operand : binary->operands) {
                if (lower_type(operand.type) != type || operand.type.is_boolean()) {
                    return fail("a bit operation requires operands of its own modeled type", location);
                }
                std::expected<kernel::Term, Failure> lowered = lower(operand);
                if (!lowered) {
                    return lowered;
                }
                operands.push_back(std::move(*lowered));
            }
            bit_nodes_ += detail::bitwise_nodes(*bits, type->integer_type(), operands[0], operands[1]);
            if (const std::optional<std::string> oversized = detail::oversized_bit_term(bit_nodes_, false)) {
                return fail("'" + vir::describe(expr) + "' is not stated: " + *oversized, location);
            }
            return detail::bitwise(*bits, type->integer_type(), operands[0], operands[1]);
        }
        if (const std::optional<kernel::PrimOp> fits = representability(binary->op)) {
            const std::optional<kernel::Type> operand =
                binary->operands.size() == 2 ? lower_type(binary->operands[0].type) : std::nullopt;
            if (!expr.type.is_boolean() || !operand || !operand->is_integer() ||
                !kernel::is_machine(operand->integer_type()) || binary->operands[0].type.is_boolean() ||
                binary->operands[1].type.is_boolean() || lower_type(binary->operands[1].type) != operand) {
                return fail("an overflow test requires two operands of one modeled machine integer type", location);
            }
            auto lhs = lower(binary->operands[0]);
            if (!lhs) {
                return lhs;
            }
            auto rhs = lower(binary->operands[1]);
            if (!rhs) {
                return rhs;
            }
            return kernel::Term::primitive(
                kernel::PrimOp::Not, kernel::kBoolean,
                {kernel::Term::primitive(*fits, operand->integer_type(), {std::move(*lhs), std::move(*rhs)})});
        }
        const std::optional<kernel::PrimOp> primitive = arithmetic(binary->op);
        if (!primitive.has_value() || binary->operands.size() != 2) {
            return fail("'" + vir::describe(binary->op) + "' does not denote a value in the formal core", location);
        }
        if (!type.has_value() || !type->is_integer() || expr.type.is_boolean()) {
            return fail(operation_name(binary->op) + " at type '" + vir::describe(expr.type) + "' is not modeled",
                        location);
        }

        const kernel::IntType integer = type->integer_type();
        std::vector<kernel::Term> operands;
        operands.reserve(binary->operands.size());
        for (const vir::Expr& operand : binary->operands) {
            // C++ converted each operand to the operation's type, and each
            // conversion Clang recorded is a node of its own, so what is
            // left is that machine type, whatever it was spelled.
            if (lower_type(operand.type) != type || operand.type.is_boolean()) {
                return fail("arithmetic requires operands of its own modeled type", location);
            }
            std::expected<kernel::Term, Failure> lowered = lower(operand);
            if (!lowered) {
                return lowered;
            }
            operands.push_back(std::move(*lowered));
        }
        return kernel::Term::primitive(*primitive, integer, std::move(operands));
    }

    if (const auto* floating = std::get_if<vir::Floating>(&expr.node)) {
        return lower_floating(expr, *floating);
    }

    if (const auto* negation = std::get_if<vir::Negation>(&expr.node)) {
        if (negation->operands.size() != 1 || !negation->operands[0].type.is_boolean()) {
            return fail("negation requires a comparison predicate", location);
        }
        auto operand = lower(negation->operands[0]);
        if (!operand)
            return operand;
        return kernel::Term::primitive(kernel::PrimOp::Not, kernel::kBoolean, {std::move(*operand)});
    }
    // `-x` is `0 - x` at the promoted type: modular for an unsigned type,
    // and for a signed one owing the same representability a subtraction
    // from zero owes (SPEC.md ARITH-006).
    if (const auto* minus = std::get_if<vir::Minus>(&expr.node)) {
        if (minus->operands.size() != 1 || !type || !type->is_integer() || expr.type.is_boolean() ||
            lower_type(minus->operands[0].type) != type) {
            return fail("arithmetic negation requires an integer operand of its own type", location);
        }
        auto operand = lower(minus->operands[0]);
        if (!operand)
            return operand;
        return kernel::Term::primitive(kernel::PrimOp::SubWrap, type->integer_type(),
                                       {kernel::Term::literal(type->integer_type(), 0), std::move(*operand)});
    }
    // An integral conversion Clang recorded, stated as two's-complement
    // reduction into the target type. That is C++'s conversion to an
    // unsigned type. To a signed type, every evaluation owes that the value
    // is representable in the target, and where it is the reduction's value
    // is proven to be that value unchanged (SPEC.md ARITH-008). `bool` is
    // the core's one-bit unsigned type, so its conversion to an integer type
    // is this reduction of 0 or 1, which is C++'s. A conversion to `bool`
    // is whether the value is nonzero and is never stated this way.
    if (const auto* conversion = std::get_if<vir::Conversion>(&expr.node)) {
        if (conversion->operands.size() != 1 || !type || !type->is_integer() || expr.type.is_boolean()) {
            return fail("an integral conversion requires integer operand and result types", location);
        }
        const std::optional<kernel::Type> source = lower_type(conversion->operands[0].type);
        if (!source || !source->is_integer()) {
            return fail("a conversion from '" + vir::describe(conversion->operands[0].type) +
                            "' has no core representation",
                        location);
        }
        auto operand = lower(conversion->operands[0]);
        if (!operand)
            return operand;
        return kernel::Term::primitive(kernel::PrimOp::Convert, type->integer_type(), {std::move(*operand)});
    }
    if (const auto* branch = std::get_if<vir::Conditional>(&expr.node)) {
        if (branch->operands.size() != 3 || !type || !type->is_integer() || !branch->operands[0].type.is_boolean() ||
            !(branch->operands[1].type == expr.type) || !(branch->operands[2].type == expr.type)) {
            return fail("conditional requires a comparison and equal-typed integer returns", location);
        }
        std::vector<kernel::Term> operands;
        for (const auto& operand : branch->operands) {
            auto value = lower(operand);
            if (!value)
                return value;
            operands.push_back(std::move(*value));
        }
        return kernel::Term::primitive(kernel::PrimOp::Select, type->integer_type(), std::move(operands));
    }

    // A bound states an obligation about the index; it does not change the
    // value the body denotes. The obligation itself is emitted where the
    // path is walked, so lowering here is lowering the body.
    if (const auto* bounded = std::get_if<vir::ElementBound>(&expr.node)) {
        if (bounded->operands.size() != 2 || bounded->extent.size() != 1) {
            return fail("malformed element bound", location);
        }
        return lower(bounded->operands[1]);
    }

    // A read whose local may not have been assigned denotes the value read.
    // What it owes, that the local was assigned, is emitted where the read is
    // evaluated, as every definedness condition is.
    if (const auto* checked = std::get_if<vir::InitializedRead>(&expr.node)) {
        if (checked->operands.size() != 2) {
            return fail("malformed read of a local that may not have been assigned", location);
        }
        return lower(checked->operands[1]);
    }

    if (std::holds_alternative<vir::Loop>(expr.node) || std::holds_alternative<vir::Iterate>(expr.node)) {
        return fail("a loop has no total core term: what it computes is established by partial-correctness "
                    "obligations, never unfolded",
                    location);
    }

    if (std::holds_alternative<vir::PathContradiction>(expr.node)) {
        return fail("a path claimed not to occur has no value: the claim is an obligation of its own, never a "
                    "term",
                    location);
    }

    if (std::holds_alternative<vir::CaseSplit>(expr.node)) {
        return fail("a case split has no value: each of its arms is a path of its own, walked as one", location);
    }

    if (std::holds_alternative<vir::ExceptionalExit>(expr.node)) {
        return fail("a path that ends by throwing has no value, so a body that throws is verified path by path and "
                    "never unfolded as a definition",
                    location);
    }

    if (std::holds_alternative<vir::ExceptionalEdge>(expr.node)) {
        return fail("a statement that may end by an exception has two continuations and no value, so a body holding "
                    "one is verified path by path and never unfolded as a definition",
                    location);
    }

    if (std::holds_alternative<vir::UnsafeRegion>(expr.node)) {
        return fail("an unsafe block has no core term: what it does is not modeled, so a body crossing one is "
                    "verified path by path and never unfolded",
                    location);
    }

    // A postcondition's entry values are stated before it is lowered, each as
    // a read of the parameters' entry values (entry_values.cpp). One reaching
    // here stands where no entry state is in scope.
    if (std::holds_alternative<vir::EntryValue>(expr.node)) {
        return fail("'old(...)' denotes an entry value only in a function postcondition (SPEC.md 11.4)", location);
    }

    return fail("this expression has no core representation", location);
}

} // namespace cppl::obligations
