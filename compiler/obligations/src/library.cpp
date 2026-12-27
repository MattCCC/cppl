#include "library.hpp"

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"
#include "exact_counts.hpp"
#include "lowering.hpp"
#include "numeric_library.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <initializer_list>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

namespace {

using Op = source::LibraryOperation;

// The one observation a modeled sequence's value has, its length, and the
// unsigned type it is stated at (RFC 0020 §2). Anything else is not a
// sequence's value, and a summary is never stated over it.
std::optional<kernel::IntType> length_type(const kernel::Type& type) {
    const auto* value = std::get_if<kernel::ValueType>(&type.node);
    if (value == nullptr || value->projections.size() != 1 || !value->projections.front().is_integer()) {
        return std::nullopt;
    }
    const kernel::IntType integer = value->projections.front().integer_type();
    if (integer.signedness != kernel::Signedness::Unsigned) {
        return std::nullopt;
    }
    return integer;
}

// The statements of one summary, over `binders` variables: the parameters in
// order, then, for a postcondition, the result.
class SummaryTerms {
  public:
    SummaryTerms(const std::vector<kernel::Type>& parameters, std::size_t binders)
        : parameters_(parameters),
          binders_(binders) {}

    [[nodiscard]] kernel::Term variable(std::size_t position) const {
        return kernel::Term::variable(kernel::parameter_reference(binders_, position));
    }

    // The length of the sequence at `position`, whose type is `domain`.
    [[nodiscard]] kernel::Term length(std::size_t position, const kernel::Type& domain) const {
        return kernel::Term::project(domain, 0, variable(position));
    }

    [[nodiscard]] kernel::Term length(std::size_t position) const {
        return length(position, parameters_[position]);
    }

    [[nodiscard]] static kernel::Proposition compare(kernel::PrimOp op, const kernel::IntType& type, kernel::Term lhs,
                                                     kernel::Term rhs) {
        return kernel::predicate(kernel::Term::primitive(op, type, {std::move(lhs), std::move(rhs)}), true);
    }

  private:
    const std::vector<kernel::Type>& parameters_;
    std::size_t binders_;
};

kernel::Proposition both(kernel::Proposition left, kernel::Proposition right) {
    return kernel::Proposition::conjunction(std::move(left), std::move(right));
}

// [numeric.ops.gcd], STDOBL-043. Starting with |a| and |b|, each
// additional operand must be the next remainder. Each step preserves
// the common divisors. The last pair must be (g, 0), including (0, 0).
bool gcd_summary(LibrarySummary& summary) {
    using kernel::PrimOp;
    using kernel::Term;
    const auto count = summary.parameters.size();
    if (count < 2 || summary.library.projection != 0 || !summary.result.is_integer() ||
        !std::ranges::all_of(summary.parameters, [&](const auto& type) { return type == summary.result; }))
        return false;
    const auto type = summary.result.integer_type();
    if (!kernel::is_machine(type) || type.width < 8 || type.width > 64 || count > 2u * type.width + 2u)
        return false;
    const SummaryTerms pre(summary.parameters, count);
    const SummaryTerms post(summary.parameters, count + 1);
    const auto zero = Term::literal(type, 0);
    const auto magnitude = [&](const SummaryTerms& scope, std::size_t position) {
        auto value = scope.variable(position);
        if (position >= 2 || type.signedness == kernel::Signedness::Unsigned)
            return value;
        auto negative = Term::primitive(PrimOp::Less, type, {value, zero});
        auto negated = Term::primitive(PrimOp::SubWrap, type, {zero, value});
        return Term::primitive(PrimOp::Select, type, {std::move(negative), std::move(negated), value});
    };
    if (type.signedness == kernel::Signedness::Signed) {
        const auto least = Term::literal(type, kernel::minimum_value(type));
        for (std::size_t input = 0; input < 2; ++input)
            summary.preconditions.push_back(SummaryTerms::compare(PrimOp::Less, type, least, pre.variable(input)));
    }
    for (std::size_t step = 2; step < count; ++step) {
        const auto divisor = magnitude(pre, step - 1);
        summary.preconditions.push_back(SummaryTerms::compare(PrimOp::Less, type, zero, divisor));
        // Keep the term total even when the previous obligation fails.
        auto positive = Term::primitive(PrimOp::Less, type, {zero, divisor});
        auto safe = Term::primitive(PrimOp::Select, type, {std::move(positive), divisor, Term::literal(type, 1)});
        auto remainder = Term::primitive(PrimOp::Remainder, type, {magnitude(pre, step - 2), std::move(safe)});
        summary.preconditions.push_back(
            SummaryTerms::compare(PrimOp::Equal, type, pre.variable(step), std::move(remainder)));
    }
    summary.preconditions.push_back(SummaryTerms::compare(PrimOp::Equal, type, pre.variable(count - 1), zero));
    summary.postcondition =
        SummaryTerms::compare(PrimOp::Equal, type, post.variable(count), magnitude(post, count - 2));
    return true;
}

// A case-analysis value's signature: projection 0 is its state, each later
// one a payload (SPEC.md Annex J.3-J.5). The state a value holding payload
// `projection` is in, at the state observation's type, when the model has
// that payload: an optional's or an expected's value is state 1, an
// expected's error state 0, a variant's alternative `i` state `i`.
struct SumState {
    kernel::IntType tag;
    kernel::Wide state = 0;
    kernel::Type payload;
};

std::optional<SumState> sum_state(source::RepresentationKind kind, const kernel::Type& type, std::uint32_t projection) {
    const auto* value = std::get_if<kernel::ValueType>(&type.node);
    if (value == nullptr || projection == 0 || projection >= value->projections.size() ||
        !value->projections.front().is_integer()) {
        return std::nullopt;
    }
    const std::size_t count = value->projections.size();
    SumState found{value->projections.front().integer_type(), 0, value->projections[projection]};
    switch (kind) {
        case source::RepresentationKind::Optional:
            if (count != 2) {
                return std::nullopt;
            }
            found.state = 1;
            return found;
        case source::RepresentationKind::Expected:
            if (count != 3) {
                return std::nullopt;
            }
            found.state = projection == 1 ? 1 : 0;
            return found;
        case source::RepresentationKind::Variant:
            found.state = static_cast<kernel::Wide>(projection) - 1;
            return found;
        default:
            return std::nullopt;
    }
}

// The state a value of `type`, `value`, is in where it holds payload
// `projection`: what reading that payload owes (TRUST.md TCB-LIB-012).
kernel::Proposition held_state(const SumState& held, const kernel::Type& type, kernel::Term value) {
    return SummaryTerms::compare(kernel::PrimOp::Equal, held.tag, kernel::Term::project(type, 0, std::move(value)),
                                 kernel::Term::literal(held.tag, held.state));
}

// A payload's scalar leaves, each with the projections that reach it: the
// payload itself where it is an integer or a floating-point number, and every
// one a value payload is made of at any depth. The empty value of
// `std::expected<void, E>` has none. False where some member is neither.
struct PayloadLeaf {
    std::vector<std::uint32_t> path;
    kernel::Type type;
};

// The value of `std::expected<void, E>`, which holds nothing to state.
bool empty_value(const kernel::Type& type) {
    const auto* value = std::get_if<kernel::ValueType>(&type.node);
    return value != nullptr && value->identity == "unit" && value->projections.empty();
}

constexpr std::size_t kMaxPayloadDepth = 16;

bool payload_leaves(const kernel::Type& type, std::vector<std::uint32_t>& path, std::vector<PayloadLeaf>& leaves) {
    if (type.is_integer() || type.is_float()) {
        leaves.push_back(PayloadLeaf{path, type});
        return true;
    }
    if (empty_value(type)) {
        return true;
    }
    const auto* value = std::get_if<kernel::ValueType>(&type.node);
    if (value == nullptr || value->projections.empty() || path.size() >= kMaxPayloadDepth) {
        return false;
    }
    for (std::uint32_t position = 0; position < value->projections.size(); ++position) {
        path.push_back(position);
        const bool modeled = payload_leaves(value->projections[position], path, leaves);
        path.pop_back();
        if (!modeled) {
            return false;
        }
    }
    return true;
}

// `term`, a value of `type`, projected along `path`.
kernel::Term leaf_of(const kernel::Type& type, kernel::Term term, const std::vector<std::uint32_t>& path) {
    const kernel::Type* domain = &type;
    for (const std::uint32_t position : path) {
        term = kernel::Term::project(*domain, position, std::move(term));
        domain = &std::get<kernel::ValueType>(domain->node).projections[position];
    }
    return term;
}

// Two values of the payload type `type` agree on every scalar leaf. The core
// builds no struct value from its members, so a payload read, or one a
// construction stores, is stated member by member: what holds of the payload
// itself holds of each of its members (TRUST.md TCB-LIB-012, TCB-LIB-014).
// Nothing where the payload has a member the core states no equality of.
std::optional<kernel::Proposition> same_payload(const kernel::Type& type, const kernel::Term& lhs,
                                                const kernel::Term& rhs) {
    std::vector<std::uint32_t> path;
    std::vector<PayloadLeaf> leaves;
    if (!payload_leaves(type, path, leaves)) {
        return std::nullopt;
    }
    std::optional<kernel::Proposition> agreed;
    for (const PayloadLeaf& leaf : leaves) {
        kernel::Term left = leaf_of(type, lhs, leaf.path);
        kernel::Term right = leaf_of(type, rhs, leaf.path);
        // A floating-point payload is the value it is, not one that compares
        // equal to it: a NaN is kept, and a zero keeps its sign.
        kernel::Proposition equal = leaf.type.is_integer()
                                        ? SummaryTerms::compare(kernel::PrimOp::Equal, leaf.type.integer_type(),
                                                                std::move(left), std::move(right))
                                        : kernel::Proposition::equality(leaf.type, std::move(left), std::move(right));
        agreed = agreed ? both(std::move(*agreed), std::move(equal)) : std::move(equal);
    }
    if (!agreed.has_value()) {
        return kernel::predicate(kernel::Term::literal(kernel::kBoolean, 1), true);
    }
    return agreed;
}

// The state observation of `value`, of the case-analysis type `type`, compared
// with the state a payload is held in, as a term.
kernel::Term holds(const SumState& held, const kernel::Type& type, kernel::Term value) {
    return kernel::Term::primitive(
        kernel::PrimOp::Equal, held.tag,
        {kernel::Term::project(type, 0, std::move(value)), kernel::Term::literal(held.tag, held.state)});
}

// The most payloads two values compared with each other may hold: each is a
// case of the comparison's summary.
constexpr std::size_t kMaxCompared = 8;
constexpr std::size_t kMaxComparisonNodes = 256;

// SPEC: STDMODEL-003 to STDMODEL-005. Copying a floating payload
// preserves its representation. Comparing it uses C++ floating equality,
// including unordered NaNs and the two representations of zero.
bool comparable_scalar(const kernel::Type& type) {
    return type.is_integer() || type.is_float();
}

kernel::Term payload_equal(const kernel::Type& type, kernel::Term left, kernel::Term right) {
    if (type.is_float())
        return kernel::Term::float_primitive(kernel::FloatOp::FEq, type, {std::move(left), std::move(right)});
    return kernel::Term::primitive(kernel::PrimOp::Equal, type.integer_type(), {std::move(left), std::move(right)});
}

// Compare a library product component by component. At a sum, compare
// discriminators first, then select only the active payload. Inactive
// projections never contribute to equality, including at a nested sum.
std::optional<kernel::Term> composite_equal(const vir::Type& shape, const kernel::Type& type, const kernel::Term& lhs,
                                            const kernel::Term& rhs, std::size_t& remaining, unsigned depth = 0) {
    if (depth > kMaxPayloadDepth || remaining == 0)
        return std::nullopt;
    --remaining;
    if (comparable_scalar(type))
        return payload_equal(type, lhs, rhs);
    auto yes = kernel::Term::literal(kernel::kBoolean, 1);
    const auto no = kernel::Term::literal(kernel::kBoolean, 0);
    if (empty_value(type))
        return yes;
    const auto* core = std::get_if<kernel::ValueType>(&type.node);
    const auto* components = std::get_if<vir::ValueType>(&shape.node);
    const auto kind = shape.representation.kind;
    const bool sum = source::is_sum(kind);
    if (!core || !components || components->projections.size() != core->projections.size() ||
        (!sum && !source::is_product(kind) && kind != source::RepresentationKind::StdArray) ||
        (sum && (core->projections.size() < 2 || core->projections.size() > kMaxCompared + 1)))
        return std::nullopt;
    const auto select = [](kernel::Term condition, kernel::Term then, kernel::Term other) {
        return kernel::Term::primitive(kernel::PrimOp::Select, kernel::kBoolean,
                                       {std::move(condition), std::move(then), std::move(other)});
    };
    auto answer = std::move(yes);
    for (std::uint32_t slot = sum ? 1U : 0U; slot < core->projections.size(); ++slot) {
        auto same = composite_equal(components->projections[slot], core->projections[slot],
                                    kernel::Term::project(type, slot, lhs), kernel::Term::project(type, slot, rhs),
                                    remaining, depth + 1);
        if (!same)
            return std::nullopt;
        if (sum) {
            const auto state = sum_state(kind, type, slot);
            if (!state)
                return std::nullopt;
            answer = select(holds(*state, type, lhs), std::move(*same), std::move(answer));
        } else {
            answer = select(std::move(*same), std::move(answer), no);
        }
    }
    if (sum) {
        const auto tags = payload_equal(core->projections.front(), kernel::Term::project(type, 0, lhs),
                                        kernel::Term::project(type, 0, rhs));
        answer = select(tags, std::move(answer), no);
    }
    return answer;
}

// The case expansion for integer and empty payloads. Floating and nested
// payloads use the same conditional value term as a contract expression.
std::optional<std::vector<std::pair<std::uint32_t, SumState>>> compared_payloads(source::RepresentationKind kind,
                                                                                 const kernel::Type& type) {
    const auto* value = std::get_if<kernel::ValueType>(&type.node);
    if (value == nullptr || value->projections.size() < 2 || value->projections.size() > kMaxCompared + 1) {
        return std::nullopt;
    }
    std::vector<std::pair<std::uint32_t, SumState>> payloads;
    for (std::uint32_t projection = 1; projection < value->projections.size(); ++projection) {
        std::optional<SumState> held = sum_state(kind, type, projection);
        if (!held.has_value() || (!held->payload.is_integer() && !empty_value(held->payload))) {
            return std::nullopt;
        }
        payloads.emplace_back(projection, std::move(*held));
    }
    return payloads;
}

// Two values of the case-analysis type `type` compared with `==`: equal where
// both hold one payload and its values are equal, or where both hold none, and
// unequal otherwise (C++ [optional.relops], [variant.relops],
// [expected.object.eq]). One case for each payload and answer, where
// `answers(a)` states that the comparison's value is `a`.
template <class Answers>
kernel::Proposition compared(const std::vector<std::pair<std::uint32_t, SumState>>& payloads, const kernel::Type& type,
                             const kernel::Term& lhs, const kernel::Term& rhs, const Answers& answers) {
    const kernel::IntType tag = payloads.front().second.tag;
    const kernel::Term alike = kernel::Term::primitive(
        kernel::PrimOp::Equal, tag, {kernel::Term::project(type, 0, lhs), kernel::Term::project(type, 0, rhs)});
    kernel::Proposition cases = both(kernel::predicate(alike, false), answers(false));
    kernel::Proposition neither = kernel::predicate(alike, true);
    for (const auto& [projection, held] : payloads) {
        const kernel::Proposition holding = both(held_state(held, type, lhs), held_state(held, type, rhs));
        neither = both(std::move(neither), kernel::predicate(holds(held, type, lhs), false));
        if (empty_value(held.payload)) {
            cases = kernel::Proposition::disjunction(both(holding, answers(true)), std::move(cases));
            continue;
        }
        const kernel::Term equal = payload_equal(held.payload, kernel::Term::project(type, projection, lhs),
                                                 kernel::Term::project(type, projection, rhs));
        cases = kernel::Proposition::disjunction(
            both(holding, both(kernel::predicate(equal, true), answers(true))),
            kernel::Proposition::disjunction(both(holding, both(kernel::predicate(equal, false), answers(false))),
                                             std::move(cases)));
    }
    return kernel::Proposition::disjunction(std::move(cases), both(std::move(neither), answers(true)));
}

// Whether a summary is of values of one integer type, its result's.
bool one_integer_type(const LibrarySummary& summary) {
    return summary.result.is_integer() && std::ranges::all_of(summary.parameters, [&](const kernel::Type& parameter) {
               return parameter == summary.result;
           });
}

// The result is one of `count` values, and none is below the least or above
// the greatest of them: one case for each value, the disjunction of them all.
std::optional<kernel::Proposition> selected(const SummaryTerms& terms, std::size_t count, const kernel::IntType& type,
                                            bool least) {
    const kernel::PrimOp bounds = least ? kernel::PrimOp::LessEqual : kernel::PrimOp::GreaterEqual;
    std::optional<kernel::Proposition> cases;
    for (std::size_t chosen = count; chosen-- > 0;) {
        kernel::Proposition holds =
            SummaryTerms::compare(kernel::PrimOp::Equal, type, terms.variable(count), terms.variable(chosen));
        for (std::size_t other = 0; other < count; ++other) {
            if (other != chosen) {
                holds = both(std::move(holds),
                             SummaryTerms::compare(bounds, type, terms.variable(count), terms.variable(other)));
            }
        }
        cases = cases ? kernel::Proposition::disjunction(std::move(holds), std::move(*cases)) : std::move(holds);
    }
    return cases;
}

// `middle` is half the sum of `from` and `to`, rounded towards `from`, in the
// case where `from` is not above `to`, or else the case where it is above it.
// The bounds are stated at the type itself, and the exact half over the
// integers, where the sum cannot overflow.
kernel::Proposition halfway(const kernel::IntType& type, const kernel::Term& from, const kernel::Term& to,
                            const kernel::Term& middle, bool ascending) {
    const kernel::IntType exact = kernel::kMathInteger;
    const auto sum = [&exact](kernel::Term lhs, kernel::Term rhs) {
        return kernel::Term::primitive(kernel::PrimOp::AddWrap, exact, {std::move(lhs), std::move(rhs)});
    };
    const auto at_most = [](const kernel::IntType& at, kernel::Term lhs, kernel::Term rhs) {
        return SummaryTerms::compare(kernel::PrimOp::LessEqual, at, std::move(lhs), std::move(rhs));
    };
    const kernel::Term whole = sum(exact_counts::value(type, from), exact_counts::value(type, to));
    const kernel::Term twice = sum(exact_counts::value(type, middle), exact_counts::value(type, middle));
    const kernel::Term one = kernel::Term::literal(exact, 1);
    if (ascending) {
        return both(at_most(type, from, to),
                    both(both(at_most(type, from, middle), at_most(type, middle, to)),
                         both(at_most(exact, twice, whole), at_most(exact, whole, sum(twice, one)))));
    }
    return both(SummaryTerms::compare(kernel::PrimOp::Less, type, to, from),
                both(both(at_most(type, to, middle), at_most(type, middle, from)),
                     both(at_most(exact, whole, twice), at_most(exact, twice, sum(whole, one)))));
}

} // namespace

std::optional<kernel::Proposition> payload_state(source::RepresentationKind kind, const kernel::Type& type,
                                                 std::uint32_t projection, kernel::Term value) {
    const std::optional<SumState> held = sum_state(kind, type, projection);
    if (!held.has_value()) {
        return std::nullopt;
    }
    return held_state(*held, type, std::move(value));
}

std::optional<kernel::Term> fallback_guard(const source::LibraryCall& library, const kernel::Type& subject,
                                           const kernel::Type& result, const kernel::Term& object) {
    const auto state = sum_state(library.container, subject, library.projection);
    if (library.operation != Op::ValueOr || !state || !result.is_float() || state->payload != result)
        return std::nullopt;
    return holds(*state, subject, object);
}

std::optional<kernel::Term> specified_value(const source::LibraryCall& library, const vir::Type& subject,
                                            const std::vector<kernel::Type>& parameters,
                                            const std::vector<kernel::Term>& arguments) {
    if (parameters.size() != 2 || arguments.size() != 2) {
        return std::nullopt;
    }
    const kernel::Type& type = parameters.front();
    const auto choose = [](const kernel::IntType& of, kernel::Term condition, kernel::Term then, kernel::Term other) {
        return kernel::Term::primitive(kernel::PrimOp::Select, of,
                                       {std::move(condition), std::move(then), std::move(other)});
    };
    if (library.operation == Op::SameValue) {
        if (!source::is_sum(library.container) || subject.representation.kind != library.container ||
            parameters[0] != parameters[1]) {
            return std::nullopt;
        }
        std::size_t remaining = kMaxComparisonNodes;
        return composite_equal(subject, type, arguments[0], arguments[1], remaining);
    }
    const std::optional<SumState> held = sum_state(library.container, type, library.projection);
    if (!held.has_value() || !comparable_scalar(held->payload) || !(parameters[1] == held->payload)) {
        return std::nullopt;
    }
    kernel::Term kept = kernel::Term::project(type, library.projection, arguments[0]);
    if (library.operation == Op::ValueOr && held->payload.is_integer()) {
        return choose(held->payload.integer_type(), holds(*held, type, arguments[0]), std::move(kept), arguments[1]);
    }
    if (library.operation == Op::HoldsValue) {
        return choose(kernel::kBoolean, holds(*held, type, arguments[0]),
                      payload_equal(held->payload, std::move(kept), arguments[1]),
                      kernel::Term::literal(kernel::kBoolean, 0));
    }
    return std::nullopt;
}

std::expected<LibrarySummary, Failure> library_summary(const vir::Call& call, const vir::Expr& site) {
    const source::SourceLocation& location = site.provenance.range.begin;
    const auto refuse = [&](const std::string& reason) {
        return std::unexpected(
            Failure{"the library operation '" + call.callee_name + "' is not modeled: " + reason, location, {}});
    };
    if (!call.library.has_value()) {
        return refuse("it is not a library call");
    }
    LibrarySummary summary;
    summary.symbol = call.callee.usr;
    summary.name = call.callee_name;
    summary.library = *call.library;
    for (const vir::Expr& argument : call.arguments) {
        const std::optional<kernel::Type> type = core_type(argument.type);
        if (!type.has_value()) {
            return refuse("an argument has a type the formal core does not represent");
        }
        summary.parameters.push_back(*type);
    }
    const std::optional<kernel::Type> result = core_type(site.type);
    if (!result.has_value()) {
        return refuse("its result has a type the formal core does not represent");
    }
    summary.result = *result;

    const std::size_t count = summary.parameters.size();
    const SummaryTerms pre(summary.parameters, count);
    const SummaryTerms post(summary.parameters, count + 1);
    // Every sequence a summary mentions is stated at one length type, the one
    // the first sequence argument's value has.
    const auto sequences = [&](std::initializer_list<std::size_t> positions) -> std::optional<kernel::IntType> {
        std::optional<kernel::IntType> shared;
        for (const std::size_t position : positions) {
            if (position >= count) {
                return std::nullopt;
            }
            const std::optional<kernel::IntType> type = length_type(summary.parameters[position]);
            if (!type.has_value() || (shared.has_value() && !(*shared == *type))) {
                return std::nullopt;
            }
            shared = type;
        }
        return shared;
    };
    const auto same = [&](std::size_t lhs, std::size_t rhs) {
        return lhs < count && rhs < count && summary.parameters[lhs] == summary.parameters[rhs];
    };
    // The result's length, stated with the result's own type as its domain.
    const auto result_length = [&]() {
        return kernel::Term::project(summary.result, 0, post.variable(count));
    };

    // Float comparisons and nested values are evaluated as a single
    // Boolean selection, just as in a contract. This lets substitution of
    // an exact payload datum decide FEq without equating FEq with datum
    // equality, or branching over the contents of inactive alternatives.
    const auto compare_values = [&]() {
        auto equal = specified_value(*call.library, call.arguments.front().type, summary.parameters,
                                     {post.variable(0), post.variable(1)});
        if (!equal)
            return false;
        summary.postcondition =
            SummaryTerms::compare(kernel::PrimOp::Equal, kernel::kBoolean, post.variable(count), std::move(*equal));
        return true;
    };
    if (is_numeric_summary(*call.library, summary)) {
        if (const std::optional<std::string> refused = numeric_summary(summary)) {
            return refuse(*refused);
        }
        return summary;
    }
    switch (call.library->operation) {
        // Stated above.
        case Op::IsNan:
        case Op::IsInf:
        case Op::IsFinite:
        case Op::Magnitude:
            return refuse("it is no numeric function");
        case Op::Transfer: {
            // [utility.exchange] and [utility.swap]. Argument 2 holds
            // the first entry value. A swap also retains the second
            // entry value at 3. Only written positions change versions.
            const auto model = call.library->container;
            const bool swap = model == source::RepresentationKind::Swap;
            if ((!swap && model != source::RepresentationKind::Exchange) || call.library->projection != 0 ||
                count != (swap ? 4u : 3u) || !same(0, 1) || !same(0, 2) || !summary.parameters[0].is_integer() ||
                !kernel::is_machine(summary.parameters[0].integer_type()) || call.effects.size() != (swap ? 2u : 1u) ||
                call.effects[0].argument != 0 ||
                (swap ? (!same(0, 3) || call.effects[1].argument != 1 || !site.type.is_void())
                      : summary.result != summary.parameters[0]))
                return refuse("scalar transfer requires matching entry values and writable places");
            // The retained values are ordinary proof operands. Require
            // their equality with the actuals before either write, even
            // when reusing the summary at another call site.
            for (std::size_t index = 0; index < call.effects.size(); ++index) {
                summary.preconditions.push_back(SummaryTerms::compare(kernel::PrimOp::Equal,
                                                                      summary.parameters[0].integer_type(),
                                                                      pre.variable(index), pre.variable(index + 2)));
            }
            const auto same_value = [&](std::size_t lhs, std::size_t rhs) {
                return SummaryTerms::compare(kernel::PrimOp::Equal, summary.parameters[0].integer_type(),
                                             post.variable(lhs), post.variable(rhs));
            };
            summary.postcondition = both(same_value(0, swap ? 3 : 1), same_value(swap ? 1 : count, 2));
            break;
        }
        case Op::ComputeValue: {
            if (call.library->container == source::RepresentationKind::Gcd) {
                if (!gcd_summary(summary))
                    return refuse("std::gcd requires a remainder trace at one machine integer type");
                break;
            }
            std::vector<kernel::Term> arguments;
            arguments.reserve(count);
            for (std::size_t index = 0; index < count; ++index) {
                arguments.push_back(post.variable(index));
            }
            auto computed = computed_value(*call.library, summary.parameters, arguments, summary.result);
            if (!computed || !summary.result.is_integer()) {
                return refuse("the argument or result types do not match the library function");
            }
            if (call.library->container == source::RepresentationKind::BitCeil) {
                const auto bits = summary.result.integer_type();
                const auto greatest = kernel::Term::literal(bits, kernel::Wide{1} << (bits.width - 1));
                summary.preconditions.push_back(
                    SummaryTerms::compare(kernel::PrimOp::LessEqual, bits, pre.variable(0), greatest));
            }
            summary.postcondition = SummaryTerms::compare(kernel::PrimOp::Equal, summary.result.integer_type(),
                                                          post.variable(count), std::move(*computed));
            break;
        }
        // A sequence of a stated length: default (0), a list (its element
        // count), a count constructor, a string literal (its length up to the
        // first null character).
        case Op::Construct: {
            const std::optional<kernel::IntType> length = length_type(summary.result);
            if (count != 1 || !length.has_value() || !summary.parameters[0].is_integer() ||
                !(summary.parameters[0].integer_type() == *length)) {
                return refuse("a construction states one length of the sequence's size type");
            }
            summary.postcondition =
                SummaryTerms::compare(kernel::PrimOp::Equal, *length, result_length(), post.variable(0));
            break;
        }
        // A copy has the source's length.
        case Op::Copy: {
            const std::optional<kernel::IntType> length = sequences({0});
            if (count != 1 || !length.has_value() || !(summary.result == summary.parameters[0])) {
                return refuse("a copy takes one sequence of its own type");
            }
            summary.postcondition =
                SummaryTerms::compare(kernel::PrimOp::Equal, *length, result_length(), post.length(0));
            break;
        }
        // A move takes the source's storage and length; the source, written,
        // is left in a valid but unspecified state, of which nothing is stated.
        case Op::Move: {
            const std::optional<kernel::IntType> length = sequences({0, 1});
            if (count != 2 || !length.has_value() || !same(0, 1) || !(summary.result == summary.parameters[0])) {
                return refuse("a move takes the sequence moved from, as written and as it was");
            }
            summary.postcondition =
                SummaryTerms::compare(kernel::PrimOp::Equal, *length, result_length(), post.length(1));
            break;
        }
        // A span of a whole sequence views every element it has.
        case Op::ViewOf: {
            const std::optional<kernel::IntType> length = sequences({0});
            const std::optional<kernel::IntType> viewed = length_type(summary.result);
            if (count != 1 || !length.has_value() || !viewed.has_value() || !(*viewed == *length)) {
                return refuse("a span is formed over one sequence of its size type");
            }
            summary.postcondition =
                SummaryTerms::compare(kernel::PrimOp::Equal, *length, result_length(), post.length(0));
            break;
        }
        // STDMODEL-013. The grant for forming the range is checked
        // separately. The subtraction is exact under this precondition.
        case Op::PrefixView:
        case Op::SuffixView: {
            const auto length = sequences({0});
            const bool prefix = call.library->operation == Op::PrefixView;
            const auto family = call.library->container;
            if (count != 2 || !length || !summary.parameters[1].is_integer() ||
                summary.parameters[1].integer_type() != *length || summary.result != summary.parameters[0] ||
                (family != source::RepresentationKind::Span &&
                 (prefix || family != source::RepresentationKind::StringView)) ||
                call.arguments[0].type.representation.kind != family || site.type.representation.kind != family)
                return refuse("a subrange needs one view and an offset of its size type");
            summary.preconditions.push_back(
                SummaryTerms::compare(kernel::PrimOp::LessEqual, *length, pre.variable(1), pre.length(0)));
            auto size =
                prefix ? post.variable(1)
                       : kernel::Term::primitive(kernel::PrimOp::SubWrap, *length, {post.length(0), post.variable(1)});
            summary.postcondition =
                SummaryTerms::compare(kernel::PrimOp::Equal, *length, result_length(), std::move(size));
            break;
        }
        // A data pointer states nothing of its own: what it permits is a
        // capability over the sequence's length, owed where it is passed.
        case Op::DataOf: {
            if (count != 1 || !sequences({0}).has_value()) {
                return refuse("a data pointer is taken of one sequence");
            }
            break;
        }
        // One more element. A successful push never wraps the length: it stays
        // below `max_size()`, which is below the largest `size_type`, and
        // exceeding it throws, which is no normal return.
        case Op::PushBack: {
            const std::optional<kernel::IntType> length = sequences({0, 1});
            if (count != 2 || !length.has_value() || !same(0, 1)) {
                return refuse("a push states the sequence as written and as it was");
            }
            summary.postcondition = both(
                SummaryTerms::compare(kernel::PrimOp::Equal, *length, post.length(0),
                                      kernel::Term::primitive(kernel::PrimOp::AddWrap, *length,
                                                              {post.length(1), kernel::Term::literal(*length, 1)})),
                SummaryTerms::compare(kernel::PrimOp::Less, *length, post.length(1), post.length(0)));
            break;
        }
        // One fewer, of a sequence that is not empty: the precondition is owed
        // like any callee's.
        case Op::PopBack: {
            const std::optional<kernel::IntType> length = sequences({0, 1});
            if (count != 2 || !length.has_value() || !same(0, 1)) {
                return refuse("a pop states the sequence as written and as it was");
            }
            summary.preconditions.push_back(SummaryTerms::compare(kernel::PrimOp::NotEqual, *length, pre.length(1),
                                                                  kernel::Term::literal(*length, 0)));
            summary.postcondition = both(
                SummaryTerms::compare(kernel::PrimOp::Equal, *length, post.length(0),
                                      kernel::Term::primitive(kernel::PrimOp::SubWrap, *length,
                                                              {post.length(1), kernel::Term::literal(*length, 1)})),
                SummaryTerms::compare(kernel::PrimOp::Less, *length, post.length(0), post.length(1)));
            break;
        }
        case Op::Clear: {
            const std::optional<kernel::IntType> length = sequences({0, 1});
            if (count != 2 || !length.has_value() || !same(0, 1)) {
                return refuse("a clear states the sequence as written and as it was");
            }
            summary.postcondition = SummaryTerms::compare(kernel::PrimOp::Equal, *length, post.length(0),
                                                          kernel::Term::literal(*length, 0));
            break;
        }
        // The same length; the storage may have been replaced, which the
        // caller's generation already records.
        case Op::Reserve: {
            const std::optional<kernel::IntType> length = sequences({0, 1});
            if (count != 3 || !length.has_value() || !same(0, 1) || !summary.parameters[2].is_integer() ||
                !(summary.parameters[2].integer_type() == *length)) {
                return refuse("a reserve states the sequence as written and as it was, and a count");
            }
            summary.postcondition =
                SummaryTerms::compare(kernel::PrimOp::Equal, *length, post.length(0), post.length(1));
            break;
        }
        // Another string's characters after its own. The sum does not wrap for
        // the same reason a push does not, so both lengths are below it.
        case Op::Append: {
            const std::optional<kernel::IntType> length = sequences({0, 1, 2});
            if (count != 3 || !length.has_value() || !same(0, 1) || !same(1, 2)) {
                return refuse("an append states the string as written and as it was, and the string appended");
            }
            summary.postcondition =
                both(SummaryTerms::compare(
                         kernel::PrimOp::Equal, *length, post.length(0),
                         kernel::Term::primitive(kernel::PrimOp::AddWrap, *length, {post.length(1), post.length(2)})),
                     both(SummaryTerms::compare(kernel::PrimOp::LessEqual, *length, post.length(1), post.length(0)),
                          SummaryTerms::compare(kernel::PrimOp::LessEqual, *length, post.length(2), post.length(0))));
            break;
        }
        case Op::Assign: {
            const std::optional<kernel::IntType> length = sequences({0, 1, 2});
            if (count != 3 || !length.has_value() || !same(0, 1) || !same(1, 2)) {
                return refuse("an assignment states the sequence as written and as it was, and its source");
            }
            summary.postcondition =
                SummaryTerms::compare(kernel::PrimOp::Equal, *length, post.length(0), post.length(2));
            break;
        }
        // The source's storage and length; the source is then unspecified.
        case Op::MoveAssign: {
            const std::optional<kernel::IntType> length = sequences({0, 1, 2, 3});
            if (count != 4 || !length.has_value() || !same(0, 1) || !same(1, 2) || !same(2, 3)) {
                return refuse("a move assignment states both sequences as written and as they were");
            }
            summary.postcondition =
                SummaryTerms::compare(kernel::PrimOp::Equal, *length, post.length(0), post.length(3));
            break;
        }
        // A payload, of a value in its state: `*o`, `o.value()`, `e.error()`,
        // `std::get<i>(v)`. The state is owed like any precondition, which
        // also rules out the exception `value()` and `get` throw without it
        // and the undefined behavior of `*o` (SPEC.md STDMODEL-003 to 005).
        case Op::Get: {
            const std::uint32_t projection = call.library->projection;
            const std::optional<SumState> held =
                count == 1 ? sum_state(call.library->container, summary.parameters[0], projection) : std::nullopt;
            std::optional<kernel::Proposition> read;
            if (held.has_value() && summary.result == held->payload) {
                read = same_payload(held->payload, post.variable(count),
                                    kernel::Term::project(summary.parameters[0], projection, post.variable(0)));
            }
            if (!held.has_value() || !read.has_value()) {
                return refuse(
                    "a payload is read of one value, and only a payload of scalars, or of values made of them, is "
                    "modeled");
            }
            summary.preconditions.push_back(held_state(*held, summary.parameters[0], pre.variable(0)));
            summary.postcondition = std::move(*read);
            break;
        }
        // A value holding one payload, in that payload's state: construction
        // from a payload, assignment of one, `emplace`. A call that throws
        // never returns to the path the postcondition is supposed on.
        case Op::Emplace: {
            const std::uint32_t projection = call.library->projection;
            const std::optional<SumState> held = sum_state(call.library->container, summary.result, projection);
            std::optional<kernel::Proposition> stored;
            // The value of `std::expected<void, E>` is nothing to be given.
            if (held.has_value() && count == 0 && empty_value(held->payload)) {
                summary.postcondition = held_state(*held, summary.result, post.variable(count));
                break;
            }
            if (held.has_value() && count == 1 && summary.parameters[0] == held->payload) {
                stored =
                    same_payload(held->payload, kernel::Term::project(summary.result, projection, post.variable(count)),
                                 post.variable(0));
            }
            if (!held.has_value() || !stored.has_value()) {
                return refuse("a value is given one payload of its own type, a scalar or a value made of them");
            }
            summary.postcondition = both(held_state(*held, summary.result, post.variable(count)), std::move(*stored));
            break;
        }
        // `std::clamp(v, lo, hi)` over one integer type, as the standard's
        // Returns element states it ([alg.clamp]): `lo` where `v < lo`, else
        // `hi` where `hi < v`, else `v`. Its precondition, `!(hi < lo)`, is
        // owed like any callee's; violating it is undefined behavior
        // ([structure.specifications]).
        case Op::Clamp: {
            if (call.library->container != source::RepresentationKind::Clamp || count != 3 ||
                !summary.result.is_integer() || !same(0, 1) || !same(1, 2) ||
                !(summary.parameters[0] == summary.result)) {
                return refuse("a clamp takes a value and two bounds of one integer type, and returns that type");
            }
            const kernel::IntType type = summary.result.integer_type();
            const auto less = [&type](kernel::Term lhs, kernel::Term rhs) {
                return kernel::Term::primitive(kernel::PrimOp::Less, type, {std::move(lhs), std::move(rhs)});
            };
            const auto returns = [&](std::size_t position) {
                return SummaryTerms::compare(kernel::PrimOp::Equal, type, post.variable(count),
                                             post.variable(position));
            };
            summary.preconditions.push_back(kernel::predicate(less(pre.variable(2), pre.variable(1)), false));
            // The three outcomes, as one disjunction of what each case states:
            // a case analysis on it is how a premise's cases are taken.
            const kernel::Term below = less(post.variable(0), post.variable(1));
            const kernel::Term above = less(post.variable(2), post.variable(0));
            summary.postcondition = kernel::Proposition::disjunction(
                both(kernel::predicate(below, true), returns(1)),
                kernel::Proposition::disjunction(
                    both(kernel::predicate(below, false), both(kernel::predicate(above, true), returns(2))),
                    both(kernel::predicate(below, false), both(kernel::predicate(above, false), returns(0)))));
            break;
        }
        // `std::min` or `std::max` of values of one integer type, as the
        // standard's Returns element states it ([alg.min.max]): one of the
        // values, and no other is past it. Which of several equal values it
        // is makes no difference to an integer, and neither owes anything.
        case Op::Min:
        case Op::Max: {
            const bool least = call.library->operation == Op::Min;
            if (call.library->container !=
                    (least ? source::RepresentationKind::Min : source::RepresentationKind::Max) ||
                count == 0 || !one_integer_type(summary)) {
                return refuse("values of one integer type are compared, and one of them is returned");
            }
            summary.postcondition = selected(post, count, summary.result.integer_type(), least);
            if (!summary.postcondition)
                return refuse("no value can be selected from an empty list");
            break;
        }
        // `std::midpoint(a, b)` over one integer type: half the sum, without
        // overflow, rounded towards `a` ([numeric.ops.midpoint]).
        case Op::Midpoint: {
            if (call.library->container != source::RepresentationKind::Midpoint || count != 2 ||
                !one_integer_type(summary)) {
                return refuse("a midpoint is of two values of one integer type, and of that type");
            }
            const kernel::IntType type = summary.result.integer_type();
            summary.postcondition = kernel::Proposition::disjunction(
                halfway(type, post.variable(0), post.variable(1), post.variable(count), true),
                halfway(type, post.variable(0), post.variable(1), post.variable(count), false));
            break;
        }
        // `o.value_or(x)`, `e.value_or(x)` and `e.error_or(x)`: the payload
        // where it is held, and otherwise the value given, which is evaluated
        // either way. It owes nothing (C++ [optional.observe],
        // [expected.object.obs]).
        case Op::ValueOr: {
            const std::uint32_t projection = call.library->projection;
            const std::optional<SumState> held =
                count == 2 ? sum_state(call.library->container, summary.parameters[0], projection) : std::nullopt;
            std::optional<kernel::Proposition> kept;
            std::optional<kernel::Proposition> given;
            if (held.has_value() && summary.parameters[1] == held->payload && summary.result == held->payload) {
                kept = same_payload(held->payload, post.variable(count),
                                    kernel::Term::project(summary.parameters[0], projection, post.variable(0)));
                given = same_payload(held->payload, post.variable(count), post.variable(1));
            }
            if (!held || !kept || !given) {
                return refuse("a payload or a value given in its place is of the payload's own type");
            }
            summary.postcondition = kernel::Proposition::disjunction(
                both(held_state(*held, summary.parameters[0], post.variable(0)), std::move(*kept)),
                both(kernel::predicate(holds(*held, summary.parameters[0], post.variable(0)), false),
                     std::move(*given)));
            break;
        }
        // A value compared with a payload, `o == x`: whether it holds that
        // payload and the two are equal.
        case Op::HoldsValue: {
            const std::uint32_t projection = call.library->projection;
            const std::optional<SumState> held =
                count == 2 ? sum_state(call.library->container, summary.parameters[0], projection) : std::nullopt;
            if (!held.has_value() || !comparable_scalar(held->payload) || !(summary.parameters[1] == held->payload) ||
                !(summary.result == kernel::Type{kernel::kBoolean})) {
                return refuse("a value is compared with a scalar payload of its own type");
            }
            if (held->payload.is_float()) {
                if (!compare_values())
                    return refuse("the floating comparison has no modeled payload");
                break;
            }
            const auto answers = [&](bool answer) {
                return kernel::predicate(post.variable(count), answer);
            };
            const kernel::Term equal =
                payload_equal(held->payload, kernel::Term::project(summary.parameters[0], projection, post.variable(0)),
                              post.variable(1));
            const kernel::Term holding = holds(*held, summary.parameters[0], post.variable(0));
            summary.postcondition = kernel::Proposition::disjunction(
                both(kernel::predicate(holding, true), both(kernel::predicate(equal, true), answers(true))),
                kernel::Proposition::disjunction(
                    both(kernel::predicate(holding, true), both(kernel::predicate(equal, false), answers(false))),
                    both(kernel::predicate(holding, false), answers(false))));
            break;
        }
        // Two values of one type compared with each other, `a == b`.
        case Op::SameValue: {
            const auto payloads =
                count == 2 ? compared_payloads(call.library->container, summary.parameters[0]) : std::nullopt;
            if (!same(0, 1) || !(summary.result == kernel::Type{kernel::kBoolean})) {
                return refuse("comparison requires two values of the same type");
            }
            if (!payloads) {
                if (!compare_values())
                    return refuse("the payload comparisons are not modeled within the expansion limit");
                break;
            }
            summary.postcondition =
                compared(*payloads, summary.parameters[0], post.variable(0), post.variable(1),
                         [&](bool answer) { return kernel::predicate(post.variable(count), answer); });
            break;
        }
        // The payload a value holds, written in place: it stays in the state
        // it is in, which is owed as it is where that payload is read.
        case Op::Store: {
            const std::uint32_t projection = call.library->projection;
            const std::optional<SumState> held =
                count == 2 ? sum_state(call.library->container, summary.parameters[0], projection) : std::nullopt;
            std::optional<kernel::Proposition> stored;
            if (held.has_value() && summary.parameters[1] == held->payload && summary.result == summary.parameters[0]) {
                stored =
                    same_payload(held->payload, kernel::Term::project(summary.result, projection, post.variable(count)),
                                 post.variable(1));
            }
            if (!held || !stored) {
                return refuse("a payload is written with a value of its own type");
            }
            summary.preconditions.push_back(held_state(*held, summary.parameters[0], pre.variable(0)));
            summary.postcondition = both(held_state(*held, summary.result, post.variable(count)), std::move(*stored));
            break;
        }
        // An optional holding nothing: default construction, `std::nullopt`,
        // `reset()`.
        case Op::Reset: {
            const std::optional<SumState> held = sum_state(call.library->container, summary.result, 1);
            if (call.library->container != source::RepresentationKind::Optional || !held.has_value() || count != 0) {
                return refuse("only an optional is made to hold nothing");
            }
            summary.postcondition = SummaryTerms::compare(
                kernel::PrimOp::Equal, held->tag, kernel::Term::project(summary.result, 0, post.variable(count)),
                kernel::Term::literal(held->tag, 0));
            break;
        }
    }
    return summary;
}

} // namespace cppl::obligations::detail
