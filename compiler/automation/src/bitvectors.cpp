#include "arithmetic.hpp"
#include "arithmetic_prover.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_size.hpp"
#include "nonlinear.hpp"
#include "refuter.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <variant>
#include <vector>

namespace cppl::automation {
namespace detail {
namespace {

// SPEC: ARITH-003, ARITH-005, EQ-009, EQ-010. Work on the actual
// fixed-width core operations, including conversions and representability
// tests. A small input can be an entire word, or the low or high bits of
// an arbitrarily wider one. The rest of the expression keeps its width.
constexpr unsigned kInputBits = 8;
constexpr Wide kValues = Wide{1} << kInputBits;

enum class Domain : std::uint8_t { Finite, WideWord, Unsupported };

struct Inputs {
    std::span<const k::Type> binders;
    std::vector<OperandRange> words;
    unsigned bits = 0;

    Domain offer(const k::Term& term, k::IntType type, Wide low, Wide high) {
        if (std::ranges::contains(words, term, &OperandRange::term))
            return Domain::Finite;
        unsigned width = 0;
        for (auto mask = high - low; mask > 0; mask >>= 1)
            ++width;
        if (width == 0 || bits + width > kInputBits)
            return Domain::WideWord;
        bits += width;
        words.push_back(OperandRange{term, type, low, high});
        return Domain::Finite;
    }

    Domain collect(const k::Term& term, unsigned depth) {
        if (depth >= 128)
            return Domain::Unsupported;
        if (const auto* literal = std::get_if<k::Literal>(&term.node))
            return k::is_machine(literal->type) ? Domain::Finite : Domain::Unsupported;
        if (const auto* var = std::get_if<k::Var>(&term.node)) {
            const auto index = var->index.value;
            if (index >= binders.size())
                return Domain::Unsupported;
            const auto& type = binders[binders.size() - 1 - index];
            if (!type.is_integer() || !k::is_machine(type.integer_type()))
                return Domain::Unsupported;
            const auto word = type.integer_type();
            return offer(term, word, k::minimum_value(word), k::maximum_value(word));
        }
        const auto* op = std::get_if<k::Prim>(&term.node);
        if (!op || !k::is_machine(op->type))
            return Domain::Unsupported;

        // Prefer shared inner inputs. A wider expression may still be
        // observed only through a narrow slice. In that case discard its
        // internal choices and split on the slice itself.
        const auto count = words.size();
        const auto before = bits;
        bool wide = false;
        for (const auto& arg : op->arguments) {
            const auto domain = collect(arg, depth + 1);
            if (domain == Domain::Unsupported)
                return domain;
            wide |= domain == Domain::WideWord;
        }
        if (!wide)
            return Domain::Finite;
        words.erase(words.begin() + static_cast<std::ptrdiff_t>(count), words.end());
        bits = before;
        if (op->op == k::PrimOp::Convert && op->arguments.size() == 1)
            return offer(term, op->type, k::minimum_value(op->type), k::maximum_value(op->type));
        if (op->type.signedness != k::Signedness::Unsigned || op->arguments.size() != 2)
            return Domain::WideWord;
        const auto* divisor = std::get_if<k::Literal>(&op->arguments[1].node);
        if (!divisor || divisor->value < 2 || (divisor->value & (divisor->value - 1)) != 0)
            return Domain::WideWord;
        if (op->op == k::PrimOp::Remainder)
            return offer(term, op->type, 0, divisor->value - 1);
        if (op->op == k::PrimOp::Quotient)
            return offer(term, op->type, 0, k::divide(k::maximum_value(op->type), divisor->value));
        return Domain::WideWord;
    }
};

} // namespace

std::optional<k::ProofTerm> Prover::solve_bitvectors(const k::Proposition& goal) {
    constexpr std::size_t max_nodes = 4096;
    if (refuter_.given_up() || proposition_size(goal, max_nodes) >= max_nodes)
        return std::nullopt;
    bitvector_search_ = true;
    return prove(goal);
}

// A midpoint splits a power-of-two domain by its next most significant
// bit, starting with the sign for a signed word. Every assignment must
// close by normalization or arithmetic. Even if two slices overlap, no
// combination is discarded without evidence ruling it out.
std::optional<k::ProofTerm> Prover::by_bitvectors(const k::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (!equality || !equality->type.is_integer() || !k::is_machine(equality->type.integer_type()))
        return std::nullopt;
    if (definitional(goal))
        return k::ProofTerm::reflexivity();
    Inputs inputs{binders_, {}};
    if (inputs.collect(equality->lhs, 0) != Domain::Finite || inputs.collect(equality->rhs, 0) != Domain::Finite ||
        inputs.words.empty())
        return std::nullopt;
    EvidenceBudget kept{kMaxKeptEvidence};
    return by_interval(goal, inputs.words.front(), kept, 3 * static_cast<std::size_t>(kValues));
}

} // namespace detail

std::optional<kernel::ProofTerm> bitvector_evidence(Refuter& refuter, const kernel::Proposition& goal) {
    return detail::Prover(refuter, false, false).solve_bitvectors(goal);
}

} // namespace cppl::automation
