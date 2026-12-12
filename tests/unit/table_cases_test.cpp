// Premises taken apart into the sides arithmetic and a table's analysis read
// (compiler/automation/src/boolean_cases.hpp, RFC 0033): a conjunction is taken
// apart where it is first offered and not again, so a side supposed on its own
// costs one entry rather than its every part.

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;
namespace a = cppl::automation;

using Available = std::vector<std::pair<k::Proposition, k::ProofTerm>>;

constexpr k::IntType kI32{32, k::Signedness::Signed};

k::Proposition equal(k::Wide left, k::Wide right) {
    return k::Proposition::equality(k::Type{kI32}, k::Term::literal(kI32, left), k::Term::literal(kI32, right));
}

k::ProofTerm hypothesis(std::uint32_t index) {
    return k::ProofTerm::hypothesis(k::HypothesisIndex{index});
}

std::size_t count(const Available& available, const k::Proposition& proposition) {
    std::size_t found = 0;
    for (const auto& entry : available) {
        found += entry.first == proposition ? 1U : 0U;
    }
    return found;
}

CPPL_TEST(a_conjunction_is_taken_apart_down_to_its_sides) {
    const k::Proposition inner = k::Proposition::conjunction(equal(1, 1), equal(2, 2));
    const k::Proposition outer = k::Proposition::conjunction(inner, equal(3, 3));
    Available available;
    a::offer_sides(outer, hypothesis(0), available);
    CPPL_CHECK(available.size() == 5U);
    CPPL_CHECK(available[0].first == outer);
    CPPL_CHECK(available[1].first == inner);
    CPPL_CHECK(available[1].second == k::ProofTerm::conjunction_elimination(outer, hypothesis(0), false));
    CPPL_CHECK(available[4].first == equal(3, 3));
    CPPL_CHECK(available[4].second == k::ProofTerm::conjunction_elimination(outer, hypothesis(0), true));
}

CPPL_TEST(a_conjunction_offered_again_is_not_taken_apart_again) {
    const k::Proposition inner = k::Proposition::conjunction(equal(1, 1), equal(2, 2));
    const k::Proposition outer = k::Proposition::conjunction(inner, equal(3, 3));
    Available available;
    a::offer_sides(outer, hypothesis(2), available);
    // The side `inner` supposed on its own, and one of its sides too.
    a::offer_sides(inner, hypothesis(1), available);
    a::offer_sides(equal(1, 1), hypothesis(0), available);
    CPPL_CHECK(available.size() == 7U);
    CPPL_CHECK(count(available, inner) == 2U);
    CPPL_CHECK(count(available, equal(1, 1)) == 2U);
    CPPL_CHECK(count(available, equal(2, 2)) == 1U);
    CPPL_CHECK(available[5].first == inner && available[5].second == hypothesis(1));
    CPPL_CHECK(available[6].first == equal(1, 1) && available[6].second == hypothesis(0));
}

} // namespace
