// The resource state's permissions and atom equality (SPEC.md MEM-010,
// MEM-015, MEM-018; RFC 0031 MSP-012, MSP-015).
//
// A permission is a dyadic fraction in (0, 1] with one spelling. Splitting
// halves it and recombination adds, and a sum beyond the whole -- two claims
// to more than one leaf holds -- is refused, as is anything the checker cannot
// represent exactly.

#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/testing/test.hpp"

#include <cstdint>
#include <optional>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

using resource::Fraction;

kernel::Term z(kernel::Wide value) {
    return kernel::Term::literal(kernel::kMathInteger, value);
}

resource::Chunk chunk(std::uint32_t region, kernel::Wide lo, kernel::Wide hi, Fraction permission) {
    return resource::Chunk{resource::Footprint{resource::RegionVar{region}, resource::Generation{0}, z(lo), z(hi)},
                           permission, resource::ObjectState::Initialized, resource::Version{0}};
}

} // namespace

// SPEC: MEM-010
CPPL_TEST(WholeIsCanonicalAndHalvesRecombine) {
    const Fraction whole = Fraction::whole();
    CPPL_CHECK(resource::is_canonical(whole));
    CPPL_CHECK(whole.is_whole());
    const std::optional<Fraction> share = resource::half(whole);
    CPPL_CHECK(share.has_value());
    CPPL_CHECK((*share == Fraction{1, 1}));
    CPPL_CHECK(!share->is_whole());
    const std::optional<Fraction> back = resource::sum(*share, *share);
    CPPL_CHECK(back.has_value());
    CPPL_CHECK(back->is_whole());
}

// SPEC: MEM-010
CPPL_TEST(UnequalSharesRecombineToTheirSum) {
    // 1/2 + 1/4 = 3/4, and 3/4 + 1/4 = 1.
    const std::optional<Fraction> three_quarters = resource::sum(Fraction{1, 1}, Fraction{1, 2});
    CPPL_CHECK((three_quarters == Fraction{3, 2}));
    CPPL_CHECK((resource::sum(*three_quarters, Fraction{1, 2}) == Fraction::whole()));
}

// SPEC: MEM-010
CPPL_TEST(SumBeyondTheWholeIsRefused) {
    // Two halves and a quarter claim more of a leaf than exists.
    CPPL_CHECK(!resource::sum(Fraction::whole(), Fraction{1, 1}).has_value());
    CPPL_CHECK(!resource::sum(Fraction{3, 2}, Fraction{1, 1}).has_value());
    CPPL_CHECK(!resource::sum(Fraction::whole(), Fraction::whole()).has_value());
}

// SPEC: MEM-010
CPPL_TEST(NonCanonicalSpellingsAreRefused) {
    CPPL_CHECK(!resource::is_canonical(Fraction{0, 0})); // zero
    CPPL_CHECK(!resource::is_canonical(Fraction{2, 1})); // 2/2: not reduced
    CPPL_CHECK(!resource::is_canonical(Fraction{3, 1})); // 3/2 > 1
    CPPL_CHECK(!resource::is_canonical(
        Fraction{1, static_cast<std::uint8_t>(resource::kMaxFractionExponent + 1U)})); // too fine
    CPPL_CHECK(!resource::sum(Fraction{2, 1}, Fraction{1, 2}).has_value());            // a malformed operand
    CPPL_CHECK(!resource::half(Fraction{2, 2}).has_value());
}

// SPEC: MEM-021
CPPL_TEST(SplittingPastTheBoundIsRefusedNotRounded) {
    Fraction share = Fraction::whole();
    for (std::uint8_t step = 0; step < resource::kMaxFractionExponent; ++step) {
        const std::optional<Fraction> next = resource::half(share);
        CPPL_CHECK(next.has_value());
        share = *next;
    }
    CPPL_CHECK((share == Fraction{1, resource::kMaxFractionExponent}));
    CPPL_CHECK(!resource::half(share).has_value());
}

// SPEC: MEM-018
CPPL_TEST(StatesCompareAsMultisets) {
    resource::ResourceState left;
    left.chunks = {chunk(0, 0, 1, Fraction{1, 1}), chunk(1, 0, 4, Fraction::whole())};
    resource::ResourceState right;
    right.chunks = {chunk(1, 0, 4, Fraction::whole()), chunk(0, 0, 1, Fraction{1, 1})};
    CPPL_CHECK(resource::same_atoms(left, right));

    // One share twice is not the whole once: multiplicity counts.
    resource::ResourceState twice;
    twice.chunks = {chunk(0, 0, 1, Fraction{1, 1}), chunk(0, 0, 1, Fraction{1, 1})};
    resource::ResourceState once;
    once.chunks = {chunk(0, 0, 1, Fraction::whole())};
    CPPL_CHECK(!resource::same_atoms(twice, once));

    // A different bound term is a different footprint.
    resource::ResourceState wider;
    wider.chunks = {chunk(0, 0, 2, Fraction{1, 1}), chunk(1, 0, 4, Fraction::whole())};
    CPPL_CHECK(!resource::same_atoms(left, wider));

    // Release authority is an atom like any other.
    resource::ResourceState released = left;
    released.releases.push_back(resource::ReleaseToken{resource::RegionVar{1}, resource::ReleaseForm::DeleteArray, {}});
    CPPL_CHECK(!resource::same_atoms(left, released));
}
