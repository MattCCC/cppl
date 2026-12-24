// Isolate replacement allocation functions from every other test executable.
//
// check and Context::define visit their arguments before they read them, and
// what is still to be visited waits in vectors (RFC 0069). The visit therefore
// asks for storage. A request that is refused leaves the call as
// std::bad_alloc, as every other request of the kernel does: nothing is
// leaked, the arguments are as they were, and so is the context.
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdlib>
#include <new>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace {
namespace k = cppl::kernel;
const auto u32 = k::Type::integer(32, k::Signedness::Unsigned);

struct AllocationState {
    std::size_t budget = 0;
    std::size_t live = 0;
    bool active = false;
};
AllocationState& state() noexcept {
    static thread_local AllocationState current;
    return current;
}
// While one of these lives, the request after the first `n` is refused, and
// every later one.
struct Inject {
    explicit Inject(std::size_t n) {
        state().budget = n;
        state().active = true;
    }
    ~Inject() {
        state().active = false;
    }
    Inject(const Inject&) = delete;
    Inject& operator=(const Inject&) = delete;
};
void* allocate(std::size_t n) {
    if (state().active) {
        if (state().budget == 0) {
            throw std::bad_alloc{};
        }
        --state().budget;
    }
    // The replacement new cannot allocate via itself. The corresponding
    // delete overloads all return this block to the C allocator in release.
    // NOLINTNEXTLINE(cppcoreguidelines-no-malloc,cppcoreguidelines-owning-memory)
    auto* p = std::malloc(n == 0 ? 1 : n);
    if (p == nullptr) {
        throw std::bad_alloc{};
    }
    ++state().live;
    return p;
}
void release(void* p) noexcept {
    if (p != nullptr) {
        --state().live;
        // Paired with allocate in this single-threaded test executable.
        // NOLINTNEXTLINE(cppcoreguidelines-no-malloc,cppcoreguidelines-owning-memory)
        std::free(p);
    }
}

// The conversion fails as a constructor that runs out of storage would, and
// leaves the variant it was to initialize valueless ([variant.mod]).
struct Interrupted {};
template <typename Alternative> struct Throws {
    // Implicit on purpose: variant::emplace constructs the alternative from it.
    // NOLINTNEXTLINE(google-explicit-constructor,hicpp-explicit-conversions)
    operator Alternative() const {
        throw Interrupted{};
    }
};
template <typename Alternative, typename Variant> void interrupt(Variant& node) {
    try {
        node.template emplace<Alternative>(Throws<Alternative>{});
    } catch (const Interrupted&) {
        return;
    }
}

k::Term zero() {
    return k::Term::literal(u32.integer_type(), 0);
}
k::Term sum(k::Term left, k::Term right) {
    return k::Term::primitive(k::PrimOp::AddWrap, u32.integer_type(), {std::move(left), std::move(right)});
}
k::Proposition identity() {
    return k::Proposition::equality(u32, zero(), zero());
}
k::ProofTerm qed() {
    return k::ProofTerm::reflexivity();
}
k::Term valueless_term() {
    k::Term term = k::Term::call(k::DefId{0}, {});
    interrupt<k::Call>(term.node);
    return term;
}
k::Type valueless_type() {
    k::Type type = k::Type::value("cppl:test:incomplete");
    interrupt<k::ValueType>(type.node);
    return type;
}

// A goal and evidence in which every kind of object waits more than once, so
// that each vector of the visit asks for storage several times. The kernel
// refuses the pair after the visit: the evidence does not establish the goal.
k::Proposition wide_goal() {
    const k::Type pair = k::Type::value("cppl:test:pair", {u32, k::Type::indexed(u32, 4)});
    k::Proposition goal = k::Proposition::equality(u32, k::Term::call(k::DefId{0}, std::vector<k::Term>(40, zero())),
                                                   k::Term::project(pair, 0, sum(zero(), zero())));
    for (int level = 0; level < 6; ++level) {
        goal = k::Proposition::conjunction(k::Proposition::for_all(pair, identity()),
                                           k::Proposition::disjunction(std::move(goal), k::Proposition::falsity()));
    }
    return goal;
}
k::ProofTerm wide_evidence() {
    const k::ArithmeticCertificate leaf{k::FarkasSum{}};
    k::ArithmeticCertificate certificate = leaf;
    for (int level = 0; level < 6; ++level) {
        certificate = k::ArithmeticCertificate{k::IntegerSplit{
            {{0, 1}}, 0, k::Box<k::ArithmeticCertificate>{certificate}, k::Box<k::ArithmeticCertificate>{leaf}}};
    }
    std::vector<k::ArithmeticFact> facts;
    facts.reserve(6);
    for (int fact = 0; fact < 6; ++fact) {
        facts.push_back(k::ArithmeticFact{identity(), k::Box<k::ProofTerm>{k::ProofTerm::forall_elimination(
                                                          k::Proposition::for_all(u32, identity()), qed(), zero())}});
    }
    k::ProofTerm evidence = k::ProofTerm::linear_arithmetic(std::move(facts), std::move(certificate));
    for (int level = 0; level < 6; ++level) {
        evidence = k::ProofTerm::conjunction_introduction(
            k::ProofTerm::existential_introduction(u32, zero(), identity(), k::ProofTerm::float_fact(0, {u32, u32})),
            k::ProofTerm::implication_introduction(identity(), std::move(evidence)));
    }
    return evidence;
}

struct Verdict {
    bool accepted = false;
    k::RejectionKind kind = k::RejectionKind::CoreFailure;
    std::string detail;

    friend bool operator==(const Verdict&, const Verdict&) = default;
};
Verdict verdict_of(const k::CheckResult& checked) {
    if (checked.has_value()) {
        return {true, k::RejectionKind::CoreFailure, {}};
    }
    return {false, checked.error().kind, checked.error().detail};
}

// Whether the replacement functions see every request of the process, which is
// what gives the count of live blocks its meaning. Under AddressSanitizer on
// macOS they do not: the standard library's own requests go to the sanitizer,
// and the blocks those got still come back through the replacement operator
// delete.
bool counts_every_block() {
    const std::size_t prior = state().live;
    {
        std::string text(64, 'x');
        text.append(4096, 'y');
    }
    return state().live == prior;
}
// No block is left behind since the count of live blocks was `prior`. Where
// the count has no meaning the answer is yes: the calls are made all the same
// and have to end as they should.
bool none_left(std::size_t prior) {
    static const bool exact = counts_every_block();
    return !exact || state().live == prior;
}

// check with the request after the first `n` refused, for every `n` from none
// on, up to the first call that gets all it asks for. Until then the call must
// leave as std::bad_alloc and leak nothing; that last call must answer as the
// unharmed one does. Returns the number of requests the call makes.
std::size_t sweep_check(const k::Context& context, const k::Proposition& goal, const k::ProofTerm& evidence) {
    const Verdict unharmed = verdict_of(k::check(context, goal, evidence, {}));
    for (std::size_t n = 0; n < 100000; ++n) {
        const std::size_t prior = state().live;
        std::optional<k::CheckResult> result;
        try {
            const Inject inject(n);
            result.emplace(k::check(context, goal, evidence, {}));
        } catch (const std::bad_alloc&) {
            CPPL_CHECK(none_left(prior));
            continue;
        }
        CPPL_CHECK(verdict_of(*result) == unharmed);
        if (result->has_value()) {
            CPPL_CHECK(result->value().matches_context(context));
        }
        result.reset();
        CPPL_CHECK(none_left(prior));
        return n;
    }
    CPPL_CHECK(false);
    return 0;
}
} // namespace

void* operator new(std::size_t sz) {
    return allocate(sz);
}
void* operator new[](std::size_t sz) {
    return allocate(sz);
}
void operator delete(void* p) noexcept {
    release(p);
}
void operator delete[](void* p) noexcept {
    release(p);
}
void operator delete(void* p, std::size_t /*n*/) noexcept {
    release(p);
}
void operator delete[](void* p, std::size_t /*n*/) noexcept {
    release(p);
}

CPPL_TEST(check_unwinds_at_each_request_of_the_visit_and_after) {
    const k::Context context;
    // Accepted: the visit asks first, so a call with no request granted fails.
    const k::Proposition quantified = k::Proposition::for_all(u32, identity());
    const k::ProofTerm introduction = k::ProofTerm::forall_introduction(u32, qed());
    CPPL_CHECK(k::check(context, quantified, introduction, {}).has_value());
    CPPL_CHECK(sweep_check(context, quantified, introduction) > 0);

    // Whole and refused after the visit, with every vector of the visit grown.
    const k::Proposition goal = wide_goal();
    const k::ProofTerm evidence = wide_evidence();
    // Each of the five vectors asks four times for this pair, before the
    // checker asks for anything: more than those twenty requests are swept.
    const std::size_t requests = sweep_check(context, goal, evidence);
    CPPL_CHECK(requests > 20);
    // The arguments are read and never written: they are as they were built.
    CPPL_CHECK(goal == wide_goal());
    CPPL_CHECK(evidence == wide_evidence());
}

CPPL_TEST(check_unwinds_at_each_request_on_the_way_to_a_gap) {
    const k::Context context;
    // The gap is the last thing the visit reaches: the term of the equality
    // the goal began as, and the witness below every rule of the evidence.
    k::Proposition goal = k::Proposition::equality(u32, valueless_term(), zero());
    for (int level = 0; level < 6; ++level) {
        goal = k::Proposition::conjunction(std::move(goal), k::Proposition::for_all(u32, identity()));
    }
    const Verdict in_goal = verdict_of(k::check(context, goal, qed(), {}));
    CPPL_CHECK(!in_goal.accepted);
    CPPL_CHECK(in_goal.kind == k::RejectionKind::MalformedProposition);
    CPPL_CHECK_EQ(in_goal.detail, std::string{"proposition holds a valueless variant or an empty Box"});
    // The visit asks before it reaches the gap, and the refusal for its text.
    CPPL_CHECK(sweep_check(context, goal, qed()) >= 2);

    k::ProofTerm evidence = k::ProofTerm::existential_introduction(valueless_type(), zero(), identity(), qed());
    for (int level = 0; level < 6; ++level) {
        evidence = k::ProofTerm::conjunction_introduction(std::move(evidence),
                                                          k::ProofTerm::implication_introduction(identity(), qed()));
    }
    const Verdict in_evidence = verdict_of(k::check(context, wide_goal(), evidence, {}));
    CPPL_CHECK(!in_evidence.accepted);
    CPPL_CHECK(in_evidence.kind == k::RejectionKind::MalformedProofTerm);
    CPPL_CHECK_EQ(in_evidence.detail, std::string{"proof term holds a valueless variant or an empty Box"});
    CPPL_CHECK(sweep_check(context, wide_goal(), evidence) >= 2);
}

CPPL_TEST(define_unwinds_at_each_request_and_keeps_the_context) {
    k::Context original;
    CPPL_CHECK(original.define({k::DefId{0}, "zero", {}, u32, zero()}).has_value());
    const auto accepted = k::check(original, identity(), qed(), {});
    CPPL_CHECK(accepted.has_value());

    const k::Type unsupported = k::Type::integer(0, k::Signedness::Unsigned);
    const k::Type pair = k::Type::value("cppl:test:pair", {u32, k::Type::indexed(u32, 4)});
    const k::Term wide = sum(k::Term::call(k::DefId{0}, {}), sum(sum(zero(), zero()), sum(zero(), zero())));
    // What define answers for the definition with every request granted: the
    // kind of its refusal, or none when it admits the definition.
    struct Case {
        k::Definition definition;
        std::optional<k::CoreErrorKind> refusal;
    };
    const std::vector<Case> cases = {
        {{k::DefId{1}, "admitted", {u32, pair, u32, u32, u32}, u32, wide}, std::nullopt},
        {{k::DefId{1}, "mismatch", {u32, u32}, k::Type{k::kBoolean}, wide}, k::CoreErrorKind::TypeMismatch},
        {{k::DefId{1}, "unsupported", {u32, pair, unsupported}, u32, wide}, k::CoreErrorKind::MalformedType},
        {{k::DefId{1}, "type", {u32, pair, u32, valueless_type()}, u32, wide}, k::CoreErrorKind::MalformedType},
        {{k::DefId{1}, "body", {u32, u32}, u32, sum(wide, sum(wide, valueless_term()))},
         k::CoreErrorKind::MalformedPrimitive},
    };
    for (const Case& given : cases) {
        const std::size_t count = given.refusal.has_value() ? 1 : 2;
        bool finished = false;
        for (std::size_t n = 0; n < 100000 && !finished; ++n) {
            const std::size_t prior = state().live;
            {
                k::Context trial = original;
                k::Definition definition = given.definition;
                std::optional<k::CoreErrorKind> refusal;
                try {
                    // Nothing but define asks for storage within the budget.
                    const Inject inject(n);
                    const auto defined = trial.define(std::move(definition));
                    finished = true;
                    if (!defined.has_value()) {
                        refusal = defined.error().kind;
                    }
                } catch (const std::bad_alloc&) {
                    CPPL_CHECK(trial.definition_count() == 1);
                    CPPL_CHECK(accepted->matches_context(trial));
                    CPPL_CHECK(k::check(trial, identity(), qed(), {}).has_value());
                }
                if (finished) {
                    CPPL_CHECK(n > 0);
                    CPPL_CHECK(refusal == given.refusal);
                    CPPL_CHECK(trial.definition_count() == count);
                    CPPL_CHECK(accepted->matches_context(trial) == (count == 1));
                }
            }
            CPPL_CHECK(none_left(prior));
        }
        CPPL_CHECK(finished);
    }
}
