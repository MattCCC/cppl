// A whole object nested deeper than a stack holds calls is checked all the
// same. check and Context::define visit their arguments before they read them
// (RFC 0069), and what is still to be visited waits in vectors and not on the
// call stack, so an object of any nesting costs the visit the stack of one
// call. The kernel answers for such an object what it answered before it
// visited anything.
//
// A visit by recursion uses 64 bytes of stack a level and more. It has used a
// stack of 8 MB at a nesting of 130600 and one of 512 KB at 8300, and the
// operating system then ends the process. The objects here are nested 300000
// deep.
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#if defined(__unix__) || defined(__APPLE__)
#include <pthread.h>
#endif

namespace {
namespace k = cppl::kernel;
const auto u32 = k::Type::integer(32, k::Signedness::Unsigned);

constexpr std::uint32_t kNesting = 300000;
// The stack check and Context::define are called on, and the one on which a
// nested object is destroyed: a destructor does recurse to the nesting.
constexpr std::size_t kSmallStack = std::size_t{512} * 1024;
constexpr std::size_t kLargeStack = std::size_t{1024} * 1024 * 1024;

k::Term zero() {
    return k::Term::literal(u32.integer_type(), 0);
}
k::Proposition identity() {
    return k::Proposition::equality(u32, zero(), zero());
}
k::ProofTerm qed() {
    return k::ProofTerm::reflexivity();
}

// Every object is built by moves in a loop, one level a turn, so building it
// uses the stack of one call whatever its nesting. A braced list of one object
// would copy it, and a copy recurses.
k::Type nested_type() {
    k::Type type = u32;
    for (std::uint32_t level = 0; level < kNesting; ++level) {
        std::vector<k::Type> projections;
        projections.push_back(std::move(type));
        type = k::Type::value("cppl:test:nested", std::move(projections));
    }
    return type;
}
k::Term nested_term() {
    k::Term term = k::Term::literal(k::kBoolean, 0);
    for (std::uint32_t level = 0; level < kNesting; ++level) {
        std::vector<k::Term> arguments;
        arguments.push_back(std::move(term));
        term = k::Term::primitive(k::PrimOp::Not, k::kBoolean, std::move(arguments));
    }
    return term;
}

// A type and a term hold what is below them in a vector, which a caller can
// empty. They are taken apart from the outside in, so that no destructor meets
// more than one level.
void dismantle(k::Type type) {
    while (auto* value = std::get_if<k::ValueType>(&type.node)) {
        if (value->projections.empty()) {
            break;
        }
        k::Type below = std::move(value->projections.back());
        value->projections.pop_back();
        type = std::move(below);
    }
}
void dismantle(k::Term term) {
    while (auto* primitive = std::get_if<k::Prim>(&term.node)) {
        if (primitive->arguments.empty()) {
            break;
        }
        k::Term below = std::move(primitive->arguments.back());
        primitive->arguments.pop_back();
        term = std::move(below);
    }
}

// How a call ended: the kind of the refusal and what it says.
struct Answer {
    std::string kind = "accepted";
    std::string detail;
};
Answer answer(const k::Context& context, const k::Proposition& goal, const k::ProofTerm& evidence,
              const k::CoreLimits& limits) {
    const auto checked = k::check(context, goal, evidence, limits);
    if (checked.has_value()) {
        return {};
    }
    return {k::describe(checked.error().kind), checked.error().detail};
}
// What the kernel says of evidence an equality goal does not ask for.
const std::string kUnasked =
    "an equality goal is established by reflexivity, by a hypothesis, or by eliminating evidence for it";
void expect(const Answer& given, const std::string& kind, const std::string& detail, int line) {
    if (given.kind != kind || given.detail != detail) {
        cppl::testing::fail(__FILE__, line, "answered [" + given.kind + "] " + given.detail.substr(0, 200));
    }
}

// The pinned kernel recurses over the evidence and the goal up to the depth
// limit, a few kilobytes a level. Two levels keep that within any stack; the
// visit of the arguments goes all the way down whatever the limit is.
k::CoreLimits shallow() {
    k::CoreLimits limits;
    limits.max_term_depth = 2;
    return limits;
}

// Runs `body` on a thread whose stack has `bytes` bytes and waits for it. The
// answer is no where there is no such thread to be had, and the cases that
// need one are then left out. `body` must not throw.
#if defined(__unix__) || defined(__APPLE__)
struct Job {
    const std::function<void()>* body = nullptr;
};
void* run_job(void* job) {
    (*static_cast<Job*>(job)->body)();
    return nullptr;
}
bool on_stack(std::size_t bytes, const std::function<void()>& body) {
    pthread_attr_t attributes;
    if (pthread_attr_init(&attributes) != 0) {
        return false;
    }
    Job job{&body};
    bool ran = false;
    pthread_t thread{};
    if (pthread_attr_setstacksize(&attributes, bytes) == 0 &&
        pthread_create(&thread, &attributes, run_job, &job) == 0) {
        ran = pthread_join(thread, nullptr) == 0;
    }
    static_cast<void>(pthread_attr_destroy(&attributes));
    return ran;
}
#else
bool on_stack(std::size_t /*bytes*/, const std::function<void()>& /*body*/) {
    return false;
}
#endif
} // namespace

// Each object is taken apart before its answer is compared: a failed
// comparison leaves the case by an exception, and an object destroyed on the
// way out would be destroyed by recursion.
CPPL_TEST(a_nested_type_is_visited_within_the_stack_of_one_call) {
    const k::Context context;
    // The binder of the goal.
    k::Proposition goal = k::Proposition::for_all(nested_type(), identity());
    const Answer in_goal = answer(context, goal, qed(), {});
    dismantle(std::move(std::get<k::Forall>(goal.node).binder));

    // The binder of a rule, and a type a fact names.
    k::ProofTerm introduction = k::ProofTerm::forall_introduction(nested_type(), qed());
    const Answer in_rule = answer(context, identity(), introduction, {});
    dismantle(std::move(std::get<k::ForallIntroduction>(introduction.node).binder));

    std::vector<k::Type> named;
    named.push_back(nested_type());
    k::ProofTerm fact = k::ProofTerm::int_fact(0, std::move(named));
    const Answer in_fact = answer(context, identity(), fact, {});
    dismantle(std::move(std::get<k::IntFact>(fact.node).types.back()));

    expect(in_goal, "malformed proposition", "quantifier has an unsupported binder type", __LINE__);
    expect(in_rule, "proof shape mismatch", kUnasked, __LINE__);
    expect(in_fact, "malformed proof term", "int_fact names no row of the integer lemma table at those types",
           __LINE__);
}

CPPL_TEST(a_nested_term_is_visited_within_the_stack_of_one_call) {
    const k::Context context;
    const auto boolean = k::Type{k::kBoolean};
    // One side of the goal.
    k::Proposition goal = k::Proposition::equality(boolean, nested_term(), k::Term::literal(k::kBoolean, 0));
    const Answer in_goal = answer(context, goal, qed(), shallow());
    dismantle(std::move(std::get<k::Eq>(goal.node).lhs));

    // The argument a rule instantiates with.
    k::ProofTerm instance =
        k::ProofTerm::forall_elimination(k::Proposition::for_all(boolean, identity()), qed(), nested_term());
    const Answer in_rule = answer(context, k::Proposition::for_all(u32, identity()), instance, shallow());
    dismantle(std::move(std::get<k::ForallElimination>(instance.node).argument));

    expect(in_goal, "malformed proposition", "depth limit exceeded: term nests deeper than the core allows", __LINE__);
    expect(in_rule, "proof shape mismatch", "a universally quantified goal requires forall-introduction", __LINE__);
}

// A proposition, a proof term and a certificate hold what is below them in a
// Box, which gives no way to take its object out: destroying one recurses to
// its nesting. Each is built and destroyed on a large stack, and checked on a
// small one.
CPPL_TEST(nested_boxes_are_visited_within_a_small_stack) {
    std::vector<Answer> answers;
    const auto checked = [&answers](const k::Proposition& goal, const k::ProofTerm& evidence,
                                    const k::CoreLimits& limits) {
        Answer given{"no thread", {}};
        static_cast<void>(on_stack(kSmallStack, [&] { given = answer({}, goal, evidence, limits); }));
        answers.push_back(std::move(given));
    };
    const bool ran = on_stack(kLargeStack, [&checked] {
        {
            // Evidence the goal does not ask for: the kernel reads one rule of
            // it. This is the object a visit by recursion was first seen to
            // end the process on.
            k::ProofTerm evidence = qed();
            for (std::uint32_t level = 0; level < kNesting; ++level) {
                evidence = k::ProofTerm::disjunction_introduction(std::move(evidence), false);
            }
            checked(identity(), evidence, {});
        }
        {
            k::Proposition goal = identity();
            for (std::uint32_t level = 0; level < kNesting; ++level) {
                goal = k::Proposition::for_all(u32, std::move(goal));
            }
            checked(goal, qed(), shallow());
        }
        {
            k::ArithmeticCertificate certificate{k::FarkasSum{}};
            for (std::uint32_t level = 0; level < kNesting; ++level) {
                certificate = k::ArithmeticCertificate{
                    k::IntegerSplit{{},
                                    0,
                                    k::Box<k::ArithmeticCertificate>{std::move(certificate)},
                                    k::Box<k::ArithmeticCertificate>{k::ArithmeticCertificate{k::FarkasSum{}}}}};
            }
            checked(identity(), k::ProofTerm::linear_arithmetic({}, std::move(certificate)), shallow());
        }
    });
    if (!ran) {
        return;
    }
    CPPL_CHECK_EQ(answers.size(), std::size_t{3});
    expect(answers[0], "proof shape mismatch", kUnasked, __LINE__);
    expect(answers[1], "malformed proposition", "proposition nests deeper than the core allows", __LINE__);
    expect(answers[2], "proof shape mismatch",
           "the arithmetic certificate does not refute the negation of Eq<u32>(0:u32, 0:u32): the certificate nests "
           "deeper than the core allows",
           __LINE__);
}

// Context::define takes the definition by value, so its caller destroys it,
// and that recurses to the nesting whatever define does. The call therefore
// has the large stack: it shows that a nested definition is refused as it was
// and leaves the context as it was.
CPPL_TEST(a_nested_definition_is_refused_as_before_and_keeps_the_context) {
    std::vector<std::string> refusals;
    bool kept = false;
    const bool ran = on_stack(kLargeStack, [&refusals, &kept] {
        k::Context context;
        const auto earlier = k::check(context, identity(), qed(), {});
        const auto refusal = [&context](k::Definition definition) {
            const auto defined = context.define(std::move(definition));
            return defined.has_value() ? std::string{"admitted"}
                                       : k::describe(defined.error().kind) + ": " + defined.error().detail;
        };
        std::vector<k::Type> parameters;
        parameters.push_back(nested_type());
        refusals.push_back(refusal(k::Definition{k::DefId{0}, "parameter", std::move(parameters), u32, zero()}));
        refusals.push_back(refusal(k::Definition{k::DefId{0}, "result", {}, nested_type(), zero()}));
        refusals.push_back(refusal(k::Definition{k::DefId{0}, "body", {}, k::Type{k::kBoolean}, nested_term()}));
        kept = context.definition_count() == 0 && earlier.has_value() && earlier->matches_context(context);
    });
    if (!ran) {
        return;
    }
    CPPL_CHECK_EQ(refusals.size(), std::size_t{3});
    CPPL_CHECK_EQ(refusals[0], std::string{"malformed type: unsupported or malformed core type"});
    CPPL_CHECK_EQ(refusals[1], std::string{"malformed type: unsupported or malformed core type"});
    CPPL_CHECK_EQ(refusals[2], std::string{"depth limit exceeded: term nests deeper than the core allows"});
    CPPL_CHECK(kept);
}
