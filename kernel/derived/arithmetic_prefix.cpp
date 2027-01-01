#include "cppl/kernel/arithmetic_prefix.hpp"

#include "arithmetic_checkpoint.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/linear_builder.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <memory>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel {
namespace {

bool same_definition(const Definition& a, const Definition& b) {
    return a.id == b.id && a.name == b.name && a.parameters == b.parameters && a.result == b.result && a.body == b.body;
}

} // namespace

struct ArithmeticPrefix::State {
    State(const Context& context, std::span<const Type> locals)
        : definitions(context.definitions()),
          binders(locals.begin(), locals.end()) {}

    bool matches(const Context& context, std::span<const Type> locals) const {
        return std::ranges::equal(binders, locals) &&
               std::ranges::equal(definitions, context.definitions(), same_definition);
    }

    struct Checkpoint {
        Checkpoint(std::size_t n, const Builder& builder) : count(n), saved(builder) {}

        std::size_t count;
        SavedBuilder saved;
    };

    // How many leading facts of `wanted` this sequence has translated.
    std::size_t shared(const Context& context, std::span<const Type> locals,
                       std::span<const Proposition> wanted) const {
        if (!matches(context, locals)) {
            return 0;
        }
        return static_cast<std::size_t>(std::ranges::mismatch(facts, wanted).in1 - facts.begin());
    }

    // Keep the last full prefix and a bounded tail of intermediate states.
    // Eviction costs replay only. It never changes admission or fuel.
    static constexpr std::size_t stride = 4;
    static constexpr std::size_t capacity = 8;
    void save(const Builder& builder, std::size_t count) {
        if (!points.empty() && points.back().count % stride != 0) {
            points.pop_back();
        }
        if (points.size() == capacity) {
            points.erase(points.begin());
        }
        points.emplace_back(count, builder);
    }

    std::vector<Definition> definitions;
    std::vector<Type> binders;
    std::vector<Proposition> facts;
    std::vector<Checkpoint> points;
};

ArithmeticPrefix::ArithmeticPrefix(CoreLimits limits) : limits_(limits) {}
ArithmeticPrefix::~ArithmeticPrefix() = default;
ArithmeticPrefix::ArithmeticPrefix(ArithmeticPrefix&&) noexcept = default;
ArithmeticPrefix& ArithmeticPrefix::operator=(ArithmeticPrefix&&) noexcept = default;

void ArithmeticPrefix::clear() noexcept {
    state_.reset();
    shelved_.clear();
}

std::expected<ArithmeticSystem, CoreError> ArithmeticPrefix::system(const Context& context,
                                                                    std::span<const Proposition> facts,
                                                                    const Proposition& goal,
                                                                    std::span<const Type> locals) try {
    if (facts.size() > limits_.max_arithmetic_facts ||
        limits_.max_term_depth == std::numeric_limits<std::uint32_t>::max() || facts.empty()) {
        return arithmetic_system(context, facts, goal, limits_, locals);
    }
    // A search alternates between a few sequences. Continue the remembered
    // one that has the most of these facts already.
    for (auto& shelved : shelved_) {
        if (state_ && shelved->shared(context, locals, facts) > state_->shared(context, locals, facts)) {
            std::swap(state_, shelved);
        }
    }
    std::size_t common = 0;
    if (state_ && state_->matches(context, locals)) {
        while (common < facts.size() && common < state_->facts.size() && facts[common] == state_->facts[common]) {
            ++common;
        }
    }

    // Only the equal, previously admitted prefix may skip type checking.
    // Admission of every other fact and the goal precedes any translation.
    for (const Proposition& fact : facts.subspan(common)) {
        if (auto admitted = admit_arithmetic_equality(context, locals, fact, limits_); !admitted) {
            return std::unexpected(admitted.error());
        }
    }
    if (!std::holds_alternative<Falsity>(goal.node)) {
        if (auto admitted = admit_arithmetic_equality(context, locals, goal, limits_); !admitted) {
            return std::unexpected(admitted.error());
        }
    }

    Builder builder(context, locals, limits_);
    // The sequence being left is kept, so a return to it replays nothing.
    // Which sequences are kept costs replay only, like eviction above.
    if (state_ && common < state_->facts.size()) {
        if (shelved_.size() == shelf) {
            shelved_.erase(shelved_.begin());
        }
        shelved_.push_back(common == 0 ? std::move(state_) : std::make_unique<State>(*state_));
    }
    if (common == 0) {
        state_ = std::make_unique<State>(context, locals);
    }
    while (!state_->points.empty() && state_->points.back().count > common) {
        state_->points.pop_back();
    }
    std::size_t done = 0;
    if (!state_->points.empty()) {
        const auto& last = state_->points.back();
        last.saved.restore(builder);
        done = last.count;
    }
    state_->facts.resize(common);
    while (done < facts.size()) {
        if (auto added = builder.fact(facts[done]); !added) {
            return std::unexpected(added.error());
        }
        if (done >= common) {
            state_->facts.push_back(facts[done]);
        }
        ++done;
        if (done % State::stride == 0 || done == facts.size()) {
            state_->save(builder, done);
        }
    }
    if (auto negated = builder.refuted(goal); !negated) {
        return std::unexpected(negated.error());
    }
    return builder.take();
} catch (const std::bad_variant_access&) {
    return arithmetic_system(context, facts, goal, limits_, locals);
}

} // namespace cppl::kernel
