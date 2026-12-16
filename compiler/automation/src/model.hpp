#pragma once

#include "candidates.hpp"
#include "counterexample.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <compare>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <span>
#include <variant>
#include <vector>

namespace cppl::automation {

// Three-valued truth: what the evaluation of a proposition established.
// Unknown is never read as either of the others.
enum class Truth : std::uint8_t { False, True, Unknown };

// A part of a quantified variable's value: the variable by its position,
// outermost first, then the projection or the element each step observes.
struct Observation {
    std::size_t binder = 0;
    std::vector<std::uint64_t> path;

    friend auto operator<=>(const Observation&, const Observation&) = default;
};

// An observation with the type of its value, and one whose value is a literal.
struct Place {
    Observation at;
    const kernel::Type* type = nullptr;
};

struct Reading {
    Observation at;
    const kernel::Type* type = nullptr;
    kernel::Term value;
};

// What the quantified variables of a goal are supposed to be while a search
// looks for a counterexample: literals at some observations of them, and
// observations supposed to be others. Evaluation never guesses. A part that
// depends on an observation nothing is supposed of, or that this evaluation
// does not read, makes what contains it unknown, so whatever is found false
// stays false however the rest is chosen.
class Model {
  public:
    // `binders` are the types of the variables, outermost first. They,
    // `literals` and `limits` outlive the model.
    Model(const kernel::Context& context, const std::vector<const kernel::Type*>& binders, const Literals& literals,
          const CounterexampleLimits& limits);

    // What `proposition`, stated under the first `scope` variables, evaluates
    // to. Where that is unknown, `wanted` is the first observation it needed
    // and nothing is supposed of, or nothing where no choice would decide it.
    [[nodiscard]] Truth evaluate(const kernel::Proposition& proposition, std::size_t scope);
    [[nodiscard]] const std::optional<Place>& wanted() const {
        return wanted_;
    }

    // Supposes `value` of `place`, or what makes `equation` hold where that is
    // one literal or one other observation. False where nothing was supposed.
    bool assign(const Place& place, kernel::Wide value);
    bool settle(const kernel::Proposition& equation, std::size_t scope);

    // Everything supposed after `mark` was taken is forgotten by `undo`.
    [[nodiscard]] std::size_t mark() const {
        return trail_.size();
    }
    void undo(std::size_t mark);

    [[nodiscard]] Place variable(std::size_t binder) const {
        return Place{Observation{binder, {}}, binders_[binder]};
    }
    // The observation a term under every variable names where nothing is
    // supposed of it yet, and the term that names one.
    [[nodiscard]] std::optional<Place> unsettled(const kernel::Term& term);
    [[nodiscard]] kernel::Term term_of(const Place& place) const;
    // The literals supposed, by variable and then by path.
    [[nodiscard]] std::vector<Reading> readings() const;

    // Values that comparisons evaluated since `forget_suggestions` set beside
    // an observation, each with its neighbours.
    [[nodiscard]] const std::vector<kernel::Wide>& suggested(const Observation& at) const;
    void forget_suggestions() {
        suggestions_.clear();
    }

    [[nodiscard]] bool exhausted() const {
        return normalizations_ >= limits_.max_normalizations || steps_ >= limits_.max_steps;
    }

  private:
    using Value = std::variant<kernel::Term, Place>;
    using Environment = std::span<const std::optional<Value>>;

    struct Range {
        kernel::Wide least = 0;
        kernel::Wide greatest = 0;
    };

    [[nodiscard]] const kernel::Type* type_at(const Observation& at) const;
    [[nodiscard]] Place resolved(Place place) const;
    [[nodiscard]] bool touched(const Observation& at) const;
    bool bind(const Value& open, const Value& known);

    std::optional<kernel::Term> settled(const Value& value);
    std::optional<Value> value_of(const kernel::Term& term, Environment environment, std::size_t depth);
    std::optional<kernel::Term> literal_of(const kernel::Term& term, Environment environment, std::size_t depth);
    std::optional<Value> projected(const kernel::Projection& projection, Environment environment, std::size_t depth);
    std::optional<Value> element_of(const kernel::Element& element, Environment environment, std::size_t depth);
    std::optional<Value> applied(const kernel::Call& call, Environment environment, std::size_t depth);
    std::optional<Value> computed(const kernel::Term& operation, const std::vector<kernel::Term>& arguments,
                                  Environment environment, std::size_t depth);
    std::optional<Value> folded(const kernel::Term& operation);
    void suggest(const kernel::Term& open, const std::optional<kernel::Term>& known, Environment environment,
                 std::size_t depth);

    Truth truth(const kernel::Proposition& proposition, Environment environment, std::size_t depth);
    Truth same(const Value& left, const Value& right, std::size_t depth);
    Truth quantified(const kernel::Type& binder, const kernel::Proposition& body, Environment environment,
                     bool universal, std::size_t depth);
    void narrow(Range& range, const kernel::IntType& type, const kernel::Proposition& body, Environment environment,
                bool universal, std::size_t depth);
    void tighten(Range& range, const kernel::IntType& type, const kernel::Proposition& leaf, Environment environment,
                 std::size_t depth);

    const kernel::Context& context_;
    const std::vector<const kernel::Type*>& binders_;
    const Literals& literals_;
    const CounterexampleLimits& limits_;
    kernel::CoreLimits core_;
    std::vector<std::optional<Value>> variables_;

    std::map<Observation, kernel::Term> values_;
    std::map<Observation, Place> aliases_;
    std::vector<Observation> trail_;
    std::map<Observation, std::vector<kernel::Wide>> suggestions_;
    std::optional<Place> wanted_;

    std::size_t normalizations_ = 0;
    std::size_t steps_ = 0;
};

} // namespace cppl::automation
