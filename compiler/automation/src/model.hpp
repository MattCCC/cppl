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
    // `at.path` as the source counts it: the key of a collection where a step
    // is one, and the position of any other.
    std::vector<kernel::Wide> written = {};
};

// Every integer between two a quantifier was evaluated at, both ends within. An
// end that nothing bounds is left out.
struct Region {
    std::optional<kernel::Wide> least;
    std::optional<kernel::Wide> greatest;
};

// What the quantified variables of a goal are supposed to be while a search
// looks for a counterexample: literals at some observations of them, and
// observations supposed to be others. Evaluation never guesses. A part that
// depends on an observation nothing is supposed of, or that this evaluation
// does not read, makes what contains it unknown, so whatever is found false
// stays false however the rest is chosen.
//
// A mathematical collection is observed at keys, and its membership test at one
// nothing is supposed of is an observation like any other until the model is
// closed: then no collection holds such a key, so each is finite and what a
// quantifier over every key states of it can be evaluated.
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

    // Whether some variable holds a mathematical collection.
    [[nodiscard]] bool tabled() const {
        return tabled_;
    }
    void close(bool closed) {
        closed_ = closed;
    }
    // Whether `at` is whether a set or a map holds one key.
    [[nodiscard]] bool is_membership(const Observation& at) const;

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
    using Value = std::variant<kernel::Term, Place, Region>;
    using Environment = std::span<const std::optional<Value>>;

    struct Range {
        kernel::Wide least = 0;
        kernel::Wide greatest = 0;
    };

    [[nodiscard]] const kernel::Type* type_at(const Observation& at) const;
    [[nodiscard]] std::vector<kernel::Wide> written(const Observation& at) const;
    [[nodiscard]] bool is_membership_table(const Observation& at) const;
    [[nodiscard]] bool supposed_within(const Observation& table, const Region& keys) const;
    std::uint64_t step_of(kernel::Wide key);
    [[nodiscard]] Place resolved(Place place) const;
    [[nodiscard]] bool touched(const Observation& at) const;
    bool bind(const Value& open, const Value& known);

    std::optional<kernel::Term> settled(const Value& value);
    std::optional<Value> value_of(const kernel::Term& term, Environment environment, std::size_t depth);
    std::optional<kernel::Term> literal_of(const kernel::Term& term, Environment environment, std::size_t depth);
    std::optional<Value> projected(const kernel::Projection& projection, Environment environment, std::size_t depth);
    std::optional<Value> element_of(const kernel::Element& element, Environment environment, std::size_t depth);
    std::optional<Value> entry_of(const Place& table, const kernel::Term& key, Environment environment,
                                  std::size_t depth);
    std::optional<Value> applied(const kernel::Call& call, Environment environment, std::size_t depth);
    std::optional<Value> computed(const kernel::Term& operation, const std::vector<kernel::Term>& arguments,
                                  Environment environment, std::size_t depth);
    std::optional<Value> folded(const kernel::Term& operation);
    std::optional<Region> region_of(const Value& value);
    bool over_region(const kernel::Prim& operation, Environment environment, std::size_t depth,
                     std::optional<Value>& result);
    void suggest(const kernel::Term& open, const std::optional<kernel::Term>& known, Environment environment,
                 std::size_t depth);

    Truth truth(const kernel::Proposition& proposition, Environment environment, std::size_t depth);
    Truth same(const Value& left, const Value& right, std::size_t depth);
    Truth quantified(const kernel::Type& binder, const kernel::Proposition& body, Environment environment,
                     bool universal, std::size_t depth);
    Truth supported(const kernel::Exists& existential, Environment environment, std::size_t depth);
    bool gather(std::vector<kernel::Wide>& points, const Range& range, Environment environment) const;
    [[nodiscard]] static std::vector<Region> regions(const std::vector<kernel::Wide>& points, const Range& range,
                                                     const kernel::IntType& type);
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
    // The keys observed of collections, each a step of a path by its position.
    std::vector<kernel::Wide> keys_;
    // The types of the witnesses being evaluated, as variables after the last.
    std::vector<const kernel::Type*> witnesses_;
    std::size_t regions_ = 0;
    bool tabled_ = false;
    bool closed_ = false;

    std::size_t normalizations_ = 0;
    std::size_t steps_ = 0;
};

} // namespace cppl::automation
