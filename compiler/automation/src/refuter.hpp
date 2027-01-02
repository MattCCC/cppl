#pragma once

#include "cppl/kernel/arithmetic_prefix.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <deque>
#include <expected>
#include <limits>
#include <map>
#include <optional>
#include <span>
#include <unordered_map>
#include <utility>
#include <vector>

namespace cppl::automation {

// Linear arithmetic as the strategies of one goal's search ask it. They meet
// the same facts and goal many times over, in every pass and under every case
// that adds nothing arithmetic reads, so each question is searched once and its
// answer kept. Values of the binders that answered one question by making its
// facts hold and its goal fail are tried on the next, which needs no search
// where they do the same: neither does a goal of any other form that fails
// where its premises hold, since it has no proof.
class Refuter {
  public:
    // `refutations` is how many systems the search may put to the refutation
    // search (`Effort`, evidence.hpp); asked for one more, it gives up.
    explicit Refuter(const kernel::Context& context, std::size_t refutations = std::numeric_limits<std::size_t>::max())
        : context_(context),
          refutations_left_(refutations) {}

    [[nodiscard]] const kernel::Context& context() const {
        return context_;
    }

    // The normal form of `term` under the default limits, or why it has none.
    // The strategies ask for the same terms over and over, and the context
    // does not change while one goal is searched, so each is normalized once.
    [[nodiscard]] std::expected<kernel::Term, kernel::CoreError> normal(const kernel::Term& term);

    // The system `facts` and the negation of `goal` state under `binders`,
    // as the kernel's `arithmetic_system` gives it under the default limits.
    // It shares the translation of leading facts with the questions before
    // it, and counts nothing towards the bounds of the search.
    [[nodiscard]] std::expected<kernel::ArithmeticSystem, kernel::CoreError> system(
        std::span<const kernel::Type> binders, std::span<const kernel::Proposition> facts,
        const kernel::Proposition& goal);

    // A certificate that `facts` and the negation of `goal`, stated under
    // `binders`, have no integer solution, or nothing.
    [[nodiscard]] std::optional<kernel::ArithmeticCertificate> refute(std::span<const kernel::Type> binders,
                                                                      std::span<const kernel::Proposition> facts,
                                                                      const kernel::Proposition& goal);

    // A certificate over only those of the facts asked about that it needs:
    // their positions, in order.
    struct Step {
        std::vector<std::size_t> facts;
        kernel::ArithmeticCertificate certificate;
    };
    [[nodiscard]] std::optional<Step> step(std::span<const kernel::Type> binders,
                                           std::span<const kernel::Proposition> facts, const kernel::Proposition& goal);

    // How many constraints and disjunctions the system of `facts` states.
    // Systems that share their first facts share what those state, so one
    // prefix is asked about many times over.
    struct Extent {
        std::size_t constraints = 0;
        std::size_t disjunctions = 0;
    };
    [[nodiscard]] std::optional<Extent> extent(std::span<const kernel::Type> binders,
                                               std::span<const kernel::Proposition> facts);

    // Whether `goal` is false and every one of `premises` true at values met
    // for `binders`, so that the kernel accepts no proof of it under them.
    // False says nothing: few values are tried.
    [[nodiscard]] bool fails(std::span<const kernel::Type> binders, std::span<const kernel::Proposition> premises,
                             const kernel::Proposition& goal);

    // Records that the goal the whole search is for fails at some values, or
    // that its search reached a bound, which ends every strategy for it.
    void give_up() {
        given_up_ = true;
    }
    // Records that the search is about to copy `nodes` nodes of propositions.
    // Past `kMaxSearchedNodes` (evidence_size.hpp) it gives up.
    void charge(std::size_t nodes);
    [[nodiscard]] bool given_up() const {
        return given_up_;
    }

    // An existential whose instance no witness candidate proved, the
    // candidates tried, and how deep in the search it stood. A diagnostic
    // only: finding no witness proves nothing (SPEC.md EXISTS-003).
    struct WitnessesTried {
        kernel::Type binder;
        std::vector<kernel::Term> candidates;
        std::size_t depth = 0;
        std::size_t untried = 0;
    };
    // Records a failed witness search, keeping the outermost one met; of
    // those at one depth, the latest.
    void witnesses_tried(kernel::Type binder, std::vector<kernel::Term> candidates, std::size_t depth,
                         std::size_t untried = 0) {
        if (!witnesses_ || depth <= witnesses_->depth)
            witnesses_ = WitnessesTried{std::move(binder), std::move(candidates), depth, untried};
    }
    [[nodiscard]] const std::optional<WitnessesTried>& witnesses() const {
        return witnesses_;
    }

  private:
    struct Hash {
        std::size_t operator()(const kernel::Proposition& proposition) const;
    };

    // A value for each binder that is an integer, outermost first, and what
    // propositions, by number, evaluate to at them; nothing for one that does
    // not evaluate.
    struct Valuation {
        std::vector<std::optional<kernel::Term>> values;
        std::unordered_map<std::uint32_t, std::optional<bool>> truths;
        // Integer observations indexed by de Bruijn variable and field.
        std::map<std::pair<std::size_t, std::size_t>, kernel::Term> fields{};
        [[nodiscard]] kernel::Term at(kernel::Term term) const;
        void sample(const kernel::Context& context, std::span<const kernel::Type> binders,
                    const kernel::Proposition& premise);
    };

    // A list of binders a question was stated under, and the latest valuations
    // met there.
    struct Scope {
        std::vector<kernel::Type> binders;
        std::deque<Valuation> valuations;
    };

    // A system and the question it states.
    struct Stated {
        std::vector<std::size_t> question;
        std::expected<kernel::ArithmeticSystem, kernel::CoreError> system;
    };

    // Forgets everything kept once it reaches its bounds.
    void bound();
    // The number of `proposition`, one for all equal to it.
    std::uint32_t numbered(const kernel::Proposition& proposition);
    // The scope of `binders`, then the numbers of `goal` and of each fact.
    std::vector<std::size_t> question_of(std::span<const kernel::Type> binders,
                                         std::span<const kernel::Proposition> facts, const kernel::Proposition& goal);
    // Counts the nodes of a question about to be stated; false once the goal's
    // search has stated `kMaxStatedNodes` (evidence_size.hpp) and gives up.
    bool state(std::span<const kernel::Proposition> facts, const kernel::Proposition& goal);
    const std::expected<kernel::ArithmeticSystem, kernel::CoreError>& stated(std::vector<std::size_t> question,
                                                                             std::span<const kernel::Type> binders,
                                                                             std::span<const kernel::Proposition> facts,
                                                                             const kernel::Proposition& goal);
    // The position of the scope of `binders` among those met.
    std::size_t scope_of(std::span<const kernel::Type> binders);

    std::optional<bool> truth(Valuation& valuation, const kernel::Proposition& proposition);
    // Whether every fact holds and `goal` fails at a valuation met in `scope`.
    bool falsified(Scope& scope, std::span<const kernel::Proposition> facts, const kernel::Proposition& goal);

    const kernel::Context& context_;
    std::unordered_map<kernel::Proposition, std::uint32_t, Hash> numbers_;
    // The nodes the propositions numbered hold.
    std::size_t numbered_nodes_ = 0;
    std::vector<Scope> scopes_;
    // The answers given, by the scope, the goal and the facts in order.
    std::map<std::vector<std::size_t>, std::optional<kernel::ArithmeticCertificate>> answered_;
    // The extents given, by the scope, `False` and the facts in order.
    std::map<std::vector<std::size_t>, std::optional<Extent>> extents_;
    // The steps given, kept as the answers are.
    std::map<std::vector<std::size_t>, Step> steps_;
    std::optional<Stated> stated_;
    kernel::ArithmeticPrefix prefix_;
    struct TermOrder {
        bool operator()(const kernel::Term& lhs, const kernel::Term& rhs) const;
    };
    // The normal forms given, by their term.
    std::map<kernel::Term, std::expected<kernel::Term, kernel::CoreError>, TermOrder> normals_;
    std::size_t searched_nodes_ = 0;
    std::size_t stated_nodes_ = 0;
    std::size_t refutations_left_;
    bool given_up_ = false;
    std::optional<WitnessesTried> witnesses_;
};

} // namespace cppl::automation
