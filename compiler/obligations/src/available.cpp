#include "available.hpp"

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"

#include <cstddef>
#include <cstdint>
#include <deque>
#include <limits>
#include <optional>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

Available::Available(const std::deque<Supposed>& supposed, std::size_t binders) {
    for (std::size_t position = supposed.size(); position > 0; --position) {
        const Supposed& entry = supposed[position - 1];
        const kernel::Proposition* proposition = &entry.proposition;
        if (entry.binders != binders) {
            proposition = &shifted_.emplace_back(
                kernel::shift(entry.proposition, static_cast<std::uint32_t>(binders - entry.binders)));
        }
        reachable({proposition, Reached::Supposed, supposed.size() - position, 0});
    }
    chain();
}

std::optional<std::size_t> Available::find(const kernel::Proposition& proposition, std::size_t from) const {
    for (std::size_t index = from; index < entries_.size(); ++index) {
        if (*entries_[index].proposition == proposition) {
            return index;
        }
    }
    return std::nullopt;
}

kernel::ProofTerm Available::evidence(std::size_t index) const {
    const Entry& entry = entries_[index];
    switch (entry.reached) {
        case Reached::Supposed:
            return kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{static_cast<std::uint32_t>(entry.from)});
        case Reached::Left:
        case Reached::Right:
            return kernel::ProofTerm::conjunction_elimination(*entries_[entry.from].proposition, evidence(entry.from),
                                                              entry.reached == Reached::Right);
        case Reached::Concluded:
            break;
    }
    return kernel::ProofTerm::implication_elimination(*entries_[entry.from].proposition, evidence(entry.from),
                                                      evidence(entry.premise));
}

void Available::reachable(const Entry& entry) {
    const std::size_t index = entries_.size();
    entries_.push_back(entry);
    if (const auto* conjunction = std::get_if<kernel::And>(&entry.proposition->node)) {
        reachable({&*conjunction->left, Reached::Left, index, 0});
        reachable({&*conjunction->right, Reached::Right, index, 0});
    }
}

void Available::chain() {
    // How many entries each implication has been looked for among, or all
    // there will ever be once it is used.
    constexpr std::size_t kUsed = std::numeric_limits<std::size_t>::max();
    std::vector<std::size_t> searched(entries_.size(), 0);
    for (bool progress = true; progress;) {
        progress = false;
        for (std::size_t index = 0; index < entries_.size(); ++index) {
            searched.resize(entries_.size(), 0);
            const auto* implication = std::get_if<kernel::Implies>(&entries_[index].proposition->node);
            if (implication == nullptr || searched[index] == kUsed) {
                continue;
            }
            const auto premise = find(*implication->premise, searched[index]);
            if (!premise) {
                searched[index] = entries_.size();
                continue;
            }
            searched[index] = kUsed;
            reachable({&*implication->conclusion, Reached::Concluded, index, *premise});
            progress = true;
        }
    }
}

} // namespace cppl::obligations::detail
