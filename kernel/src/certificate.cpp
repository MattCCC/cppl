#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/linear_arithmetic.hpp"
#include "cppl/kernel/ordered_table.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel {
namespace {

using detail::add;
using detail::multiply;

// Checks a certificate against the constraints standing at each node: the
// system's own, and those the splits and cases above the node added.
class Checker {
  public:
    Checker(const ArithmeticSystem& system, const CoreLimits& limits)
        : system_(system),
          limits_(limits),
          active_(system.constraints) {}

    std::expected<void, std::string> check(const ArithmeticCertificate& certificate, std::uint32_t depth) {
        if (nodes_ >= limits_.max_certificate_nodes) {
            return std::unexpected("the certificate has more than " + std::to_string(limits_.max_certificate_nodes) +
                                   " nodes");
        }
        ++nodes_;
        if (depth > limits_.max_term_depth) {
            return std::unexpected("the certificate nests deeper than the core allows");
        }

        if (const auto* sum = std::get_if<FarkasSum>(&certificate.node)) {
            return contradiction(*sum);
        }

        if (const auto* split = std::get_if<IntegerSplit>(&certificate.node)) {
            LinearConstraint form;
            form.constant = split->constant;
            for (std::size_t index = 0; index < split->terms.size(); ++index) {
                const auto& [variable, coefficient] = split->terms[index];
                if (variable >= system_.variables.size() || coefficient == 0 ||
                    (index > 0 && variable <= split->terms[index - 1].first)) {
                    return std::unexpected("a split names its variables in increasing order, each once, each "
                                           "with a nonzero coefficient");
                }
                form.terms.emplace_back(variable, Wide{coefficient});
            }
            // form <= 0, or form >= 1, which is -form + 1 <= 0.
            LinearConstraint opposite;
            for (const auto& [variable, coefficient] : form.terms) {
                opposite.terms.emplace_back(variable, -coefficient);
            }
            opposite.constant = -form.constant;
            if (!add(opposite.constant, 1)) {
                return std::unexpected("a split constant overflows the core's integers");
            }
            if (auto below = descend(std::move(form), *split->at_most_zero, depth); !below) {
                return below;
            }
            return descend(std::move(opposite), *split->at_least_one, depth);
        }

        const auto& cases = std::get<DisjunctionCases>(certificate.node);
        if (cases.disjunction >= system_.disjunctions.size()) {
            return std::unexpected("the certificate names a disjunction the system does not have");
        }
        const auto& members = system_.disjunctions[cases.disjunction];
        if (auto first = descend(members[0], *cases.first, depth); !first) {
            return first;
        }
        return descend(members[1], *cases.second, depth);
    }

  private:
    std::expected<void, std::string> descend(LinearConstraint added, const ArithmeticCertificate& certificate,
                                             std::uint32_t depth) {
        if (depth == std::numeric_limits<std::uint32_t>::max()) {
            return std::unexpected("the certificate depth cannot be incremented");
        }
        active_.push_back(std::move(added));
        auto result = check(certificate, depth + 1);
        active_.pop_back();
        return result;
    }

    // The multiples are summed here, and the sum must leave no variable and a
    // positive constant: then the constraints cannot all hold.
    std::expected<void, std::string> contradiction(const FarkasSum& sum) {
        if (sum.multipliers.empty()) {
            return std::unexpected("a contradiction must combine at least one constraint");
        }
        detail::OrderedTable<std::uint32_t, Wide> coefficients;
        Wide constant = 0;
        for (std::size_t index = 0; index < sum.multipliers.size(); ++index) {
            const auto& [position, multiplier] = sum.multipliers[index];
            if (position >= active_.size() || multiplier <= 0 ||
                (index > 0 && position <= sum.multipliers[index - 1].first)) {
                return std::unexpected("a contradiction names standing constraints in increasing order, each once, "
                                       "each with a positive multiplier");
            }
            const LinearConstraint& constraint = active_[position];
            for (const auto& [variable, coefficient] : constraint.terms) {
                Wide scaled = 0;
                if (!multiply(coefficient, multiplier, scaled)) {
                    return std::unexpected("the combination overflows the core's integers");
                }
                Wide& value = coefficients[variable];
                if (!add(value, scaled)) {
                    return std::unexpected("the combination overflows the core's integers");
                }
            }
            Wide scaled = 0;
            if (!multiply(constraint.constant, multiplier, scaled) || !add(constant, scaled)) {
                return std::unexpected("the combination overflows the core's integers");
            }
        }
        for (const auto& [variable, coefficient] : coefficients) {
            if (coefficient != 0) {
                return std::unexpected("the combination leaves variable " + std::to_string(variable) + " standing");
            }
        }
        if (constant <= 0) {
            return std::unexpected("the combination sums to a constant that is not positive, which is no "
                                   "contradiction");
        }
        return {};
    }

    const ArithmeticSystem& system_;
    const CoreLimits& limits_;
    std::vector<LinearConstraint> active_;
    std::size_t nodes_ = 0;
};

} // namespace

std::expected<void, std::string> refutes(const ArithmeticSystem& system, const ArithmeticCertificate& certificate,
                                         const CoreLimits& limits) try {
    Checker checker(system, limits);
    return checker.check(certificate, 0);
} catch (const InvalidBoxAccess&) {
    return std::unexpected("empty recursive certificate value");
}

} // namespace cppl::kernel
