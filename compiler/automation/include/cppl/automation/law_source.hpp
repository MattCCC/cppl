#pragma once

#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"

#include <vector>

namespace cppl::automation {

// Evidence other translation units recorded for the laws they proved, offered
// for a law this unit states and has no proof of (SPEC.md TU-004, LAW-007).
//
// A source proves nothing. `verify` puts each candidate to the kernel for the
// law as this unit states it, under the definitions this unit has, and one the
// kernel refuses leaves the law as it was. An implementation is therefore
// trusted for nothing: the law is PROVEN here because this kernel accepted it
// here, and rests on no other unit.
class LawSource {
  public:
    LawSource() = default;
    LawSource(const LawSource&) = delete;
    LawSource& operator=(const LawSource&) = delete;
    LawSource(LawSource&&) = delete;
    LawSource& operator=(LawSource&&) = delete;
    virtual ~LawSource() = default;

    // What other units recorded for a law stating `goal` under `context`, in
    // the order to try it. Each candidate rests on no premise.
    [[nodiscard]] virtual std::vector<Evidence> candidates(const kernel::Context& context,
                                                           const kernel::Proposition& goal) const = 0;
};

} // namespace cppl::automation
