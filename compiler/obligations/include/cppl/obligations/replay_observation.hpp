#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"

#include <cstdlib>
#include <string>
#include <string_view>

namespace cppl::obligations {

inline void observe_auxiliary_check(const Program& program, std::string_view origin, const kernel::Context& context,
                                    const kernel::Proposition& goal, const kernel::ProofTerm& proof,
                                    const source::SourceLocation& location, bool accepted) {
    // NOLINTNEXTLINE(concurrency-mt-unsafe): nothing in this program writes the environment.
    if (std::getenv("CPPL_REPLAY_CAPTURE_DIR") != nullptr)
        program.replay_auxiliary_checks.push_back(
            {context.definitions(), std::string(origin), goal, proof, location, accepted});
}

} // namespace cppl::obligations
