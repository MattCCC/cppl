#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"

#include <string_view>

namespace cppl::obligations {

// Available only in the instrumented build. Each call records one original
// judgment even if the caller never submits a program to automation::verify.
void observe_written_check(const kernel::Context& context, const WrittenProof& proof, bool accepted);
void observe_auxiliary_check(std::string_view origin, const kernel::Context& context, const kernel::Proposition& goal,
                             const kernel::ProofTerm& proof, const source::SourceLocation& location, bool accepted);

} // namespace cppl::obligations
