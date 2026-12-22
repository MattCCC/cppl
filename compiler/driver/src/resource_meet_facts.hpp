#pragma once

// The facts the resource certificate producer keeps where routes meet
// (SPEC.md MEM-061), as the compile's gate puts them to the logical kernel:
// the oracle that decides which candidate facts a route entails, and the
// part of a refusal that names the loop whose head did not keep the fact an
// unproven obligation needed. Neither is trusted: every fact kept is owed by
// each route that does not hold it as it is, and the gate proves it, or
// refuses, like every other obligation of the certificate.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/program.hpp"

#include <string>

namespace cppl::driver::detail {

// Whether the kernel checks the proof automation proposes for a goal, in
// `context`, which must outlive the oracle.
[[nodiscard]] obligations::Entailment kernel_entailment(const kernel::Context& context);

// Where an obligation of `produced` the kernel did not prove would follow from
// a fact a meet of `function` gave up, the meet, the fact and the route that
// did not bring it: "; the loop at ... does not keep ...". Otherwise empty.
// Diagnostic text only.
[[nodiscard]] std::string unkept_fact(const clangbridge::ResourceProgram& lowered, const resource::Function& function,
                                      const obligations::ProducedCertificate& produced,
                                      const obligations::Entailment& entails);

} // namespace cppl::driver::detail
