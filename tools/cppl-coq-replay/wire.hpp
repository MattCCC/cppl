#pragma once

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace cppl::replay {
inline constexpr std::size_t kMaxWireBytes = std::size_t{128} << 20U;
// Serialization is not acceptance. It does not call Context::define or check.
[[nodiscard]] std::string document(const artifact::EvidenceDocument& d);
// Exact framing shared by the independent observation ledger and batch writer.
// The context includes the opening (L of the obligations list, no claims.
[[nodiscard]] std::string document_context(const artifact::EvidenceDocument& d);
[[nodiscard]] std::string document_obligation(const artifact::EvidenceObligation& o);
[[nodiscard]] std::string certificate(const kernel::ArithmeticSystem& system, const kernel::ArithmeticCertificate& c);
[[nodiscard]] std::string terms(const kernel::Context& context, const std::vector<kernel::Type>& locals,
                                const kernel::Term& input, const kernel::Proposition& proposition,
                                const kernel::Term& argument, std::uint32_t cutoff,
                                const std::optional<kernel::Type>& typed, const std::optional<kernel::Term>& normal,
                                const kernel::Term& instantiated, const kernel::Proposition& instantiated_prop,
                                const kernel::Term& shifted, const kernel::Proposition& shifted_prop);
// Private test vocabulary. These serialize native test observations only.
[[nodiscard]] std::string type_case(const kernel::Type& type, bool supported);
[[nodiscard]] std::string order_case(const kernel::Term& a, const kernel::Term& b, std::uint32_t order);
[[nodiscard]] std::string normalization_case(const kernel::Context& context, const kernel::Term& input,
                                             const std::optional<kernel::Term>& normal);
[[nodiscard]] std::string system_case(const kernel::Context& context, const std::vector<kernel::Type>& locals,
                                      const std::vector<kernel::Proposition>& facts, const kernel::Proposition& goal,
                                      const std::optional<kernel::ArithmeticSystem>& expected);
} // namespace cppl::replay
