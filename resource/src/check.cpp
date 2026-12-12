#include "cppl/resource/check.hpp"

#include "cppl/kernel/proposition.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <span>
#include <string>

namespace cppl::resource {

// The rules are not implemented yet: every certificate is refused, by name,
// until they are (MEM-021; RFC 0031 MSP-055).
namespace {
constexpr const char* kNotImplemented = "MEM-021: the resource certificate checker is not implemented yet";
} // namespace

kernel::Proposition closure(const Function& function, std::span<const kernel::Proposition> context,
                            const kernel::Proposition& owed) {
    kernel::Proposition result = owed;
    for (std::size_t index = context.size(); index > 0; --index) {
        result = kernel::Proposition::implication(context[index - 1], std::move(result));
    }
    for (const auto& type : function.logical) {
        result = kernel::Proposition::for_all(type, std::move(result));
    }
    return result;
}

Verdict check(const Certificate& /*certificate*/, const Evidence& /*evidence*/, std::span<const Summary> /*catalog*/) {
    return Verdict{Assurance::Rejected, {}, kNotImplemented};
}

std::expected<NodeDerivation, std::string> derive_node(const Certificate& /*certificate*/, std::size_t /*function*/,
                                                       std::uint32_t /*node*/, const NodeProof& /*proof*/) {
    return std::unexpected(kNotImplemented);
}

std::expected<EdgeDerivation, std::string> derive_edge(const Function& /*function*/, const NodeState& /*from*/,
                                                       std::span<const GhostStep> /*steps*/) {
    return std::unexpected(kNotImplemented);
}

std::expected<std::vector<kernel::Proposition>, std::string> arrive(const NodeState& /*arrived*/,
                                                                    const NodeState& /*target*/) {
    return std::unexpected(kNotImplemented);
}

} // namespace cppl::resource
