#pragma once

#include "cppl/source/digest.hpp"
#include "cppl/vir/module.hpp"

#include <cstddef>
#include <expected>
#include <string>
#include <string_view>

namespace cppl::vir {

// A lossless, versioned record of a whole Module. This is a structural
// transport only. A decoded module has no authority to supply facts,
// permissions, executable bindings or proof results (TCB-VIR-004/005).
inline constexpr std::size_t kMaxArchiveBytes = std::size_t{16} << 20;
inline constexpr std::size_t kMaxArchiveDepth = 64;

struct Archive {
    std::string bytes;
    source::Digest digest;
};

[[nodiscard]] std::expected<Archive, std::string> serialize(const Module& module);
[[nodiscard]] std::expected<Module, std::string> deserialize(std::string_view archive);
[[nodiscard]] std::expected<source::Digest, std::string> module_digest(const Module& module);

} // namespace cppl::vir
