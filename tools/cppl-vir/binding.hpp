#pragma once

#include "cppl/json/json.hpp"
#include "wire.hpp"

#include <cstdint>
#include <map>
#include <optional>
#include <span>
#include <string>
#include <string_view>

namespace cppl::interchange {

enum class NativeRole : std::uint8_t { Definitions, Prototypes };

struct NativeSymbol {
    std::string linkage;
    std::string signature;
};

struct NativeIdentity {
    NativeRole role = NativeRole::Definitions;
    std::string target;
    std::string compiler;
    std::map<std::string, NativeSymbol> symbols;
};

[[nodiscard]] Output ffi_contracts(const std::string& code, const std::string& label, const json::Value& contracts,
                                   bool cpp, std::span<const std::string> imports);

[[nodiscard]] Output bind_source(std::string_view command, const std::string& code, const std::string& label,
                                 const std::string& metadata, const json::Value& expected, std::string evidence,
                                 std::string_view object, std::span<const std::string> imports,
                                 const std::optional<std::string>& library, const std::optional<json::Value>& ffi);

} // namespace cppl::interchange
