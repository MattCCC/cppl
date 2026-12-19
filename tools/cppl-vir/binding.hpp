#pragma once

#include "cppl/json/json.hpp"
#include "wire.hpp"

#include <map>
#include <optional>
#include <span>
#include <string>
#include <string_view>

namespace cppl::interchange {

struct NativeIdentity {
    std::string target;
    std::string compiler;
    std::map<std::string, std::string> symbols;
};

[[nodiscard]] Output bind_source(std::string_view command, const std::string& code, const std::string& label,
                                 const std::string& metadata, const json::Value& expected, std::string evidence,
                                 std::string_view object, std::span<const std::string> imports,
                                 const std::optional<std::string>& library = std::nullopt);

} // namespace cppl::interchange
