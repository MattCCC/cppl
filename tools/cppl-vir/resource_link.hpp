#pragma once

#include "cppl/json/json.hpp"
#include "cppl/resource/certificate.hpp"
#include "wire.hpp"

#include <span>
#include <string>
#include <string_view>

namespace cppl::interchange {

struct ResourceInput {
    std::string certificate;
    std::string evidence;
};

struct ResourceUnit {
    resource::Certificate certificate;
    json::Value report;
    std::string definitions;
};

[[nodiscard]] ResourceUnit replay_resources(std::string_view bytes, std::string_view evidence);
[[nodiscard]] Output resource_exports(std::string_view bytes, std::string_view evidence);
[[nodiscard]] Output verify_unit(const json::Value& input);
[[nodiscard]] Output link_resources(const json::Value& request, std::span<const ResourceInput> inputs);

} // namespace cppl::interchange
