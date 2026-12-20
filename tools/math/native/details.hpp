#pragma once
#include "cppl/json/json.hpp"
#include "io.hpp"

#include <map>
#include <string>
namespace math {
using Fields = std::map<string, string>;
Fields hashes(const Path& file);
Fields metadata(const Path& dir);
cppl::json::Value bind_details(const string& syntax, const string& slots);
} // namespace math
