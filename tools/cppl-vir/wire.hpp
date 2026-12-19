#pragma once

#include "cppl/json/json.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/module.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::automation {
class SearchCache;
}

namespace cppl::interchange {

inline constexpr std::size_t module_limit = std::size_t{128} * 1024;
inline constexpr std::size_t package_limit = std::size_t{2} * 1024 * 1024;
inline constexpr std::size_t dependency_limit = 8;
inline constexpr std::size_t bundle_limit = std::size_t{64} * 1024 * 1024;
inline constexpr std::size_t rpc_limit = package_limit * dependency_limit;

struct Error {
    std::string message;
    source::SourceLocation location = {};
};

struct Package {
    json::Value document;
    json::Value input_evidence;
    std::string digest;
    std::map<std::string, std::string> proofs;
};

struct Submission {
    json::Value document;
    vir::Module module;
    std::map<std::string, Package> dependencies;
    // Both forms become Law goals. Keep the requested role for the report.
    std::set<std::string> explicit_obligations;
    // A qualified law mapped to the imported law whose proof it requests.
    std::map<std::string, std::string> reuse;
    // Imported proofs requested by explicit, typed ExactStep applications.
    std::set<std::string> instances;
    std::vector<json::Value> foreign;
};

// The CLI accepts only bytes. No internal IDs, flags or status cross this boundary.
[[nodiscard]] std::expected<Submission, Error> decode(std::string_view input,
                                                      std::span<const std::string> packages = {});
[[nodiscard]] json::Value semantics();
[[nodiscard]] std::string verifier_digest();
[[nodiscard]] std::string fingerprint(const json::Value& value);
[[nodiscard]] json::Value location(const source::SourceLocation& at);

enum class Mode : std::uint8_t { Verify, Pack, Evidence, Bind };

struct Output {
    bool success;
    std::string text;
};

[[nodiscard]] Output verify(const Submission& submission, Mode mode, const std::optional<std::string>& evidence,
                            automation::SearchCache* cache = nullptr);
[[nodiscard]] Output refusal(const Error& error);
[[nodiscard]] Output capabilities();
[[nodiscard]] Output select_exports(const Submission& unit, std::span<const std::string> packages,
                                    std::span<const std::string> selected);
[[nodiscard]] Output dependency_graph(const Submission& unit);
[[nodiscard]] Output bundle(const Submission& unit, std::span<const std::string> packages);
[[nodiscard]] Output verify_archive(const Submission& unit, std::string_view bytes,
                                    const std::optional<std::string>& evidence);
[[nodiscard]] Output replay_bundle(const json::Value& record, std::string_view pin, bool extract);
[[nodiscard]] Output export_goals(const std::string& module, std::string_view bytes);
[[nodiscard]] Output prove_goals(const json::Value& request, std::span<const std::string> proofs,
                                 automation::SearchCache* cache = nullptr);
[[nodiscard]] Output resources(std::string_view bytes, std::string_view evidence);

struct NativeIdentity;
[[nodiscard]] json::Value native_module(const std::string& code, const std::string& file, const json::Value& contracts,
                                        bool cpp, NativeIdentity* identity = nullptr);
[[nodiscard]] json::Value cppl_module(const std::string& code, const std::string& file, const std::string& name);
[[nodiscard]] vir::Module archive_module(const std::string& code, const std::string& file);

} // namespace cppl::interchange
