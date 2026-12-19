#include "cppl/json/json.hpp"
#include "cppl/vir/archive.hpp"
#include "decode.hpp"
#include "wire.hpp"

#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::interchange {
namespace {
using detail::field;
using detail::require;
using json::Object;
using json::Value;
} // namespace

// Never lower a raw archive into obligations. Reconstruct the resolved
// module from the frontend request and its exact, checked dependency graph.
Output verify_archive(const Submission& unit, std::string_view bytes, const std::optional<std::string>& evidence) {
    auto parsed = vir::deserialize(bytes);
    if (!parsed)
        return refusal({parsed.error()});
    const auto fresh = vir::serialize(unit.module);
    const auto canonical = vir::serialize(*parsed);
    if (!canonical || !fresh || canonical->bytes != bytes || fresh->bytes != bytes)
        return refusal({"archive does not match the resolved module"});
    return verify(unit, evidence ? Mode::Bind : Mode::Verify, evidence);
}

Output bundle(const Submission& unit, std::span<const std::string> packages) {
    const auto serialized = vir::serialize(unit.module);
    if (!serialized)
        return refusal({serialized.error()});
    auto evidence = verify(unit, Mode::Evidence, std::nullopt);
    if (!evidence.success)
        return evidence;
    require(evidence.text.size() <= bundle_limit / 4, "bundle evidence exceeds budget");
    Object providers;
    for (const auto& text : packages) {
        auto package = detail::parse(text, package_limit);
        const auto name = field(field(package, "document"), "module").as_string();
        providers.emplace_back(name, std::move(package));
    }
    Value record = Object{{"format", "cppl-vir-bundle-2"}, {"verifier", verifier_digest()},
                          {"document", unit.document},     {"providers", std::move(providers)},
                          {"archive", serialized->bytes},  {"evidence", std::move(evidence.text)}};
    record.set("digest", fingerprint(record));
    auto text = detail::canonical(record).dump();
    require(text.size() < bundle_limit, "bundle exceeds transport bound");
    return {true, std::move(text)};
}

Output replay_bundle(const Value& record, std::string_view pin, bool extract) {
    detail::fields(record, {"format", "verifier", "document", "providers", "archive", "evidence", "digest"});
    require(field(record, "format").as_string() == "cppl-vir-bundle-2" &&
                field(record, "verifier").as_string() == verifier_digest(),
            "incompatible VIR bundle");
    Object payload;
    for (const auto& item : record.as_object())
        if (item.first != "digest")
            payload.push_back(item);
    const auto digest = fingerprint(payload);
    require(digest == field(record, "digest").as_string() && (pin.empty() || digest == pin), "bundle digest mismatch");
    std::vector<std::string> packages;
    for (const auto& [name, provider] : field(record, "providers").as_object()) {
        require(name == field(field(provider, "document"), "module").as_string() && packages.size() < dependency_limit,
                "invalid bundle provider inventory");
        packages.push_back(provider.dump());
    }
    const auto document = field(record, "document").dump();
    const auto unit = decode(document, packages);
    if (!unit)
        return refusal(unit.error());
    const auto& evidence = field(record, "evidence").as_string();
    require(evidence.size() <= bundle_limit / 4, "bundle evidence exceeds budget");
    auto result = verify_archive(*unit, field(record, "archive").as_string(), evidence);
    if (extract && result.success)
        return {true, document};
    return result;
}
} // namespace cppl::interchange
