#include "wire.hpp"

#include "cppl/json/json.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/verifier_semantics.hpp"
#include "cppl/vir/structure.hpp"
#include "decode.hpp"

#include <algorithm>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <initializer_list>
#include <map>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>

namespace cppl::interchange {

using json::Value;

std::string verifier_digest() {
    const auto core = source::Digest{driver::kVerifierSemanticsDigest}.to_hex();
    return source::hash_bytes("cppl-vir-verifier-v1\n" + core + "\n" CPPL_VIR_PROFILE_DIGEST).to_hex();
}

Value semantics() {
    return json::Object{{"abnormalExit", "none"},
                        {"effects", "none"},
                        {"evaluation", "pure-selected-branch"},
                        {"floating", "ieee754-rne"},
                        {"implementationDefined", "resolved"},
                        {"integers", "Z-N-fixed-width"},
                        {"lifetime", "values-only"},
                        {"memory", "none"},
                        {"nullability", "no-references"},
                        {"ownership", "none"},
                        {"signedOverflow", "undefined"},
                        {"undefinedBehavior", "prove-defined"},
                        {"unsignedOverflow", "modulo"}};
}

std::string fingerprint(const Value& value) {
    return source::hash_bytes(detail::canonical(value).dump()).to_hex();
}

Value location(const source::SourceLocation& at) {
    return json::Array{at.file, std::to_string(at.line), std::to_string(at.column)};
}

namespace detail {

void require(bool valid, std::string_view message) {
    if (!valid)
        throw json::Error(std::string(message));
}

const Value& field(const Value& object, const std::string& name) {
    const auto* value = object.find(name);
    if (!value)
        throw json::Error("missing field " + name);
    return *value;
}

void fields(const Value& object, std::initializer_list<std::string_view> names) {
    require(object.as_object().size() == names.size(), "missing or unexpected field");
    for (const auto name : names)
        static_cast<void>(field(object, std::string(name)));
}

static bool printable(std::string_view text) {
    return std::ranges::all_of(text, [](char c) { return c >= ' ' && c <= '~'; });
}

// Objects have one spelling independent of field order. Arrays (including
// declarations and operands) are ordered. Never round an integer through JSON.
Value canonical(const Value& input) {
    if (input.is_object()) {
        require(input.as_object().size() <= 64, "too many object fields");
        json::Object out;
        for (const auto& [key, value] : input.as_object()) {
            require(key.size() <= 160 && printable(key), "invalid object key");
            out.emplace_back(key, canonical(value));
        }
        std::ranges::sort(out, {}, &json::Object::value_type::first);
        require(std::ranges::adjacent_find(out, {}, &json::Object::value_type::first) == out.end(),
                "duplicate object key");
        return out;
    }
    if (input.is_array()) {
        require(input.as_array().size() <= 64, "too many array entries");
        json::Array out;
        for (const auto& entry : input.as_array())
            out.push_back(canonical(entry));
        return out;
    }
    require(!input.is_number(), "decimal values must be strings");
    if (input.is_string()) {
        const auto& text = input.as_string();
        require(std::ranges::all_of(text, [](char c) { return (c >= ' ' && c <= '~') || c == '\n'; }),
                "wire strings must be ASCII");
    }
    return input;
}

Value parse(std::string_view text, std::size_t limit) {
    require(!text.empty() && text.size() <= limit, "empty or oversized input");
    return canonical(json::parse(text));
}

std::string identifier(const Value& value) {
    const auto& text = value.as_string();
    constexpr std::string_view letters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_";
    require(!text.empty() && text.size() <= 64 && letters.contains(text.front()) &&
                text.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789") ==
                    std::string::npos,
            "invalid identifier");
    return text;
}

static std::uint32_t coordinate(const Value& value) {
    const auto& text = value.as_string();
    std::uint32_t number = 0;
    const auto parsed = std::from_chars(text.data(), text.data() + text.size(), number);
    require(parsed.ec == std::errc{} && number != 0 && text == std::to_string(number), "invalid source coordinate");
    return number;
}

source::SourceLocation position(const Value& value) {
    const auto& items = value.as_array();
    require(items.size() == 3, "expected [file,line,column]");
    const auto& file = items.front().as_string();
    require(!file.empty() && file.size() <= 256 && printable(file), "invalid source label");
    return {file, coordinate(items.at(1)), coordinate(items.back())};
}

static Package unpack(const std::string& text) {
    const auto object = parse(text, package_limit);
    fields(object, {"format", "kernel", "core", "verifier", "document", "proofs", "digest", "inputEvidence"});
    const auto& input = field(object, "inputEvidence");
    if (!input.is_null()) {
        const auto& hash = input.as_string();
        require(hash.size() == 64 && hash.find_first_not_of("0123456789abcdef") == std::string::npos,
                "invalid evidence fingerprint");
    }
    require(field(object, "format").as_string() == "cppl-vir-package-1" &&
                field(object, "kernel").as_string() == kernel::kKernelVersion &&
                field(object, "core").as_string() == kernel::kFormalCoreVersion &&
                field(object, "verifier").as_string() == verifier_digest(),
            "incompatible package version or verifier semantics");
    json::Object payload;
    for (const auto& member : object.as_object())
        if (member.first != "digest")
            payload.push_back(member);
    Package result;
    result.input_evidence = input;
    result.digest = fingerprint(payload);
    require(field(object, "digest").as_string() == result.digest, "package digest mismatch");
    result.document = field(object, "document");
    require(result.document.dump().size() <= module_limit, "oversized imported module");
    for (const auto& [key, proof] : field(object, "proofs").as_object())
        result.proofs.emplace(key, proof.as_string());
    return result;
}

} // namespace detail

std::expected<Submission, Error> decode(std::string_view input, std::span<const std::string> packages) {
    detail::Decoder decoder;
    try {
        detail::require(packages.size() <= dependency_limit, "too many packages");
        decoder.result.document = detail::parse(input, module_limit);
        for (const auto& text : packages) {
            auto package = detail::unpack(text);
            const auto name = detail::identifier(detail::field(package.document, "module"));
            detail::require(decoder.result.dependencies.emplace(name, std::move(package)).second,
                            "duplicate dependency");
        }
        // Walk only pinned edges. Canonical object order makes this stable
        // even for diamonds and reversed command line arguments.
        const auto& packages_by_name = decoder.result.dependencies;
        std::set<std::string> active;
        std::set<std::string> resolved;
        const auto visit = [&](const auto& self, const Value& document) -> void {
            for (const auto& [name, pin] : detail::field(document, "imports").as_object()) {
                const auto provider = packages_by_name.find(name);
                detail::require(provider != packages_by_name.end() && provider->second.digest == pin.as_string(),
                                "missing or stale dependency");
                if (resolved.contains(name))
                    continue;
                detail::require(active.insert(name).second, "cyclic package dependencies");
                self(self, provider->second.document);
                decoder.module(provider->second.document, true);
                active.erase(name);
                resolved.insert(name);
            }
        };
        visit(visit, decoder.result.document);
        detail::require(resolved.size() == packages_by_name.size() &&
                            !packages_by_name.contains(detail::field(decoder.result.document, "module").as_string()),
                        "unexpected dependency or namespace collision");
        decoder.module(decoder.result.document, false);
        if (const auto problem = vir::check_structure(decoder.result.module))
            return std::unexpected(Error{problem->reason, problem->location});
        return std::move(decoder.result);
    } catch (const json::Error& error) {
        return std::unexpected(Error{error.what(), decoder.at});
    }
}

} // namespace cppl::interchange
