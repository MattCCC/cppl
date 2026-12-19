#include "cppl/artifact/proof_cache.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/automation/search_cache.hpp"
#include "cppl/json/json.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/source/digest.hpp"
#include "decode.hpp"
#include "resource_link.hpp"
#include "sdk/c/cppl_vir.h"
#include "wire.hpp"

#include <cstddef>
#include <map>
#include <memory>
#include <optional>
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

// Search candidates only. Automation rechecks every hit in the caller's
// context. No claim, status, model, diagnostic or assumption is cached.
class Cache final : public automation::SearchCache {
    artifact::SearchIdentity identity_{"cppl-vir-1", semantics().dump(), source::hash_bytes(verifier_digest())};
    std::map<std::string, std::string> entries_;
    std::size_t bytes_ = 0;
    std::size_t accepted_ = 0;
    std::size_t rejected_ = 0;

  public:
    std::optional<automation::Evidence> recall(const kernel::Context& context,
                                               const kernel::Proposition& goal) override {
        const auto key = artifact::search_key(identity_, context, goal);
        if (!key)
            return std::nullopt;
        const auto found = entries_.find(key->to_hex());
        if (found == entries_.end())
            return std::nullopt;
        auto candidate = artifact::read_search_entry(found->second, identity_, context, goal);
        if (!candidate || !automation::recallable(candidate->strategy))
            return std::nullopt;
        return automation::Evidence{std::move(candidate->proof), std::move(candidate->strategy)};
    }
    void recalled(const kernel::Context&, const kernel::Proposition&, bool accepted) override {
        ++(accepted ? accepted_ : rejected_);
    }
    void remember(const kernel::Context& context, const kernel::Proposition& goal,
                  const automation::Evidence& evidence) override {
        auto entry =
            artifact::make_search_entry(identity_, context, goal, evidence.proof, evidence.strategy, package_limit);
        if (!entry)
            return;
        if (entries_.size() >= 256 || bytes_ + entry->text.size() > 2 * package_limit)
            clear();
        const auto size = entry->text.size();
        if (entries_.emplace(entry->key.to_hex(), std::move(entry->text)).second)
            bytes_ += size;
    }
    void clear() {
        entries_.clear();
        bytes_ = 0;
    }
    Value stats() const {
        return Object{{"entries", std::to_string(entries_.size())},
                      {"bytes", std::to_string(bytes_)},
                      {"checkedHits", std::to_string(accepted_)},
                      {"rejectedHits", std::to_string(rejected_)}};
    }
};

Value dispatch(Cache& cache, const std::string& method, const Value& params) {
    const auto response = [](const Output& output) {
        return json::parse(output.text);
    };
    if (method == "capabilities" || method == "cache.stats" || method == "cache.clear") {
        detail::fields(params, {});
        if (method == "capabilities")
            return response(capabilities());
        if (method == "cache.clear")
            cache.clear();
        return cache.stats();
    }
    if (method == "replay") {
        detail::fields(params, {"bundle", "digest"});
        const auto& pin = field(params, "digest").as_string();
        require(pin.size() == 64, "expected bundle digest");
        return response(replay_bundle(field(params, "bundle"), pin, false));
    }
    if (method == "resources" || method == "resource-exports") {
        detail::fields(params, {"certificate", "evidence"});
        const auto& certificate = field(params, "certificate").as_string();
        const auto& evidence = field(params, "evidence").as_string();
        return response(method == "resources" ? resources(certificate, evidence)
                                              : resource_exports(certificate, evidence));
    }
    if (method == "verify-unit")
        return response(verify_unit(params));
    if (method == "link-resources") {
        detail::fields(params, {"request", "units"});
        std::vector<ResourceInput> units;
        for (const auto& item : field(params, "units").as_array()) {
            detail::fields(item, {"certificate", "evidence"});
            units.push_back({field(item, "certificate").as_string(), field(item, "evidence").as_string()});
        }
        return response(link_resources(field(params, "request"), units));
    }
    if (method == "prove-goals") {
        detail::fields(params, {"request", "proofs"});
        std::vector<std::string> proofs;
        for (const auto& item : field(params, "proofs").as_array()) {
            require(item.as_string().size() <= package_limit && proofs.size() < dependency_limit, "proof limit");
            proofs.push_back(item.as_string());
        }
        const auto& request = field(params, "request");
        require(request.dump().size() <= package_limit, "goal request limit");
        return response(prove_goals(request, proofs, &cache));
    }
    detail::fields(params, {"document", "imports"});
    std::vector<std::string> packages;
    for (const auto& item : field(params, "imports").as_array())
        packages.push_back(item.dump());
    const auto unit = decode(field(params, "document").dump(), packages);
    if (!unit)
        return response(refusal(unit.error()));
    if (method == "graph")
        return response(dependency_graph(*unit));
    if (method == "bundle")
        return response(bundle(*unit, packages));
    if (method == "canonical")
        return unit->document;
    const auto mode = method == "pack" ? Mode::Pack : method == "evidence" ? Mode::Evidence : Mode::Verify;
    const auto output = verify(*unit, mode, std::nullopt, mode == Mode::Verify ? &cache : nullptr);
    if (output.success && mode == Mode::Evidence)
        return Object{{"success", true}, {"evidence", output.text}};
    return response(output);
}

Value rpc(Cache& cache, std::string_view input) {
    Value id;
    const auto error = [&](int code, const std::string& message) -> Value {
        return Object{{"jsonrpc", "2.0"}, {"id", id}, {"error", Object{{"code", code}, {"message", message}}}};
    };
    Value message;
    try {
        message = json::parse(input);
    } catch (const json::Error&) {
        return error(-32700, "Parse error");
    }
    bool envelope = false;
    try {
        detail::fields(message, {"jsonrpc", "id", "method", "params"});
        const auto& supplied = field(message, "id").as_string();
        require(!supplied.empty() && supplied.size() <= 128 && field(message, "jsonrpc").as_string() == "2.0",
                "expected JSON-RPC 2.0 with a bounded string id");
        id = detail::canonical(field(message, "id"));
        const auto& method = field(message, "method").as_string();
        if (method != "capabilities" && method != "verify" && method != "canonical" && method != "pack" &&
            method != "evidence" && method != "graph" && method != "bundle" && method != "replay" &&
            method != "prove-goals" && method != "resources" && method != "resource-exports" &&
            method != "link-resources" && method != "verify-unit" && method != "cache.stats" && method != "cache.clear")
            return error(-32601, "Method not found");
        envelope = true;
        const auto result = dispatch(cache, method, detail::canonical(field(message, "params")));
        return Object{{"jsonrpc", "2.0"}, {"id", id}, {"result", result}};
    } catch (const json::Error& problem) {
        return error(envelope ? -32602 : -32600, problem.what());
    }
}
} // namespace
} // namespace cppl::interchange

struct cppl_vir_session {
    cppl::interchange::Cache cache;
    std::string response;
};

extern "C" unsigned cppl_vir_abi_version() {
    return CPPL_VIR_ABI_VERSION;
}
extern "C" cppl_vir_session* cppl_vir_create() {
    try {
        return std::make_unique<cppl_vir_session>().release();
    } catch (...) {
        return nullptr;
    }
}
extern "C" void cppl_vir_destroy(cppl_vir_session* session) {
    const std::unique_ptr<cppl_vir_session> owned(session);
}
extern "C" const char* cppl_vir_request(cppl_vir_session* session, const char* data, std::size_t size) {
    if (!session || !data || size > cppl::interchange::rpc_limit)
        return nullptr;
    try {
        session->response = cppl::interchange::rpc(session->cache, std::string_view(data, size)).dump();
        return session->response.c_str();
    } catch (...) {
        return nullptr;
    }
}
