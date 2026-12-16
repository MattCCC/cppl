#include "cppl/devtools/doctor.hpp"

#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/files.hpp"
#include "cppl/devtools/process.hpp"
#include "cppl/json/json.hpp"

#include <chrono>
#include <filesystem>
#include <span>
#include <string>
#include <string_view>
#include <utility>

namespace cppl::devtools {

namespace {

constexpr std::string_view kKept = R"(verified unsigned bounded(unsigned x)
    ensures (result <= 10u)
{
    if (x > 10u) {
        return 10u;
    }
    return x;
}
)";

constexpr std::string_view kBroken = R"(verified unsigned bounded(unsigned x)
    ensures (result <= 10u)
{
    return x;
}
)";

json::Value probe(const Compiler& compiler, std::string_view standard, const std::filesystem::path& source, bool kept,
                  bool& healthy) {
    const ProcessResult result = compiler.run("prove", standard, source);
    const bool right = kept ? proves(result, "bounded") : refuses(result, "bounded");
    healthy = healthy && right;
    json::Value out = json::Value::object();
    out.set("standard", std::string(standard));
    out.set("expected", kept ? "accepted" : "refused");
    out.set("ok", right);
    if (!right) {
        out.set("result", result.to_json());
    }
    return out;
}

// Beside the compiler when it was named by a path, as an install puts it.
json::Value companion(const Compiler& compiler, const std::string& name) {
    const std::filesystem::path directory = std::filesystem::path(compiler.program()).parent_path();
    ProcessOptions options;
    options.timeout = std::chrono::seconds(20);
    const ProcessResult result = run_process((directory / name).string(), {"--version"}, options);
    json::Value out = json::Value::object();
    out.set("name", name);
    out.set("available", result.succeeded());
    if (result.succeeded()) {
        const std::string text = well_formed_utf8(result.out);
        out.set("version", text.substr(0, text.find('\n')));
    }
    return out;
}

} // namespace

Diagnosis diagnose(const Compiler& compiler, std::span<const std::string_view> standards) {
    Diagnosis diagnosis;
    diagnosis.healthy = true;
    const std::string version = compiler.version();

    const TemporaryDirectory work;
    const std::filesystem::path kept = work.path() / "kept.cpp";
    const std::filesystem::path broken = work.path() / "broken.cpp";
    write_new(kept, kKept);
    write_new(broken, kBroken);
    json::Value probes = json::Value::array();
    for (const std::string_view standard : standards) {
        probes.push_back(probe(compiler, standard, kept, true, diagnosis.healthy));
        probes.push_back(probe(compiler, standard, broken, false, diagnosis.healthy));
    }
    json::Value tools = json::Value::array();
    for (const char* name : {"cppl-format", "cppl-lsp", "cppl-recheck"}) {
        tools.push_back(companion(compiler, name));
    }

    json::Value& out = diagnosis.details;
    out.set("ok", diagnosis.healthy);
    out.set("compiler", compiler.program());
    out.set("version", version);
    out.set("probes", std::move(probes));
    out.set("tools", std::move(tools));
    return diagnosis;
}

} // namespace cppl::devtools
