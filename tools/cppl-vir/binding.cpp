#include "binding.hpp"

#include "cppl/driver/process.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/json/json.hpp"
#include "cppl/source/digest.hpp"
#include "decode.hpp"
#include "native_files.hpp"
#include "wire.hpp"

#include <cstddef>
#include <filesystem>
#include <fstream>
#include <ios>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::interchange {
namespace {
using detail::field;
using detail::require;
using json::Array;
using json::Object;
using json::Value;

// FFI-001, FFI-003. Both sides come from the same Clang adapter and
// typed decoder. A request describes what to check. It cannot provide
// a body, a premise, an implementation status or a proof.
Value ffi_request(const NativeIdentity& identity, const Value& document) {
    const auto& module = field(document, "module");
    Array contracts;
    for (const auto& entry : field(document, "declarations").as_array()) {
        const auto& kind = field(entry, "kind").as_string();
        if (kind == "obligation" && identity.role == NativeRole::Definitions)
            continue;
        require(kind == "external" || kind == "function", "FFI requests contain only function contracts");
        const auto& name = field(entry, "name");
        const auto& symbol = identity.symbols.at(module.as_string() + "/" + name.as_string());
        contracts.emplace_back(Object{{"name", name},
                                      {"symbol", symbol.linkage},
                                      {"signature", symbol.signature},
                                      {"params", field(entry, "params")},
                                      {"returns", field(entry, "returns")},
                                      {"requires", field(entry, "requires")},
                                      {"ensures", field(entry, "ensures")}});
    }
    return detail::canonical(Object{{"format", "cppl-ffi-1"},
                                    {"frontend", field(document, "frontend")},
                                    {"target", identity.target},
                                    {"verifier", verifier_digest()},
                                    {"module", module},
                                    {"imports", field(document, "imports")},
                                    {"contracts", std::move(contracts)}});
}

// Compare the entire request, including the inventory and the verifier
// identity. Diagnose the first differing declaration using the local name.
void match_ffi(const Value& request, const Value& actual) {
    if (request.dump() == actual.dump())
        return;
    const auto& declared = field(request, "contracts").as_array();
    const auto& definitions = field(actual, "contracts").as_array();
    require(declared.size() == definitions.size(), "FFI contract inventory mismatch");
    for (std::size_t i = 0; i < definitions.size(); ++i) {
        const auto& definition = definitions.at(i);
        if (declared.at(i).dump() != definition.dump())
            throw json::Error("FFI signature or contract mismatch for " + field(definition, "name").as_string());
    }
    throw json::Error("FFI format, target, verifier or module metadata mismatch");
}

void compare_file(const std::filesystem::path& path, std::string_view expected, std::string_view error) {
    std::ifstream input(path, std::ios::binary);
    std::string bytes(expected.size(), '\0');
    input.read(bytes.data(), static_cast<std::streamsize>(bytes.size()));
    require(!expected.empty() && input.good() && bytes == expected && input.peek() == std::char_traits<char>::eof() &&
                !input.bad(),
            error);
}

// BIND-001, BIND-003. The native compiler and llvm-nm are selected by
// CMake. Never take a command, flag, path or output name from the model.
Value reproduce(const std::string& code, bool cpp, const NativeIdentity& identity, std::string_view expected,
                const std::optional<std::string>& library) {
    namespace native = driver::detail;
    driver::ScratchDirectory scratch;
    require(!scratch.path().empty() && scratch.path().is_absolute(), "cannot create private compiler directory");
    const auto source_file = scratch.path() / (cpp ? "input.cpp" : "input.c");
    const auto object = scratch.path() / "module.o";
    require(!expected.empty() && driver::write_scratch_file(source_file, code),
            "missing object or unavailable scratch");
    const std::vector<std::string> flags{"--no-default-config",           "-x",        cpp ? "c++" : "c",
                                         cpp ? "-std=c++20" : "-std=c17", "-nostdinc", "-Werror",
                                         "--target=" + identity.target,   "-O0",       "-c"};
    auto arguments = flags;
    arguments.insert(arguments.end(), {source_file.string(), "-o", object.string()});
    const auto compiled = driver::run_capturing_stdout(CPPL_VIR_CLANG, arguments, scratch.path() / "compiler.out");
    require(compiled.started && !compiled.signaled && compiled.exit_code == 0, "native recompilation failed");
    compare_file(object, expected, "object differs from native recompilation");
    const auto kind = native::native_kind(object);
    require(kind && *kind == native::NativeKind::Object, "expected a relocatable native object");
    native::SymbolReader reader(scratch.path());
    const auto symbols = reader.defined(object, *kind);
    require(symbols && symbols->size() == identity.symbols.size(), "native symbol inventory mismatch");
    std::set<std::string> distinct;
    Array records;
    const auto digest = source::hash_bytes(expected).to_hex();
    for (const auto& [name, native_symbol] : identity.symbols) {
        const auto& symbol = native_symbol.linkage;
        const auto definition = symbols->find(symbol);
        require(distinct.insert(symbol).second && definition != symbols->end() &&
                    definition->second == native::Definition::Strong,
                "missing or replaceable native definition");
        records.emplace_back(Object{{"name", name}, {"symbol", symbol}, {"object", digest}});
    }
    Array options;
    for (const auto& flag : flags)
        options.emplace_back(flag);
    Value result = Object{{"compiler", identity.compiler},       {"target", identity.target},
                          {"arguments", std::move(options)},     {"object", digest},
                          {"records", std::move(records)},       {"link", "UNVERIFIED"},
                          {"loadedImplementation", "UNVERIFIED"}};
    if (library) {
        // BIND-002, BIND-005 through BIND-008. One regenerated input,
        // no startup files, foreign libraries or user-supplied link options.
        require(identity.target.contains("linux"), "shared binding requires a Linux target");
        const auto output = scratch.path() / "module.so";
        const std::vector<std::string> link{"--no-default-config",
                                            "--target=" + identity.target,
                                            "-nostdlib",
                                            "-shared",
                                            "-Wl,--build-id=none,-z,defs",
                                            object.string(),
                                            "-o",
                                            output.string()};
        const auto linked = driver::run_capturing_stdout(CPPL_VIR_CLANG, link, scratch.path() / "link.out");
        require(linked.started && !linked.signaled && linked.exit_code == 0, "native shared link failed");
        compare_file(output, *library, "library differs from native link");
        const auto linked_kind = native::native_kind(output);
        require(linked_kind && *linked_kind == native::NativeKind::SharedLibrary, "expected a shared library");
        const auto exported = reader.defined(output, *linked_kind);
        require(exported && *exported == *symbols, "library export inventory mismatch");
        result.set("link", "REPRODUCED");
        result.set("library", source::hash_bytes(*library).to_hex());
        result.set("assumptions", Array{"runtime-loads-bound-library", "no-external-symbol-interposition"});
    }
    return result;
}
} // namespace

Output ffi_contracts(const std::string& code, const std::string& label, const Value& contracts, bool cpp,
                     std::span<const std::string> imports) {
    NativeIdentity identity;
    identity.role = NativeRole::Prototypes;
    const auto declarations = native_module(code, label, contracts, cpp, &identity);
    const auto model = decode(declarations.dump(), imports);
    if (!model)
        return refusal(model.error());
    return {true, ffi_request(identity, model->document).dump()};
}

Output bind_source(std::string_view command, const std::string& code, const std::string& label,
                   const std::string& metadata, const Value& expected, std::string evidence, std::string_view object,
                   std::span<const std::string> imports, const std::optional<std::string>& library,
                   const std::optional<Value>& ffi) {
    NativeIdentity identity;
    const bool cppl = command == "bind-cppl";
    const bool cpp = command == "bind-cpp";
    const auto regenerated = cppl ? cppl_module(code, label, metadata)
                                  : native_module(code, label, detail::parse(metadata, module_limit), cpp, &identity);
    auto model = decode(regenerated.dump(), imports);
    if (!model)
        return refusal(model.error());
    require(model->document.dump() == expected.dump(), "module differs from source lowering");
    if (ffi)
        match_ffi(*ffi, ffi_request(identity, model->document));
    const auto evidence_digest = source::hash_bytes(evidence).to_hex();
    auto verified = verify(*model, Mode::Bind, std::move(evidence));
    if (!verified.success)
        return verified;
    const auto result = json::parse(verified.text);
    require(!field(result, "claims").as_array().empty() && field(result, "assumptions").as_array().empty() &&
                field(result, "foreign").as_array().empty(),
            "binding requires closed verified declarations");
    for (const auto& claim : field(result, "claims").as_array())
        require(field(claim, "assumptions").as_array().empty() && !field(claim, "vacuous").as_boolean(),
                "binding requires nonvacuous claims without trusted premises");
    Value native;
    if (!cppl)
        native = reproduce(code, cpp, identity, object, library);
    if (ffi)
        native.set("ffi", Object{{"format", "cppl-ffi-1"}, {"digest", fingerprint(*ffi)}, {"caller", "UNVERIFIED"}});
    const Value report = Object{{"format", "cppl-vir-binding-1"},
                                {"success", true},
                                {"scope", cppl      ? "source-lowering"
                                          : library ? "source-object-and-shared-library"
                                                    : "source-and-relocatable-object"},
                                {"sourceCorrespondence", "UNVERIFIED"},
                                {"lowering", "REPRODUCED"},
                                {"source", source::hash_bytes(code).to_hex()},
                                {"label", label},
                                {"metadata", source::hash_bytes(metadata).to_hex()},
                                {"evidence", evidence_digest},
                                {"native", std::move(native)},
                                {"verification", result}};
    return {true, report.dump()};
}
} // namespace cppl::interchange
