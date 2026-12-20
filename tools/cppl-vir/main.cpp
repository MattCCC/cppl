#include "cppl/artifact/certificate.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/json/json.hpp"
#include "cppl/vir/archive.hpp"
#include "cppl/vir/module.hpp"
#include "decode.hpp"
#include "resource_link.hpp"
#include "sdk/c/cppl_vir.h"
#include "wire.hpp"

#ifdef CPPL_VIR_SOURCE_ADAPTERS
#include "binding.hpp"

#include <algorithm>
#endif
#include <array>
#include <cstddef>
#include <fstream>
#include <iostream>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::interchange {
namespace {

int serve() {
    std::unique_ptr<cppl_vir_session, decltype(&cppl_vir_destroy)> session(cppl_vir_create(), cppl_vir_destroy);
    if (!session)
        return 1;
    std::string line;
    for (char c{}; std::cin.get(c);) {
        if (c != '\n') {
            if (line.size() <= rpc_limit)
                line.push_back(c);
            continue;
        }
        if (line.size() > rpc_limit) {
            std::cout << R"({"jsonrpc":"2.0","id":null,"error":{"code":-32600,"message":"Request too large"}})";
        } else {
            const char* reply = cppl_vir_request(session.get(), line.data(), line.size());
            if (!reply)
                return 1;
            std::cout << reply;
        }
        std::cout << '\n' << std::flush;
        if (!std::cout)
            return 1;
        line.clear();
    }
    return std::cin.eof() && line.empty() ? 0 : 1;
}

std::string read(std::istream& stream, std::size_t limit) {
    std::array<char, 8192> buffer{};
    std::string text;
    do {
        stream.read(buffer.data(), static_cast<std::streamsize>(buffer.size()));
        const auto count = stream.gcount();
        detail::require(count >= 0 && static_cast<std::size_t>(count) <= limit - text.size(), "input too large");
        text.append(buffer.data(), static_cast<std::size_t>(count));
    } while (stream.good());
    detail::require(stream.eof() && !stream.bad(), "input read failure");
    return text;
}

std::string file(const char* path, std::size_t limit) {
    std::ifstream input(path, std::ios::binary);
    detail::require(input.is_open(), "cannot open explicit input file");
    return read(input, limit);
}

Output archive(const vir::Module& module) {
    auto encoded = vir::serialize(module);
    if (!encoded)
        return refusal({encoded.error()});
    return {true, std::move(encoded->bytes)};
}

Output inspect() {
    const auto bytes = read(std::cin, vir::kMaxArchiveBytes);
    const auto module = vir::deserialize(bytes);
    if (!module)
        return refusal({module.error()});
    const auto copy = vir::serialize(*module);
    if (!copy || copy->bytes != bytes)
        return refusal({"noncanonical VIR archive"});
    const json::Value result = json::Object{{"format", "cppl-vir-archive-info-1"},
                                            {"scope", "structure-only"},
                                            {"sourceCorrespondence", "UNVERIFIED"},
                                            {"virDigest", copy->digest.to_hex()},
                                            {"functions", std::to_string(module->functions.size())},
                                            {"laws", std::to_string(module->laws.size())},
                                            {"proofs", std::to_string(module->proofs.size())},
                                            {"memoryAssumptions", std::to_string(module->memory_assumptions.size())},
                                            {"refinements", std::to_string(module->refinements.size())}};
    return {true, result.dump()};
}

Output run(std::span<char*> args) {
    if (args.empty() || std::string_view(args.front()) == "--help")
        return {!args.empty(),
                "cppl-vir verify|canonical|evidence|graph [--import FILE]... < module.json\n"
                "cppl-vir pack [--import FILE]... [--select NAME]... | pack --evidence FILE\n"
#ifdef CPPL_VIR_SOURCE_ADAPTERS
                "cppl-vir lower-c|lower-cpp [--import FILE]... SOURCE_LABEL CONTRACTS.json < source\n"
                "cppl-vir ffi-c|ffi-cpp [--import FILE]... LABEL CONTRACTS < prototypes\n"
                "cppl-vir lower-cppl SOURCE_LABEL NAMESPACE < source.cpp\n"
                "cppl-vir archive-cppl SOURCE_LABEL < source.cpp\n"
                "cppl-vir bind-c|bind-cpp [--import FILE]... [--shared LIB] [--ffi FILE] LABEL CONTRACTS MODULE "
                "EVIDENCE OBJECT < source\n"
                "cppl-vir bind-cppl LABEL NAMESPACE MODULE EVIDENCE < source.cpp\n"
#endif
                "cppl-vir archive < standalone.json\n"
                "cppl-vir inspect-archive < module.vir\n"
                "cppl-vir verify-archive [--import FILE]... MODULE < module.vir\n"
                "cppl-vir bundle [--import FILE]... < module.json\n"
                "cppl-vir verify-unit < unit.json\n"
                "cppl-vir replay|unbundle [--expect DIGEST] < bundle.json\n"
                "cppl-vir resources --evidence FILE < certificate\n"
                "cppl-vir resource-exports --evidence FILE < certificate\n"
                "cppl-vir link-resources --unit CERT EVIDENCE [--unit CERT EVIDENCE]... < pins.json\n"
                "cppl-vir export-goals NAMESPACE < law.evidence\n"
                "cppl-vir prove-goals [--proof FILE]... < goals.json\n"
                "cppl-vir capabilities\n"
                "cppl-vir serve\n"
                "cppl-vir semantics"};
    const std::string_view command(args.front());
    args = args.subspan(1);
    if (command == "semantics" && args.empty())
        return {true, semantics().dump()};
    if (command == "capabilities" && args.empty())
        return capabilities();
    if (command == "verify-unit" && args.empty())
        return verify_unit(detail::parse(read(std::cin, bundle_limit), bundle_limit));
    if (command == "replay" || command == "unbundle") {
        detail::require(args.empty() || (args.size() == 2 && std::string_view(args[0]) == "--expect" &&
                                         std::string_view(args[1]).size() == 64),
                        "expected --expect DIGEST");
        return replay_bundle(detail::parse(read(std::cin, bundle_limit), bundle_limit),
                             args.empty() ? std::string_view{} : args[1], command == "unbundle");
    }
    if (command == "export-goals" && args.size() == 1)
        return export_goals(detail::identifier(args.front()), read(std::cin, package_limit));
    if (command == "prove-goals") {
        std::vector<std::string> proofs;
        while (!args.empty()) {
            detail::require(args.size() >= 2 && std::string_view(args.front()) == "--proof" &&
                                proofs.size() < dependency_limit,
                            "expected bounded --proof FILE list");
            proofs.push_back(file(args[1], package_limit));
            args = args.subspan(2);
        }
        return prove_goals(detail::parse(read(std::cin, package_limit), package_limit), proofs);
    }
    if (command == "link-resources") {
        std::vector<ResourceInput> units;
        auto remaining = package_limit * dependency_limit;
        while (!args.empty()) {
            detail::require(args.size() >= 3 && std::string_view(args.front()) == "--unit" &&
                                units.size() <= dependency_limit,
                            "expected bounded --unit CERT EVIDENCE list");
            auto cert = file(args[1], remaining);
            remaining -= cert.size();
            auto proof = file(args[2], remaining);
            remaining -= proof.size();
            units.push_back({std::move(cert), std::move(proof)});
            args = args.subspan(3);
        }
        return link_resources(detail::parse(read(std::cin, module_limit), module_limit), units);
    }
    if (command == "resources" || command == "resource-exports") {
        detail::require(args.size() == 2 && std::string_view(args.front()) == "--evidence", "expected --evidence FILE");
        const auto evidence = file(args.back(), artifact::kMaxEvidenceBytes);
        if (command == "resource-exports")
            return resource_exports(read(std::cin, package_limit * dependency_limit), evidence);
        return resources(read(std::cin, artifact::kMaxCertificateBytes), evidence);
    }
    if (command == "inspect-archive" && args.empty())
        return inspect();
#ifdef CPPL_VIR_SOURCE_ADAPTERS
    const bool bind = command == "bind-c" || command == "bind-cpp" || command == "bind-cppl";
    const bool prototypes = command == "ffi-c" || command == "ffi-cpp";
    const bool lower = bind || prototypes || command == "lower-c" || command == "lower-cpp" ||
                       command == "lower-cppl" || command == "archive-cppl";
#else
    constexpr bool lower = false;
#endif
    detail::require(lower || command == "verify" || command == "pack" || command == "canonical" ||
                        command == "evidence" || command == "archive" || command == "graph" || command == "bundle" ||
                        command == "verify-archive",
                    "unknown command");
    std::vector<std::string> imports;
    std::optional<std::string> evidence;
    if (command == "pack" && args.size() == 2 && std::string_view(args.front()) == "--evidence") {
        evidence = file(args[1], package_limit);
        args = args.subspan(2);
    }
    while (args.size() >= 2 && std::string_view(args.front()) == "--import") {
        detail::require(imports.size() < dependency_limit, "excessive imports");
        imports.push_back(file(args[1], package_limit));
        args = args.subspan(2);
    }
    std::vector<std::string> selected;
    if (command == "verify-archive") {
        detail::require(args.size() == 1, "expected MODULE file");
        const auto context = decode(file(args.front(), module_limit), imports);
        if (!context)
            return refusal(context.error());
        return verify_archive(*context, read(std::cin, vir::kMaxArchiveBytes), std::nullopt);
    }
    while (command == "pack" && !evidence && args.size() >= 2 && std::string_view(args.front()) == "--select") {
        detail::require(selected.size() < 64, "excessive export selection");
        selected.push_back(detail::identifier(args[1]));
        args = args.subspan(2);
    }
    std::string input;
#ifdef CPPL_VIR_SOURCE_ADAPTERS
    if (lower) {
        std::optional<std::string> library;
        if (bind && command != "bind-cppl" && args.size() >= 2 && std::string_view(args.front()) == "--shared") {
            library = file(args[1], package_limit);
            args = args.subspan(2);
        }
        std::optional<json::Value> ffi;
        if (bind && command != "bind-cppl" && args.size() >= 2 && std::string_view(args.front()) == "--ffi") {
            ffi = detail::parse(file(args[1], package_limit), package_limit);
            args = args.subspan(2);
        }
        const std::size_t count = command == "archive-cppl" ? 1 : command == "bind-cppl" ? 4 : bind ? 5 : 2;
        detail::require(args.size() == count && (command != "archive-cppl" || imports.empty()),
                        "expected source label and adapter arguments");
        const std::string label(args.front());
        static_cast<void>(detail::position(json::Array{label, "1", "1"}));
        auto code = read(std::cin, module_limit);
        detail::require(
            !code.empty() && !code.contains('#') && !code.contains("%:") && !code.contains("\\") &&
                !code.contains("??") &&
                std::ranges::all_of(
                    code, [](char c) { return (c >= ' ' && c <= '~') || c == '\n' || c == '\r' || c == '\t'; }),
            "source adapter requires standalone ASCII without preprocessing");
        if (prototypes)
            return ffi_contracts(code, label, detail::parse(file(args[1], module_limit), module_limit),
                                 command == "ffi-cpp", imports);
        if (bind) {
            const bool cppl = command == "bind-cppl";
            return bind_source(command, code, label, cppl ? detail::identifier(args[1]) : file(args[1], module_limit),
                               detail::parse(file(args[2], module_limit), module_limit),
                               file(args[3], artifact::kMaxEvidenceBytes),
                               cppl ? std::string{} : file(args[4], package_limit), imports, library, ffi);
        }
        if (command == "archive-cppl")
            return archive(archive_module(code, label));
        if (command == "lower-cppl")
            input = cppl_module(code, label, detail::identifier(args.back())).dump();
        else
            input = native_module(code, label, detail::parse(file(args.back(), module_limit), module_limit),
                                  command == "lower-cpp")
                        .dump();
    } else
#endif
    {
        detail::require(args.empty(), "expected --import FILE");
        input = read(std::cin, module_limit);
    }
    auto submission = decode(input, imports);
    if (!submission)
        return refusal(submission.error());
    if (lower || command == "canonical")
        return {true, submission->document.dump()};
    if (command == "graph")
        return dependency_graph(*submission);
    if (command == "bundle")
        return bundle(*submission, imports);
    if (!selected.empty())
        return select_exports(*submission, imports, selected);
    if (command == "archive") {
        if (!submission->foreign.empty() || !submission->dependencies.empty() ||
            !submission->explicit_obligations.empty())
            return refusal({"archive requires standalone VIR without foreign records, imports or request metadata"});
        return archive(submission->module);
    }
    const auto mode = command == "pack" ? Mode::Pack : command == "evidence" ? Mode::Evidence : Mode::Verify;
    return verify(*submission, mode, evidence);
}

} // namespace
} // namespace cppl::interchange

int main(int argc, char** argv) {
    try {
        if (argc == 2 && std::string_view(argv[1]) == "serve")
            return cppl::interchange::serve();
        const auto output = cppl::interchange::run(std::span(argv, static_cast<std::size_t>(argc)).subspan(1));
        std::cout << output.text;
        if (!output.text.ends_with('\n'))
            std::cout << '\n';
        std::cout.flush();
        return output.success && std::cout.good() ? 0 : 1;
    } catch (const cppl::json::Error& problem) {
        std::cout << cppl::interchange::refusal({problem.what()}).text << '\n';
    } catch (...) {
        std::cerr << "cppl-vir failed before publication\n";
    }
    return 1;
}
