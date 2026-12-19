#include "cppl/json/json.hpp"
#include "decode.hpp"
#include "wire.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <fstream>
#include <iostream>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::interchange {
namespace {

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

Output run(std::span<char*> args) {
    if (args.empty() || std::string_view(args.front()) == "--help")
        return {!args.empty(), "cppl-vir verify|canonical|evidence [--import FILE]... < module.json\n"
                               "cppl-vir pack [--evidence FILE] < module.json\n"
                               "cppl-vir lower-c|lower-cpp [--import FILE]... SOURCE_LABEL CONTRACTS.json < source\n"
                               "cppl-vir lower-cppl SOURCE_LABEL NAMESPACE < source.cpp\n"
                               "cppl-vir semantics"};
    const std::string_view command(args.front());
    args = args.subspan(1);
    if (command == "semantics" && args.empty())
        return {true, semantics().dump()};
    const bool lower = command == "lower-c" || command == "lower-cpp" || command == "lower-cppl";
    detail::require(lower || command == "verify" || command == "pack" || command == "canonical" ||
                        command == "evidence",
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
    std::string input;
    if (lower) {
        detail::require(args.size() == 2, "expected source label and adapter argument");
        const std::string label(args.front());
        static_cast<void>(detail::position(json::Array{label, "1", "1"}));
        auto code = read(std::cin, module_limit);
        detail::require(
            !code.empty() && !code.contains('#') && !code.contains("%:") && !code.contains("\\") &&
                !code.contains("??") &&
                std::ranges::all_of(
                    code, [](char c) { return (c >= ' ' && c <= '~') || c == '\n' || c == '\r' || c == '\t'; }),
            "source adapter requires standalone ASCII without preprocessing");
        if (command == "lower-cppl")
            input = cppl_module(code, label, detail::identifier(args.back())).dump();
        else
            input = native_module(code, label, detail::parse(file(args.back(), module_limit), module_limit),
                                  command == "lower-cpp")
                        .dump();
    } else {
        detail::require(args.empty(), "expected --import FILE");
        input = read(std::cin, module_limit);
    }
    auto submission = decode(input, imports);
    if (!submission)
        return refusal(submission.error());
    if (lower || command == "canonical")
        return {true, submission->document.dump()};
    const auto mode = command == "pack" ? Mode::Pack : command == "evidence" ? Mode::Evidence : Mode::Verify;
    return verify(std::move(*submission), mode, evidence);
}

} // namespace
} // namespace cppl::interchange

int main(int argc, char** argv) {
    try {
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
