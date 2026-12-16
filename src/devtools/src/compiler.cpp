#include "cppl/devtools/compiler.hpp"

#include "cppl/devtools/files.hpp"
#include "cppl/devtools/process.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::devtools {

namespace {

// Whether `text` ends in `:<line>:<column>`.
bool ends_in_position(std::string_view text) {
    for (int part = 0; part < 2; ++part) {
        const std::size_t digits = text.find_last_not_of("0123456789");
        if (digits == std::string_view::npos || digits + 1 == text.size() || text[digits] != ':') {
            return false;
        }
        text = text.substr(0, digits);
    }
    return !text.empty();
}

std::optional<Verdict> verdict(std::string_view line) {
    constexpr std::array<std::string_view, 3> kEndings = {"PROVEN", "TRUSTED", "UNRESOLVED"};
    for (const std::string_view status : kEndings) {
        const std::string mark = ": " + std::string(status) + " ";
        const std::size_t at = line.find(mark);
        if (at == std::string_view::npos || !ends_in_position(line.substr(0, at))) {
            continue;
        }
        const std::string_view rest = line.substr(at + mark.size());
        const std::size_t open = rest.find('\'');
        const std::size_t close = open == std::string_view::npos ? open : rest.find('\'', open + 1);
        if (close == std::string_view::npos) {
            return std::nullopt;
        }
        std::string_view reason = rest.substr(close + 1);
        const std::size_t colon = reason.find(": ");
        reason = colon == std::string_view::npos ? std::string_view() : reason.substr(colon + 2);
        return Verdict{.status = std::string(status),
                       .claim = std::string(rest.substr(0, open == 0 ? 0 : open - 1)),
                       .subject = std::string(rest.substr(open + 1, close - open - 1)),
                       .reason = std::string(reason)};
    }
    return std::nullopt;
}

} // namespace

std::string Compiler::version() const {
    ProcessOptions options;
    options.timeout = std::chrono::seconds(20);
    const ProcessResult result = run_process(program_, {"--cppl-version"}, options);
    if (!result.succeeded() || !result.out.starts_with("C++L compiler:")) {
        throw Failure(result.error.empty() ? "'" + program_ + "' is not a C++L compiler" : result.error);
    }
    return well_formed_utf8(result.out);
}

std::string Compiler::beside(std::string_view tool) const {
    return (std::filesystem::path(program_).parent_path() / tool).string();
}

ProcessResult Compiler::run(const std::string& command, std::string_view standard, const std::filesystem::path& source,
                            const std::vector<std::string>& options, std::chrono::milliseconds timeout) const {
    std::vector<std::string> arguments{command, "-std=" + std::string(standard)};
    arguments.insert(arguments.end(), options.begin(), options.end());
    // Absolute, so no name a file can have is read as an option.
    arguments.push_back(std::filesystem::absolute(source).string());
    ProcessOptions limits;
    limits.timeout = timeout;
    return run_process(program_, arguments, limits);
}

std::vector<Verdict> verdicts(std::string_view output) {
    std::vector<Verdict> out;
    while (!output.empty()) {
        const std::size_t end = std::min(output.find('\n'), output.size());
        if (std::optional<Verdict> read = verdict(output.substr(0, end))) {
            out.push_back(*read);
        }
        output.remove_prefix(std::min(end + 1, output.size()));
    }
    return out;
}

bool proves(const ProcessResult& result, std::string_view subject) {
    const std::vector<Verdict> all = verdicts(result.out + "\n" + result.err);
    return result.succeeded() && std::ranges::all_of(all, [](const Verdict& one) { return one.status == "PROVEN"; }) &&
           std::ranges::any_of(all, [&](const Verdict& one) { return one.subject == subject; });
}

bool refuses(const ProcessResult& result, std::string_view subject) {
    const std::vector<Verdict> all = verdicts(result.out + "\n" + result.err);
    return result.refused() && std::ranges::any_of(all, [&](const Verdict& one) {
               return one.status == "UNRESOLVED" && one.subject == subject;
           });
}

} // namespace cppl::devtools
