#include "cppl/devtools/reproduce.hpp"

#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/files.hpp"
#include "cppl/devtools/process.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/devtools/temporary_directory.hpp"
#include "cppl/json/json.hpp"

#include <algorithm>
#include <chrono>
#include <cstddef>
#include <filesystem>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::devtools {

namespace {

constexpr std::size_t kMaxSourceBytes = std::size_t{256} << 10U;
constexpr std::size_t kMaxLines = 4096;
constexpr std::size_t kAttempts = 256;
constexpr std::chrono::seconds kAttemptTimeout{8};
constexpr std::chrono::minutes kReductionTime{2};

constexpr std::string_view kInstructions = R"(# Reproduction

    cppl explain -std=%STANDARD% repro.cpp

`diagnostics.json` holds the compiler's identity and what it said. Only this one
source file is here, not the headers it includes nor the project's build options.

Read `repro.cpp` and `diagnostics.json` before you share them: they can hold
names, paths and code that are not meant to leave the project.
)";

std::vector<std::string> lines_of(std::string_view text) {
    std::vector<std::string> lines;
    while (!text.empty()) {
        const std::size_t end = std::min(text.find('\n'), text.size() - 1);
        lines.emplace_back(text.substr(0, end + 1));
        text.remove_prefix(end + 1);
    }
    return lines;
}

std::string without(const std::vector<std::string>& lines, std::size_t first, std::size_t last) {
    std::string text;
    for (std::size_t index = 0; index < lines.size(); ++index) {
        if (index < first || index >= last) {
            text += lines[index];
        }
    }
    return text;
}

bool blank(std::string_view text) {
    return text.find_first_not_of(" \t\r\n") == std::string_view::npos;
}

std::string read_source(const std::filesystem::path& source) {
    const std::string extension = source.extension().string();
    if (extension != ".cpp" && extension != ".cc" && extension != ".cxx") {
        throw Failure("'" + source.string() + "' is not named as a C++ source (.cpp, .cc or .cxx)");
    }
    return read_text(source, kMaxSourceBytes);
}

// The one unresolved verdict of `subject`, when the compile refused and there
// is exactly one.
std::optional<Verdict> only_refusal(const ProcessResult& result, std::string_view subject) {
    if (!refuses(result, subject)) {
        return std::nullopt;
    }
    std::vector<Verdict> all = verdicts(result.out + "\n" + result.err);
    std::erase_if(all, [&](const Verdict& one) { return one.status != "UNRESOLVED" || one.subject != subject; });
    return all.size() == 1 ? std::optional(all.front()) : std::nullopt;
}

ProcessResult prove_text(const Compiler& compiler, std::string_view standard, const std::string& text) {
    const TemporaryDirectory work;
    const std::filesystem::path path = work.path() / "repro.cpp";
    write_new(path, text);
    return compiler.run("prove", standard, path, {}, kAttemptTimeout);
}

void refuse_existing(const std::filesystem::path& output) {
    std::error_code error;
    if (std::filesystem::exists(std::filesystem::symlink_status(output, error))) {
        throw Failure("'" + output.string() + "' already exists");
    }
}

json::Value write_bundle(const std::filesystem::path& output, std::string_view standard, const std::string& version,
                         const std::string& text, const ProcessResult& result) {
    create_private_directory(output);
    json::Value diagnostics = json::Value::object();
    diagnostics.set("compiler", version);
    diagnostics.set("standard", std::string(standard));
    diagnostics.set("result", result.to_json());
    std::string instructions(kInstructions);
    const std::string_view placeholder = "%STANDARD%";
    instructions.replace(instructions.find(placeholder), placeholder.size(), standard);
    write_new(output / "repro.cpp", text);
    write_new(output / "diagnostics.json", indented(diagnostics) + "\n");
    write_new(output / "README.md", instructions);

    json::Value out = json::Value::object();
    out.set("output", well_formed_utf8(output.string()));
    out.set("note", "read the files before sharing them; nothing was uploaded");
    return out;
}

} // namespace

Reduction reduce_lines(const std::string& source, const std::function<bool(const std::string&)>& keeps,
                       std::size_t attempts) {
    std::vector<std::string> lines = lines_of(source);
    Reduction out;
    out.lines_before = lines.size();
    std::size_t chunks = 2;
    while (lines.size() > 1 && out.attempts < attempts) {
        const std::size_t size = (lines.size() + chunks - 1) / chunks;
        bool reduced = false;
        for (std::size_t first = 0; first < lines.size() && out.attempts < attempts && !reduced; first += size) {
            const std::size_t last = std::min(first + size, lines.size());
            const std::string candidate = without(lines, first, last);
            if (blank(candidate)) {
                continue;
            }
            ++out.attempts;
            if (keeps(candidate)) {
                lines = lines_of(candidate);
                chunks = std::max<std::size_t>(2, chunks - 1);
                reduced = true;
            }
        }
        if (!reduced) {
            if (chunks >= lines.size()) {
                break;
            }
            chunks = std::min(lines.size(), chunks * 2);
        }
    }
    out.text = without(lines, 0, 0);
    out.lines_after = lines.size();
    return out;
}

json::Value reproduce(const Compiler& compiler, std::string_view standard, const std::filesystem::path& source,
                      const std::filesystem::path& output) {
    refuse_existing(output);
    const std::string text = read_source(source);
    const std::string version = compiler.version();
    return write_bundle(output, standard, version, text, compiler.run("explain", standard, source));
}

json::Value minimize(const Compiler& compiler, std::string_view standard, const std::filesystem::path& source,
                     const std::filesystem::path& output, std::string_view subject) {
    refuse_existing(output);
    const std::string text = read_source(source);
    if (static_cast<std::size_t>(std::ranges::count(text, '\n')) > kMaxLines) {
        throw Failure("'" + source.string() + "' has more than " + std::to_string(kMaxLines) + " lines");
    }
    const std::string version = compiler.version();
    const std::optional<Verdict> target = only_refusal(prove_text(compiler, standard, text), subject);
    if (!target) {
        throw Failure("the source, without the files beside it, does not leave exactly one obligation of '" +
                      std::string(subject) + "' unresolved");
    }
    const auto deadline = std::chrono::steady_clock::now() + kReductionTime;
    const Reduction reduction = reduce_lines(
        text,
        [&](const std::string& candidate) {
            return std::chrono::steady_clock::now() < deadline &&
                   only_refusal(prove_text(compiler, standard, candidate), subject) == target;
        },
        kAttempts);

    if (only_refusal(prove_text(compiler, standard, reduction.text), subject) != target) {
        throw Failure("the reduced source did not reproduce the refusal a second time");
    }
    const TemporaryDirectory work;
    const std::filesystem::path reduced = work.path() / "repro.cpp";
    write_new(reduced, reduction.text);
    const ProcessResult result = compiler.run("explain", standard, reduced);
    json::Value out = write_bundle(output, standard, version, reduction.text, result);
    json::Value sizes = json::Value::object();
    sizes.set("lines_before", static_cast<double>(reduction.lines_before));
    sizes.set("lines_after", static_cast<double>(reduction.lines_after));
    sizes.set("attempts", static_cast<double>(reduction.attempts));
    out.set("reduction", std::move(sizes));
    return out;
}

} // namespace cppl::devtools
