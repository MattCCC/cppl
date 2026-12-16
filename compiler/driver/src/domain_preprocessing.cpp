#include "domain_preprocessing.hpp"

#include "arguments.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/digest.hpp"

#include <algorithm>
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <ios>
#include <map>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::detail {
namespace {

std::optional<std::string> bytes(const std::filesystem::path& path) {
    std::ifstream file(path, std::ios::binary);
    if (!file)
        return std::nullopt;
    std::ostringstream content;
    content << file.rdbuf();
    if (file.bad() || content.bad())
        return std::nullopt;
    return content.str();
}

ProcessResult failure(std::string reason) {
    return ProcessResult{.error = "protecting mathematical domain tokens (SPEC.md CXXTYPE-008): " + std::move(reason)};
}

// A pp-number cannot name a macro, including a parameter of the macro
// currently being defined. Keep the @ as a token boundary. In particular,
// the identifier before it can still expand. The marker is derived from the
// input, never a path that varies between scratch directories.
struct Domains {
    std::filesystem::path scratch;
    std::string marker;
    std::map<std::string, std::string> files;

    bool command_defines = false;

    std::optional<std::string> encode(std::string_view text) const {
        const auto offsets = frontend::domain_offsets(text);
        if (offsets.empty())
            return std::nullopt;
        std::string copy;
        std::size_t next = 0;
        for (const auto offset : offsets) {
            copy.append(text.substr(next, offset + 1 - next));
            copy += marker;
            next = offset + 1;
        }
        copy.append(text.substr(next));
        return copy;
    }

    bool protect(const std::string& path, std::string_view text) {
        if (text.contains(marker))
            return false;
        const auto copy = encode(text);
        if (!copy)
            return true;
        const auto destination = scratch / ("domain-" + std::to_string(files.size()));
        if (!write_scratch_file(destination, *copy))
            return false;
        files.emplace(path, destination.string());
        return true;
    }

    // Only -D operands are replacement lists. Compiler option values and
    // file names containing '@' retain their exact command-line spelling.
    bool protect_defines(std::vector<std::string>& command) {
        if (std::ranges::none_of(command, [](const auto& word) { return word.contains('@'); }))
            return true;
        std::vector<const char*> argv{"cppl"};
        for (const auto& word : command) {
            if (word.contains(marker))
                return false;
            argv.push_back(word.c_str());
        }
        const auto options = parse(static_cast<int>(argv.size()), argv.data());
        if (options.arguments != command || options.option_value.size() != command.size())
            return false;
        for (std::size_t i = 0; i < command.size(); ++i) {
            if (options.option_value[i] || !command[i].starts_with("-D"))
                continue;
            if (command[i] == "-D" && ++i == command.size())
                return false;
            if (auto encoded = encode(command[i])) {
                command[i] = std::move(*encoded);
                command_defines = true;
            }
        }
        return true;
    }

    ProcessResult expand(const std::string& clang, const std::vector<std::string>& arguments) const {
        if (files.empty())
            return run(clang, arguments);
        const auto overlay = file_overlay(files);
        const auto path = scratch / "domains.json";
        if (!overlay || !write_scratch_file(path, *overlay))
            return failure("could not write Clang's source overlay");
        auto command = arguments;
        command.insert(command.begin(), {"-vfsoverlay", path.string()});
        return run(clang, command);
    }
};

} // namespace

ProcessResult preprocess_domains(const std::string& clang, const std::vector<std::string>& arguments,
                                 const std::string& input, const std::filesystem::path& output, bool& restored) {
    restored = false;
    std::error_code error;
    if (!std::filesystem::is_regular_file(input, error))
        return run(clang, arguments); // Never consume a pipe ahead of Clang.
    const auto written = bytes(input);
    if (!written)
        return run(clang, arguments);
    const ScratchDirectory scratch;
    if (scratch.path().empty())
        return failure("could not create the source overlay directory");
    Domains domains{scratch.path(), "0cppl_" + source::hash_bytes(*written).to_hex() + "_", {}};
    if (!domains.protect(input, *written))
        return failure("could not protect '" + input + "'");
    auto command = arguments;
    if (!domains.protect_defines(command))
        return failure("could not identify command-line macro definitions");
    auto process = domains.expand(clang, command);
    if (!process.started || process.signaled || process.exit_code != 0)
        return process;
    auto text = bytes(output);
    if (!text)
        return failure("could not read Clang's output for '" + input + "'");
    if (!text->contains('@'))
        return process;

    // An expanded @ followed by another name is still an @. Use Clang's
    // actual include stack, including forced and transitive headers, to
    // collect their original spellings before accepting any expanded text.
    // Plain #line renames do not enter a file. Never open devices or pipes.
    const auto prefix = "@" + domains.marker;
    const auto initial = domains.files.size();
    for (auto at = text->find('@'); at != std::string::npos; at = text->find('@', at + 1)) {
        if (text->compare(at, prefix.size(), prefix) == 0)
            continue;
        const auto unit = frontend::lex(*text, input);
        for (const auto& file : unit.files()) {
            if (file == input || file.empty() || file.front() == '<' || !unit.included_at(file) ||
                domains.files.contains(file) || !std::filesystem::is_regular_file(file, error))
                continue;
            const auto header = bytes(file);
            if (!header || !domains.protect(file, *header))
                return failure("could not protect included file '" + file + "'");
        }
        break;
    }
    if (domains.files.size() != initial) {
        process = domains.expand(clang, command);
        if (!process.started || process.signaled || process.exit_code != 0)
            return process;
        text = bytes(output);
        if (!text)
            return failure("could not read the protected preprocessing of '" + input + "'");
    }
    if (domains.files.empty() && !domains.command_defines)
        return process;
    // Stringization may have copied a protected spelling into a literal.
    // Restore those copies as well, before token recognition or hashing.
    std::string decoded;
    std::size_t next = 0;
    for (;;) {
        const auto at = text->find(prefix, next);
        if (at == std::string::npos)
            break;
        decoded.append(*text, next, at + 1 - next);
        next = at + prefix.size();
        restored = true;
    }
    decoded.append(*text, next);
    if (decoded.contains(domains.marker))
        return failure("the preprocessor changed a protected spelling");
    if (restored && !write_scratch_file(output, decoded))
        return failure("could not restore the domain tokens of '" + input + "'");
    return process;
}

} // namespace cppl::driver::detail
