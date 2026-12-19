#pragma once

// A Model Context Protocol server over standard input and output, protocol
// revisions 2025-11-25 and 2025-06-18: one JSON-RPC message a line. Its tools
// run the compiler on the files of one workspace and pass on what it says.

#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/lint.hpp"
#include "cppl/json/json.hpp"

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <iosfwd>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::devtools {

inline constexpr std::size_t kMaxMcpMessageBytes = std::size_t{512} << 10U;

class McpServer {
  public:
    // `documents` is a directory of the language's documents, empty when the
    // tools that read them are not offered. Throws Failure when either
    // directory is not one.
    McpServer(Compiler compiler, const std::filesystem::path& workspace, const std::filesystem::path& documents,
              std::string version);

    // Answers one message, or nothing when it asks for no answer. Never throws
    // for what a message says.
    [[nodiscard]] std::optional<json::Value> handle(std::string_view message);

    // Answers every message until the input ends.
    void serve(std::istream& input, std::ostream& output);

  private:
    enum class State : std::uint8_t { New, Initializing, Ready };

    [[nodiscard]] json::Value initialize(const json::Value& id, const json::Value* parameters);
    [[nodiscard]] json::Value call_tool(const json::Value& id, const json::Value* parameters) const;
    [[nodiscard]] json::Value run_tool(const std::string& name, const json::Value& arguments) const;
    [[nodiscard]] json::Value tools() const;

    [[nodiscard]] bool in_workspace(const std::filesystem::path& path) const;
    [[nodiscard]] std::filesystem::path source(const json::Value& arguments, bool header) const;
    [[nodiscard]] json::Value trust_report(const json::Value& arguments) const;
    [[nodiscard]] lint::Config lint_config() const;
    [[nodiscard]] json::Value lint_source(const json::Value& arguments) const;
    [[nodiscard]] json::Value capabilities() const;
    [[nodiscard]] json::Value search(const json::Value& arguments) const;

    Compiler compiler_;
    std::filesystem::path workspace_;
    std::filesystem::path documents_;
    std::vector<std::string> document_names_;
    std::string version_;
    State state_ = State::New;
};

} // namespace cppl::devtools
