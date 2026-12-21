#include "cppl/devtools/mcp.hpp"

#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/files.hpp"
#include "cppl/devtools/lint.hpp"
#include "cppl/devtools/lint_check.hpp"
#include "cppl/devtools/process.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/devtools/temporary_directory.hpp"
#include "cppl/json/json.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstddef>
#include <exception>
#include <filesystem>
#include <istream>
#include <optional>
#include <ostream>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::devtools {

namespace {

namespace fs = std::filesystem;
using json::Value;

constexpr std::array<std::string_view, 2> kProtocols = {"2025-11-25", "2025-06-18"};

constexpr int kParseError = -32700;
constexpr int kInvalidRequest = -32600;
constexpr int kMethodNotFound = -32601;
constexpr int kInvalidParams = -32602;
constexpr int kNotInitialized = -32002;

constexpr std::size_t kMaxSourceBytes = std::size_t{1} << 20U;
// What a reply carries of one stream or document, which a model has to read.
constexpr std::size_t kMaxReplyText = 60'000;
constexpr std::size_t kMaxMatches = 30;
constexpr std::size_t kMaxMatchLine = 1000;
// The most of a report or a lint document a reply carries whole.
constexpr std::size_t kMaxDocument = 4 * kMaxReplyText;
constexpr std::chrono::milliseconds kCompileTimeout = std::chrono::minutes(1);

Value object(json::Object members) {
    return {std::move(members)};
}

Value response(const Value& id, const char* kind, Value body) {
    return object({{"jsonrpc", "2.0"}, {"id", id}, {kind, std::move(body)}});
}

Value error(const Value& id, int code, const char* message) {
    return response(id, "error", object({{"code", code}, {"message", message}}));
}

Value text_result(const std::string& text, bool failed) {
    Value content = Value::array();
    content.push_back(object({{"type", "text"}, {"text", text}}));
    return object({{"content", std::move(content)}, {"isError", failed}});
}

Value result(const Value& value, bool failed = false) {
    return text_result(value.dump(), failed);
}

std::string shortened(const std::string& text) {
    return text.size() <= kMaxReplyText
               ? text
               : well_formed_utf8(std::string_view(text).substr(0, kMaxReplyText)) + "\n[the rest is left out]";
}

Value process_result(ProcessResult process) {
    process.out = shortened(process.out);
    process.err = shortened(process.err);
    return result(process.to_json(), !process.succeeded());
}

// JSON Schemas of the tools' arguments.

Value string_schema(std::size_t longest) {
    return object({{"type", "string"}, {"minLength", 1}, {"maxLength", static_cast<double>(longest)}});
}

template <typename Names> Value name_schema(const Names& names) {
    Value values = Value::array();
    for (const auto& name : names) {
        values.push_back(std::string(name));
    }
    return object({{"type", "string"}, {"enum", std::move(values)}});
}

Value tool(const char* name, const char* description, Value properties, std::vector<std::string> required) {
    Value names = Value::array();
    for (std::string& one : required) {
        names.push_back(std::move(one));
    }
    return object({{"name", name},
                   {"description", description},
                   {"inputSchema", object({{"type", "object"},
                                           {"properties", std::move(properties)},
                                           {"required", std::move(names)},
                                           {"additionalProperties", false}})},
                   {"annotations", object({{"readOnlyHint", true}, {"openWorldHint", false}})}});
}

// Holds arguments to the schema above, the part of JSON Schema it uses.
void check_arguments(const Value& arguments, const Value& schema) {
    const Value& properties = *schema.find("properties");
    for (const auto& [name, value] : arguments.as_object()) {
        const Value* property = properties.find(name);
        if (property == nullptr) {
            throw Failure("there is no argument '" + name + "'");
        }
        if (!value.is_string() || value.as_string().empty() || value.as_string().contains('\0')) {
            throw Failure("'" + name + "' is not a string with text in it");
        }
        const double longest = property->find_number("maxLength").value_or(static_cast<double>(kMaxReplyText));
        if (static_cast<double>(value.as_string().size()) > longest) {
            throw Failure("'" + name + "' is too long");
        }
        const Value* values = property->find("enum");
        if (values != nullptr && std::ranges::none_of(values->as_array(), [&](const Value& one) {
                return one.as_string() == value.as_string();
            })) {
            throw Failure("'" + name + "' is none of " + values->dump());
        }
    }
    for (const Value& name : schema.find("required")->as_array()) {
        if (arguments.find(name.as_string()) == nullptr) {
            throw Failure("'" + name.as_string() + "' is missing");
        }
    }
}

std::string standard(const Value& arguments) {
    return arguments.find_string("standard").value_or("c++20");
}

fs::path directory(const fs::path& path) {
    std::error_code error;
    fs::path out = fs::canonical(path, error);
    if (error || !fs::is_directory(out, error)) {
        throw Failure("'" + path.string() + "' is not a directory");
    }
    return out;
}

char lower(char character) {
    return character >= 'A' && character <= 'Z' ? static_cast<char>(character - 'A' + 'a') : character;
}

std::string lowered(std::string_view text) {
    std::string out(text);
    std::ranges::transform(out, out.begin(), lower);
    return out;
}

bool is_id(const Value& id) {
    constexpr double kLargestExact = 9007199254740991.0;
    return id.is_string() || (id.is_number() && id.as_number() == std::trunc(id.as_number()) &&
                              std::abs(id.as_number()) <= kLargestExact);
}

// A `cppl-lint` document with as many of its findings, in their order, as a
// reply carries whole; `left_out` counts the rest. Its summary still counts them.
Value within_reply(const Value& document, std::size_t& left_out) {
    left_out = 0;
    const std::size_t size = document.dump().size();
    if (size <= kMaxDocument) {
        return document;
    }
    const Value& findings = *document.find("findings");
    const std::size_t rest = size - findings.dump().size();
    std::size_t room = rest < kMaxDocument ? kMaxDocument - rest : 0;
    Value kept = Value::array();
    for (const Value& finding : findings.as_array()) {
        const std::size_t needed = finding.dump().size() + 1;
        if (left_out > 0 || needed > room) {
            ++left_out;
            continue;
        }
        room -= needed;
        kept.push_back(finding);
    }
    Value out = Value::object();
    for (const auto& [name, value] : document.as_object()) {
        out.set(name, name == "findings" ? kept : value);
    }
    return out;
}

} // namespace

McpServer::McpServer(Compiler compiler, const fs::path& workspace, const fs::path& documents, std::string version)
    : compiler_(std::move(compiler)),
      workspace_(directory(workspace)),
      version_(std::move(version)) {
    if (documents.empty()) {
        return;
    }
    documents_ = directory(documents);
    for (const fs::directory_entry& entry : fs::directory_iterator(documents_)) {
        if (entry.is_regular_file() && entry.path().extension() == ".md") {
            document_names_.push_back(entry.path().filename().string());
        }
    }
    std::ranges::sort(document_names_);
    if (!std::ranges::binary_search(document_names_, "STATUS.md")) {
        throw Failure("'" + documents.string() + "' does not hold C++L's documents");
    }
}

Value McpServer::tools() const {
    const Value path = object({{"path", string_schema(4096)}});
    Value unit = path;
    unit.set("standard", name_schema(kStandards));
    Value explained = unit;
    explained.set("obligation", string_schema(64));

    Value out = Value::array();
    out.push_back(tool("cppl_version", "The identity of the C++L compiler in use.", Value::object(), {}));
    out.push_back(tool("cppl_check", "Verify one C++L source of the workspace. Writes nothing.", unit, {"path"}));
    out.push_back(tool("cppl_prove",
                       "Verify one C++L source and list how each proof obligation ended: PROVEN, TRUSTED or "
                       "UNRESOLVED. Ordinary C++ has no obligations and is not proven by compiling.",
                       unit, {"path"}));
    out.push_back(tool("cppl_explain",
                       "Take apart the unresolved obligations of one C++L source: hypotheses, goal, counterexample. "
                       "'obligation' is an identifier cppl_prove printed, for that one alone.",
                       explained, {"path"}));
    out.push_back(tool("cppl_trust_report",
                       "Compile one C++L source into a temporary directory and return the compiler's report of what "
                       "it proved and what that rests on. Links and runs nothing.",
                       unit, {"path"}));
    out.push_back(tool("cppl_lint",
                       "Lint one C++L source of the workspace, as cppl-dev lint does: what the compiler records of it, "
                       "as findings with stable codes, levels and remediations, in a cppl-lint document. The "
                       "workspace's cppl-lint.json, if any, sets levels, budget and suppressions. A finding restates "
                       "the compiler; the linter decides nothing. Writes nothing.",
                       unit, {"path"}));
    out.push_back(
        tool("cppl_format", "The canonical formatting of one file. Does not change the file.", path, {"path"}));
    if (!documents_.empty()) {
        out.push_back(tool("cppl_capabilities",
                           "The start of STATUS.md: what this C++L provides, and what it does not yet.",
                           Value::object(), {}));
        Value query = object({{"query", string_schema(200)}});
        query.set("document", name_schema(document_names_));
        out.push_back(tool("cppl_search_docs", "Find lines of C++L's documents that contain a text, in any case.",
                           query, {"query"}));
    }
    return out;
}

// Whether `path`, with every link resolved, names something below `workspace`.
bool McpServer::in_workspace(const fs::path& path) const {
    const fs::path inside = path.lexically_relative(workspace_);
    return !inside.empty() && *inside.begin() != "..";
}

fs::path McpServer::source(const Value& arguments, bool header) const {
    const std::string given = arguments.find_string("path").value_or("");
    const fs::path relative = given;
    std::error_code problem;
    const fs::path path = fs::canonical(workspace_ / relative, problem);
    if (relative.is_absolute() || problem || !in_workspace(path)) {
        throw Failure("'" + given + "' is not a file of the workspace, named relative to it");
    }
    const std::string extension = path.extension().string();
    const bool source = extension == ".cpp" || extension == ".cc" || extension == ".cxx";
    if (!source && !(header && (extension == ".hpp" || extension == ".h"))) {
        throw Failure("'" + given + "' is not named as a C++ " + (header ? "file" : "source"));
    }
    static_cast<void>(read_text(path, kMaxSourceBytes));
    return path;
}

Value McpServer::trust_report(const Value& arguments) const {
    const fs::path path = source(arguments, false);
    const TemporaryDirectory work;
    const fs::path report = work.path() / "report.json";
    const ProcessResult process =
        compiler_.run("build", standard(arguments), path,
                      {"-c", "-o", (work.path() / "unit.o").string(), "--cppl-emit-trust-report=" + report.string()});
    if (!process.succeeded()) {
        return process_result(process);
    }
    if (!fs::exists(report)) {
        return text_result("the source holds nothing of C++L, so the compiler wrote no report", false);
    }
    const Value document = load_report(report);
    Value out = document.dump().size() <= kMaxDocument ? object({{"report", document}})
                                                       : object({{"summary", summarize(document)}});
    out.set("scope", "this source alone; nothing was linked or run");
    return result(out);
}

lint::Config McpServer::lint_config() const {
    const fs::path given = workspace_ / "cppl-lint.json";
    std::error_code problem;
    const fs::file_status status = fs::symlink_status(given, problem);
    // Only a configuration that is not there is none. One that cannot be
    // looked at is an error, not a reason to lint with the defaults.
    if (status.type() == fs::file_type::not_found) {
        return {};
    }
    if (problem) {
        throw Failure("the workspace's cppl-lint.json cannot be read: " + problem.message());
    }
    // It may be a link to a file elsewhere in the workspace, never outside it.
    const fs::path path = fs::canonical(given, problem);
    if (problem || !in_workspace(path) || !fs::is_regular_file(path, problem)) {
        throw Failure("the workspace's cppl-lint.json is not a file of the workspace");
    }
    try {
        return lint::load_config(path);
    } catch (const std::exception& wrong) {
        throw Failure("the workspace's cppl-lint.json: " + std::string(wrong.what()));
    }
}

Value McpServer::lint_source(const Value& arguments) const {
    const fs::path path = source(arguments, false);
    const lint::Config config = lint_config();
    const lint::CheckRequest request{.standard = standard(arguments), .options = {}, .timeout = kCompileTimeout};
    const std::array units{lint::check_unit(compiler_, request, path)};
    // One source is linted, not the project: what only the whole project can
    // show, a Law nothing uses or a suppression that matches nothing, is not
    // judged here, and the reply names those rules.
    const lint::Outcome outcome = lint::lint(units, config, workspace_, lint::read_source, lint::Scope::Sources);
    std::size_t left_out = 0;
    Value document = within_reply(lint::render_json(outcome, workspace_), left_out);
    // What is left without findings is the summary, whose claim statuses are
    // the compiler's own words: a compiler that writes too many is refused
    // rather than answered past the limit.
    if (document.dump().size() > kMaxDocument) {
        throw Failure("the lint document is longer than a reply carries, even without its findings");
    }
    Value out = object({{"lint", std::move(document)}});
    if (left_out > 0) {
        out.set("findings_left_out", static_cast<double>(left_out));
    }
    Value not_checked = Value::array();
    for (const lint::Rule& rule : lint::rules()) {
        if (rule.project) {
            not_checked.push_back(std::string(rule.id));
        }
    }
    out.set("not_checked", std::move(not_checked));
    out.set("scope", "this source alone, compiled with no option; the rules in not_checked are judged only over "
                     "the whole project, by cppl-dev lint");
    return result(out, outcome.exit_status() != 0);
}

Value McpServer::capabilities() const {
    const std::string status = read_text(documents_ / "STATUS.md");
    return result(object({{"compiler", compiler_.version()}, {"document", "STATUS.md"}, {"text", shortened(status)}}));
}

Value McpServer::search(const Value& arguments) const {
    const std::string query = lowered(arguments.find_string("query").value_or(""));
    const std::optional<std::string> only = arguments.find_string("document");
    Value matches = Value::array();
    for (const std::string& name : document_names_) {
        if (only && name != *only) {
            continue;
        }
        const std::string text = read_text(documents_ / name);
        std::string_view rest = text;
        for (int line = 1; !rest.empty() && matches.as_array().size() < kMaxMatches; ++line) {
            const std::size_t end = std::min(rest.find('\n'), rest.size());
            if (lowered(rest.substr(0, end)).contains(query)) {
                matches.push_back(object({{"document", name},
                                          {"line", line},
                                          {"text", well_formed_utf8(rest.substr(0, std::min(end, kMaxMatchLine)))}}));
            }
            rest.remove_prefix(std::min(end + 1, rest.size()));
        }
    }
    const bool complete = matches.as_array().size() < kMaxMatches;
    return result(object({{"matches", std::move(matches)}, {"complete", complete}}));
}

Value McpServer::run_tool(const std::string& name, const Value& arguments) const {
    if (name == "cppl_version") {
        return text_result(compiler_.version(), false);
    }
    if (name == "cppl_capabilities") {
        return capabilities();
    }
    if (name == "cppl_search_docs") {
        return search(arguments);
    }
    if (name == "cppl_trust_report") {
        return trust_report(arguments);
    }
    if (name == "cppl_lint") {
        return lint_source(arguments);
    }
    if (name == "cppl_format") {
        return process_result(run_process(compiler_.beside("cppl-format"), {source(arguments, true).string()}));
    }
    std::vector<std::string> options;
    if (const std::optional<std::string> obligation = arguments.find_string("obligation")) {
        if (obligation->find_first_not_of("0123456789abcdef") != std::string::npos) {
            throw Failure("'obligation' is not an identifier the compiler prints");
        }
        options.push_back("--cppl-obligation=" + *obligation);
    }
    const std::string command = name.substr(std::string_view("cppl_").size()); // check, prove or explain
    return process_result(compiler_.run(command, standard(arguments), source(arguments, false), options));
}

Value McpServer::call_tool(const Value& id, const Value* parameters) const {
    const std::string name = parameters == nullptr ? "" : parameters->find_string("name").value_or("");
    const Value known = tools();
    const auto definition =
        std::ranges::find_if(known.as_array(), [&](const Value& one) { return one.find_string("name") == name; });
    if (definition == known.as_array().end()) {
        return error(id, kInvalidParams, "there is no such tool");
    }
    const Value* given = parameters->find("arguments");
    const Value arguments = given == nullptr ? Value::object() : *given;
    if (!arguments.is_object()) {
        return error(id, kInvalidParams, "a tool's arguments are an object");
    }
    // What is wrong with the arguments, or with running the tool, is the
    // tool's answer: the model that called it can act on that.
    try {
        check_arguments(arguments, *definition->find("inputSchema"));
        return response(id, "result", run_tool(name, arguments));
    } catch (const std::exception& problem) {
        return response(id, "result", text_result(well_formed_utf8(problem.what()), true));
    }
}

Value McpServer::initialize(const Value& id, const Value* parameters) {
    const std::optional<std::string> asked =
        parameters == nullptr ? std::nullopt : parameters->find_string("protocolVersion");
    if (state_ != State::New || !asked) {
        return error(id, kInvalidParams, "not an initialization, or not the first");
    }
    state_ = State::Initializing;
    const bool spoken = std::ranges::find(kProtocols, *asked) != kProtocols.end();
    return response(
        id, "result",
        object({{"protocolVersion", spoken ? *asked : std::string(kProtocols.front())},
                {"capabilities", object({{"tools", Value::object()}})},
                {"serverInfo", object({{"name", "cppl-mcp"}, {"version", version_}})},
                {"instructions",
                 "Tools of the C++L compiler over one workspace. A claim is proven only when cppl_prove lists it as "
                 "PROVEN; a source that compiles may prove nothing. A verdict is about one source as it is now."}}));
}

std::optional<Value> McpServer::handle(std::string_view message) {
    Value request;
    try {
        if (well_formed_utf8(message) != message) {
            return error(Value(), kParseError, "not UTF-8");
        }
        request = parse_document(message);
    } catch (const Failure&) {
        return error(Value(), kParseError, "not JSON this server reads");
    }
    const std::optional<std::string> method = request.find_string("method");
    const Value* id = request.find("id");
    if (request.find_string("jsonrpc") != "2.0" || !method || (id != nullptr && !is_id(*id))) {
        return error(Value(), kInvalidRequest, "not a JSON-RPC request");
    }
    const Value* parameters = request.find("params");
    if (id == nullptr) {
        if (*method == "notifications/initialized" && state_ == State::Initializing) {
            state_ = State::Ready;
        }
        return std::nullopt;
    }
    if (*method == "ping") {
        return response(*id, "result", Value::object());
    }
    if (*method == "initialize") {
        return initialize(*id, parameters);
    }
    if (state_ != State::Ready) {
        return error(*id, kNotInitialized, "the session is not initialized");
    }
    if (*method == "tools/list") {
        return response(*id, "result", object({{"tools", tools()}}));
    }
    if (*method == "tools/call") {
        return call_tool(*id, parameters);
    }
    return error(*id, kMethodNotFound, "there is no such method");
}

void McpServer::serve(std::istream& input, std::ostream& output) {
    using Traits = std::istream::traits_type;
    std::string line;
    bool too_long = false;
    for (Traits::int_type next = input.get(); !Traits::eq_int_type(next, Traits::eof()) && output; next = input.get()) {
        const char byte = Traits::to_char_type(next);
        if (byte != '\n') {
            too_long = too_long || line.size() >= kMaxMcpMessageBytes;
            if (!too_long) {
                line.push_back(byte);
            }
            continue;
        }
        const std::optional<Value> answer =
            too_long ? error(Value(), kInvalidRequest, "the message is too long") : handle(line);
        if (answer) {
            output << answer->dump() << '\n' << std::flush;
        }
        line.clear();
        too_long = false;
    }
}

} // namespace cppl::devtools
