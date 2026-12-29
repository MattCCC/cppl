// An editor-side benchmark. Run any LSP server over stdio in its workspace.
#include "cppl/json/json.hpp"
#include "cppl/lsp/position.hpp"
#include "cppl/lsp/protocol.hpp"
#include "cppl/lsp/transport.hpp"
#include "cppl/lsp/uri.hpp"

#include <algorithm>
#include <array>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cmath>
#include <csignal>
#include <cstddef>
#include <exception>
#include <fcntl.h>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <optional>
#include <poll.h>
#include <ratio>
#include <signal.h>
#include <sstream>
#include <stdexcept>
#include <stdlib.h>
#include <string>
#include <string_view>
#include <sys/resource.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <system_error>
#include <thread>
#include <unistd.h>
#include <utility>
#include <vector>

namespace {
namespace fs = std::filesystem;
using cppl::json::Array;
using cppl::json::Object;
using cppl::json::Value;
using Clock = std::chrono::steady_clock;
using Time = Clock::time_point;
using Seconds = std::chrono::seconds;
using ProcessId = decltype(::fork()); // pid_t, named by the call that returns one
using std::size_t;
using std::string;
using std::string_view;
constexpr auto usage = R"(cppl-lsp-bench --name NAME --workspace DIR --file FILE --at TEXT [--at TEXT ...]
  --complete-after TEXT [--query Server] [--runs 20] [--timeout 1800]
  [--settle 10] [--json FILE] -- COMMAND [ARG ...]
Times initialization, opening, diagnostics, requests and workspace indexing.
--timeout and --settle are seconds for notifications and indexing quiet time.
--json appends one object per run. COMMAND runs inside DIR.
)";
void require(bool ok, const string& reason) {
    if (!ok)
        throw std::runtime_error(reason);
}
[[noreturn]] void fail(const char* operation) {
    throw std::system_error(errno, std::generic_category(), operation);
}
template <class T> T number(string_view s) {
    T n{};
    const char* begin = s.data();
    const char* end = begin + s.size();
    auto result = std::from_chars(begin, end, n);
    require(!s.empty() && result.ec == std::errc{} && result.ptr == end, "invalid number " + string(s));
    return n;
}
struct Options {
    string name, file, complete, query = "Server";
    fs::path workspace, json;
    std::vector<string> needles;
    size_t runs = 20;
    Clock::duration timeout = Seconds{1800}, settle = Seconds{10};
    char** command = nullptr;
};
Options options(int argc, char** argv) {
    Options o;
    int i = 1;
    while (i < argc) {
        string key = argv[i];
        if (key == "--") {
            ++i;
            break;
        }
        if (!key.starts_with('-'))
            break;
        ++i;
        auto eq = key.find('=');
        require(eq != string::npos || i < argc, "missing value for " + key);
        string val = eq == string::npos ? string(argv[i++]) : key.substr(eq + 1);
        key.resize(std::min(eq, key.size()));
        require(!val.empty(), "empty value for " + key);
        if (key == "--name")
            o.name = val;
        else if (key == "--workspace")
            o.workspace = fs::canonical(val);
        else if (key == "--file")
            o.file = val;
        else if (key == "--at")
            o.needles.push_back(val);
        else if (key == "--complete-after")
            o.complete = val;
        else if (key == "--query")
            o.query = val;
        else if (key == "--json")
            o.json = val;
        else if (key == "--runs")
            o.runs = number<size_t>(val);
        else if (key == "--timeout" || key == "--settle") {
            double n = number<double>(val);
            require(std::isfinite(n) && n >= 0 && n <= 86400, "invalid duration for " + key);
            (key == "--timeout" ? o.timeout : o.settle) =
                std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(n));
        } else
            throw std::runtime_error("unknown option " + key);
    }
    require(!o.name.empty() && !o.workspace.empty() && !o.file.empty() && !o.needles.empty() && !o.complete.empty() &&
                i < argc,
            usage);
    require(o.runs > 0 && o.runs <= 1000000 / o.needles.size(), "expected 1 to 1000000 samples per request");
    o.command = argv + i;
    return o;
}
double rounded(double n) {
    return std::nearbyint(n * 10) / 10;
}
double ms(Time start, Time end) {
    return std::chrono::duration<double, std::milli>(end - start).count();
}
string lower(string s) {
    for (char& c : s)
        if (c >= 'A' && c <= 'Z')
            c = static_cast<char>(c - 'A' + 'a');
    return s;
}
struct Pipe {
    int ends[2]{-1, -1};
    Pipe() {
        if (::pipe(&ends[0]) < 0)
            fail("pipe");
    }
    Pipe(const Pipe&) = delete;
    Pipe& operator=(const Pipe&) = delete;
    void close_end(int index) noexcept {
        if (ends[index] >= 0)
            ::close(std::exchange(ends[index], -1));
    }
    ~Pipe() {
        close_end(0);
        close_end(1);
    }
};
void nonblocking(int fd) {
    // NOLINTNEXTLINE(cppcoreguidelines-pro-type-vararg): fcntl(2) is variadic by POSIX; no argument follows.
    int flags = ::fcntl(fd, F_GETFL);
    // NOLINTNEXTLINE(cppcoreguidelines-pro-type-vararg): fcntl(2) is variadic by POSIX; the flags are an int.
    if (flags < 0 || ::fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0)
        fail("fcntl");
}
// The child owns the opposite ends. execvp receives the exact argument
// vector, including arguments with whitespace. No shell is involved.
class Process {
    Pipe input_, output_;
    ProcessId pid_ = -1;

  public:
    Process(char* const* args, const fs::path& cwd) {
        nonblocking(input_.ends[1]);
        nonblocking(output_.ends[0]);
        pid_ = ::fork();
        if (pid_ < 0)
            fail("fork");
        if (pid_ == 0) {
            if (::setpgid(0, 0) < 0 || ::chdir(cwd.c_str()) < 0 || ::dup2(input_.ends[0], STDIN_FILENO) < 0 ||
                ::dup2(output_.ends[1], STDOUT_FILENO) < 0)
                ::_exit(126);
            for (auto fd : {input_.ends[0], input_.ends[1], output_.ends[0], output_.ends[1]})
                if (fd > STDERR_FILENO)
                    ::close(fd);
            // NOLINTNEXTLINE(cppcoreguidelines-pro-type-vararg): open(2) is variadic by POSIX, and no mode is passed.
            const int sink = ::open("/dev/null", O_WRONLY);
            if (sink < 0 || ::dup2(sink, STDERR_FILENO) < 0)
                ::_exit(126);
            if (sink > STDERR_FILENO)
                ::close(sink);
            static_cast<void>(std::signal(SIGPIPE, SIG_DFL));
            ::execvp(args[0], args);
            ::_exit(127);
        }
        input_.close_end(0);
        output_.close_end(1);
    }
    Process(const Process&) = delete;
    Process& operator=(const Process&) = delete;
    ~Process() {
        if (pid_ <= 0)
            return;
        if (::kill(-pid_, SIGKILL) < 0)
            ::kill(pid_, SIGKILL);
        while (::waitpid(pid_, nullptr, 0) < 0 && errno == EINTR) {
        }
    }
    ProcessId pid() const {
        return pid_;
    }
    int in() const {
        return input_.ends[1];
    }
    int out() const {
        return output_.ends[0];
    }
    double finish() {
        input_.close_end(1);
        auto deadline = Clock::now() + Seconds{30};
        int status = 0;
        rusage usage_data{};
        for (;;) {
            auto code = ::wait4(pid_, &status, WNOHANG, &usage_data);
            if (code > 0)
                break;
            if (code < 0 && errno != EINTR)
                fail("wait4");
            require(Clock::now() < deadline, "server exit timeout");
            std::this_thread::sleep_for(std::chrono::milliseconds{5});
        }
        pid_ = -1;
        require(WIFEXITED(status) && WEXITSTATUS(status) == 0, "subprocess failed");
        // NOLINTNEXTLINE(cppcoreguidelines-pro-type-union-access): glibc declares the field inside a union.
        const auto peak = usage_data.ru_maxrss;
#ifdef __APPLE__
        return rounded(static_cast<double>(peak) / (1024 * 1024));
#else
        return rounded(static_cast<double>(peak) / 1024);
#endif
    }
};
int remaining(Time deadline) {
    auto n = std::chrono::ceil<std::chrono::milliseconds>(deadline - Clock::now()).count();
    return static_cast<int>(std::clamp<decltype(n)>(n, 0, 60000));
}
std::pair<double, double> memory(ProcessId pid) {
#ifdef __APPLE__
    string command = "/usr/bin/vmmap", flag = "--summary", id = std::to_string(pid);
    char* args[]{command.data(), flag.data(), id.data(), nullptr};
    Process process(&args[0], "/");
    string data;
    auto deadline = Clock::now() + Seconds{30};
    for (;;) {
        pollfd fd{process.out(), POLLIN, 0};
        require(Clock::now() < deadline && data.size() < size_t{16} * 1024 * 1024, "vmmap response limit");
        if (::poll(&fd, 1, remaining(deadline)) < 0) {
            if (errno == EINTR)
                continue;
            fail("vmmap poll");
        }
        std::array<char, 8192> block{};
        auto n = ::read(process.out(), block.data(), block.size());
        if (n == 0)
            break;
        if (n < 0) {
            if (errno == EINTR || errno == EAGAIN)
                continue;
            fail("vmmap read");
        }
        data.append(block.data(), static_cast<size_t>(n));
    }
    process.finish();
    std::istringstream input(data);
    double now = 0, peak = 0;
    for (string line; std::getline(input, line);) {
        if (!line.starts_with("Physical footprint"))
            continue;
        auto pos = line.find(':');
        if (pos == string::npos)
            continue;
        std::istringstream value(line.substr(pos + 1));
        double n = 0;
        char unit = 'B';
        if (!(value >> n))
            continue;
        value >> unit;
        double scale = unit == 'K' ? 1.0 / 1024 : unit == 'M' ? 1 : unit == 'G' ? 1024 : 1.0 / (1024 * 1024);
        (line.substr(0, pos).find("peak") == string::npos ? now : peak) = rounded(n * scale);
    }
    return {now, peak};
#else
    std::ifstream status("/proc/" + std::to_string(pid) + "/status");
    std::map<string, double> fields;
    for (string line; std::getline(status, line);) {
        std::istringstream input(line);
        string label, unit;
        double n = 0;
        if (input >> label >> n >> unit && unit == "kB")
            fields[label] = rounded(n / 1024);
    }
    require(fields.contains("VmRSS:") && fields.contains("VmHWM:"), "missing process memory counters");
    return {fields.at("VmRSS:"), fields.at("VmHWM:")};
#endif
}

// Keep partial frames across deadlines, including timeouts while waiting
// for optional diagnostics. Service server-to-client calls on the same loop.
class Channel {
    Process child_;
    string incoming_, outgoing_;
    size_t sent_ = 0;
    std::optional<size_t> length_;
    size_t header_size_ = 0;
    std::array<char, 65536> block_{};
    bool pump(Time deadline) {
        while (Clock::now() < deadline) {
            pollfd fds[]{{child_.out(), POLLIN, 0}, {outgoing_.empty() ? -1 : child_.in(), POLLOUT, 0}};
            int rc = ::poll(&fds[0], 2, remaining(deadline));
            if (rc < 0) {
                if (errno == EINTR)
                    continue;
                fail("poll");
            }
            if (!rc)
                continue;
            if (fds[1].revents) {
                auto n = ::write(child_.in(), outgoing_.data() + sent_, outgoing_.size() - sent_);
                if (n < 0) {
                    if (errno != EAGAIN && errno != EINTR)
                        fail("write server");
                } else
                    sent_ += static_cast<size_t>(n);
                if (sent_ == outgoing_.size()) {
                    outgoing_.clear();
                    sent_ = 0;
                }
            }
            if (fds[0].revents) {
                auto n = ::read(child_.out(), block_.data(), block_.size());
                if (n < 0) {
                    if (errno == EINTR || errno == EAGAIN)
                        continue;
                    fail("read server");
                }
                require(n != 0, "server closed stdout before replying");
                incoming_.append(block_.data(), static_cast<size_t>(n));
                require(incoming_.size() <= size_t{65} * 1024 * 1024, "server response too large");
            }
            return true;
        }
        return false;
    }
    bool frame_ready() {
        if (!header_size_) {
            size_t pos = 0;
            std::optional<size_t> bytes;
            for (;;) {
                auto end = incoming_.find('\n', pos);
                require((end == string::npos ? incoming_.size() : end) < 8192, "header too large");
                if (end == string::npos)
                    return false;
                string_view line(incoming_.data() + pos, end - pos);
                pos = end + 1;
                if (line.ends_with('\r'))
                    line.remove_suffix(1);
                if (line.empty())
                    break;
                auto colon = line.find(':');
                if (colon == string_view::npos || lower(string(line.substr(0, colon))) != "content-length")
                    continue;
                require(!bytes, "duplicate Content-Length");
                line.remove_prefix(colon + 1);
                while (line.starts_with(' ') || line.starts_with('\t'))
                    line.remove_prefix(1);
                while (line.ends_with(' ') || line.ends_with('\t'))
                    line.remove_suffix(1);
                bytes = number<size_t>(line);
            }
            require(bytes && *bytes > 0 && *bytes <= size_t{64} * 1024 * 1024, "invalid Content-Length");
            length_ = bytes;
            header_size_ = pos;
        }
        return length_ && incoming_.size() - header_size_ >= *length_;
    }

  public:
    explicit Channel(const Options& o) : child_(o.command, o.workspace) {}
    void send(const Value& message) {
        std::ostringstream wire;
        cppl::lsp::write_message(wire, message.dump());
        outgoing_ += wire.str();
        auto deadline = Clock::now() + Seconds{30};
        while (!outgoing_.empty())
            require(pump(deadline), "server write timeout");
    }
    std::optional<Value> receive(Time deadline) {
        while (!frame_ready())
            if (!pump(deadline))
                return {};
        if (!length_)
            throw std::logic_error("frame without a length");
        auto frame = cppl::json::parse(string_view(incoming_).substr(header_size_, *length_));
        incoming_.erase(0, header_size_ + *length_);
        header_size_ = 0;
        length_.reset();
        require(frame.is_object(), "invalid JSON-RPC response");
        return frame;
    }
    void finish(Value& results) {
        auto [now, peak] = memory(child_.pid());
        results.set("memory_mib", now);
        results.set("peak_memory_mib", peak);
    }
    double reap() {
        return child_.finish();
    }
};
bool nonempty(const Value* v) {
    if (!v || v->is_null())
        return false;
    if (v->is_array())
        return !v->as_array().empty();
    if (v->is_string())
        return !v->as_string().empty();
    if (v->is_object())
        return !v->as_object().empty();
    if (v->is_boolean())
        return v->as_boolean();
    return v->as_number() != 0;
}
bool answered(const Value& response) {
    const auto* v = response.find("result");
    if (v)
        for (auto field : {"items", "contents"})
            if (auto* part = v->find(field))
                return nonempty(part);
    return nonempty(v);
}
struct Samples {
    std::vector<double> values;
    size_t answers = 0;
    Value summary() {
        std::sort(values.begin(), values.end());
        auto n = values.size();
        require(n > 0, "empty samples");
        const auto p95 = static_cast<size_t>(std::nearbyint(.95 * static_cast<double>(n - 1)));
        return Object{{"median_ms", rounded((values[(n - 1) / 2] + values[n / 2]) / 2)},
                      {"p95_ms", rounded(values.at(p95))},
                      {"n", static_cast<double>(n)},
                      {"answered", static_cast<double>(answers)}};
    }
};
class Server {
    Channel channel_;
    string uri_;
    int id_ = 0;
    std::map<string, bool> tokens_;
    std::optional<Time> diagnosed_, indexed_;
    void notification(const Value& message, Time when) {
        auto method = message.find_string("method");
        const Value* params = message.find("params");
        if (auto* id = message.find("id")) {
            Value result;
            if (method == "workspace/configuration" && params) {
                auto* items = params->find("items");
                result = Array(items ? items->as_array().size() : 0);
            }
            channel_.send(Object{{"jsonrpc", "2.0"}, {"id", *id}, {"result", result}});
            return;
        }
        if (!params)
            return;
        if (method == "textDocument/publishDiagnostics" && !diagnosed_ && params->find_string("uri") == uri_)
            diagnosed_ = when;
        if (method != "$/progress")
            return;
        auto* value = params->find("value");
        auto* token = params->find("token");
        if (!value || !token)
            return;
        auto kind = value->find_string("kind");
        if (kind == "begin") {
            require(tokens_.size() < 65536, "too many progress tokens");
            tokens_[token->dump()] = lower(value->find_string("title").value_or("")).find("index") != string::npos;
        } else if (kind == "end") {
            auto it = tokens_.find(token->dump());
            if (it != tokens_.end()) {
                if (it->second)
                    indexed_ = when;
                tokens_.erase(it);
            }
        }
    }
    bool consume(Time deadline) {
        auto message = channel_.receive(deadline);
        if (!message)
            return false;
        require(message->find("method"), "unexpected response");
        notification(*message, Clock::now());
        return true;
    }

  public:
    Server(const Options& o, const string& uri) : channel_(o), uri_(uri) {}
    void notify(const string& method, const Value& params) {
        channel_.send(Object{{"jsonrpc", "2.0"}, {"method", method}, {"params", params}});
    }
    void request(const string& method, const Value& params, Samples* samples = nullptr) {
        auto start = Clock::now();
        auto deadline = start + (method == "shutdown" ? Seconds{30} : Seconds{600});
        channel_.send(Object{{"jsonrpc", "2.0"}, {"id", ++id_}, {"method", method}, {"params", params}});
        for (;;) {
            auto message = channel_.receive(deadline);
            auto now = Clock::now();
            if (!message || now > deadline)
                throw std::runtime_error("timeout on " + method);
            if (message->find("method")) {
                notification(*message, now);
                continue;
            }
            require(message->find_number("id") == id_, "unexpected response id");
            require(message->find("result") || message->find("error"), "response without result or error");
            if (method == "initialize" || method == "shutdown")
                require(!message->find("error"), "failed " + method);
            if (samples) {
                samples->values.push_back(ms(start, now));
                samples->answers += answered(*message) ? 1U : 0U;
            }
            return;
        }
    }
    Value diagnostics(Time opened, Clock::duration timeout) {
        auto deadline = Clock::now() + timeout;
        while (!diagnosed_ && Clock::now() < deadline && consume(deadline)) {
        }
        return diagnosed_ ? Value(rounded(ms(opened, *diagnosed_))) : Value{};
    }
    Value indexing(Time start, const Options& options) {
        auto deadline = Clock::now() + options.timeout;
        for (;;) {
            bool active = std::any_of(tokens_.begin(), tokens_.end(), [](const auto& pair) { return pair.second; });
            auto until = indexed_ && !active ? *indexed_ + options.settle : deadline;
            if (Clock::now() >= until || !consume(until))
                break;
        }
        return indexed_ ? Value(rounded(ms(start, *indexed_))) : Value{};
    }
    void finish(Value& results) {
        channel_.finish(results);
        request("shutdown", nullptr);
        notify("exit", nullptr);
        results.set("peak_resident_mib", channel_.reap());
    }
};

Value measure(const Options& o) {
    auto path = fs::canonical(o.workspace / o.file);
    std::ifstream input(path, std::ios::binary);
    require(input.good(), "cannot open " + path.string());
    std::ostringstream data;
    data << input.rdbuf();
    require(!input.bad(), "cannot read " + path.string());
    string text = std::move(data).str();
    auto uri = cppl::lsp::path_to_uri(path.string());
    auto root = cppl::lsp::path_to_uri(o.workspace.string());
    cppl::lsp::PositionMapper mapper(text);
    auto position = [&](const string& needle, bool after) {
        auto pos = text.find(needle);
        require(pos != string::npos, "'" + needle + "' is not in the file");
        const auto point = mapper.byte_offset_to_position(pos + (after ? needle.size() : 0));
        return Value(Object{{"line", point.line}, {"character", point.character}});
    };
    Array points;
    for (auto& needle : o.needles)
        points.push_back(position(needle, false));
    auto complete = position(o.complete, true);
    Value results = Object{{"server", o.name}, {"workspace", o.workspace.string()}, {"file", o.file}};
    auto spawned = Clock::now();
    Server server(o, uri);
    const auto capabilities = cppl::json::parse(R"({
        "window":{"workDoneProgress":true},
        "workspace":{"workspaceFolders":true,"configuration":true,"symbol":{}},
        "textDocument":{
            "hover":{"contentFormat":["markdown","plaintext"]},
            "completion":{"completionItem":{"snippetSupport":true}},
            "documentSymbol":{"hierarchicalDocumentSymbolSupport":true},
            "publishDiagnostics":{},"rename":{"prepareSupport":true}
        }
    })");
    server.request("initialize", Object{{"processId", static_cast<int>(::getpid())},
                                        {"rootUri", root},
                                        {"capabilities", capabilities},
                                        {"workspaceFolders",
                                         Array{Object{{"uri", root}, {"name", o.workspace.filename().string()}}}}});
    results.set("initialize_ms", rounded(ms(spawned, Clock::now())));
    auto initialized = Clock::now();
    server.notify("initialized", Object{});
    const Value document = Object{{"uri", uri}};
    auto opened = Clock::now();
    server.notify(
        "textDocument/didOpen",
        Object{{"textDocument", Object{{"uri", uri}, {"languageId", "cpp"}, {"version", 1}, {"text", text}}}});
    server.request("textDocument/hover", Object{{"textDocument", document}, {"position", points.front()}});
    results.set("first_hover_ms", rounded(ms(opened, Clock::now())));
    results.set("diagnostics_ms", server.diagnostics(opened, o.timeout));
    Samples hover, definition, references, symbols, completion, workspace;
    for (size_t i = 0; i < o.runs; ++i) {
        for (auto& point : points) {
            Object params{{"textDocument", document}, {"position", point}};
            server.request("textDocument/hover", params, &hover);
            server.request("textDocument/definition", params, &definition);
            params.emplace_back("context", Object{{"includeDeclaration", true}});
            server.request("textDocument/references", params, &references);
        }
        server.request("textDocument/documentSymbol", Object{{"textDocument", document}}, &symbols);
        server.request("textDocument/completion", Object{{"textDocument", document}, {"position", complete}},
                       &completion);
    }
    results.set("hover", hover.summary());
    results.set("definition", definition.summary());
    results.set("references", references.summary());
    results.set("documentSymbol", symbols.summary());
    results.set("completion", completion.summary());
    results.set("indexed_ms", server.indexing(initialized, o));
    for (size_t i = 0; i < o.runs; ++i)
        server.request("workspace/symbol", Object{{"query", o.query}}, &workspace);
    results.set("workspace_symbol", workspace.summary());
    server.finish(results);
    return results;
}
} // namespace
int main(int argc, char** argv) {
    if (argc == 2 && (string_view(argv[1]) == "--help" || string_view(argv[1]) == "-h")) {
        std::cout << usage;
        return 0;
    }
    try {
        static_cast<void>(std::signal(SIGPIPE, SIG_IGN));
        auto opts = options(argc, argv);
        auto results = measure(opts);
        if (!opts.json.empty()) {
            std::ofstream out(opts.json, std::ios::app);
            out << results.dump() << '\n';
            out.close();
            require(bool(out), "cannot append " + opts.json.string());
        }
        for (const auto& [key, v] : results.as_object())
            std::cout << std::left << std::setw(19) << key << "  " << (v.is_string() ? v.as_string() : v.dump())
                      << '\n';
        return std::cout ? 0 : 1;
    } catch (const std::exception& e) {
        std::cerr << "cppl-lsp-bench: " << e.what() << '\n';
        return 1;
    }
}
