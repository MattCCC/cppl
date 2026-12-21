// The Model Context Protocol server: its session, its limits, and the paths and
// arguments its tools refuse before anything is run.

#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/files.hpp"
#include "cppl/devtools/mcp.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/devtools/temporary_directory.hpp"
#include "cppl/json/json.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <filesystem>
#include <sstream>
#include <string>
#include <string_view>
#include <system_error>

using namespace cppl::devtools;
using cppl::json::Value;

namespace fs = std::filesystem;

namespace {

// A server whose compiler answers with the arguments it was run with or, given
// `results`, a compiler whose `check` refuses with that document and notes its
// arguments in `runs`.
struct Session {
    TemporaryDirectory directory;
    McpServer server;

    explicit Session(bool documents = false, std::string_view results = {})
        : server(start(directory.path(), documents, results)) {}

    static McpServer start(const fs::path& root, bool documents, std::string_view results) {
        fs::create_directories(root / "workspace" / "src");
        fs::create_directory(root / "docs");
        write_new(root / "workspace" / "src" / "a.cpp", "int a;\n");
        write_new(root / "workspace" / "src" / "a.txt", "text");
        write_new(root / "outside.cpp", "int secret;\n");
        fs::create_symlink(root / "outside.cpp", root / "workspace" / "link.cpp");
        write_new(root / "docs" / "STATUS.md", "# Status\nLoops are Verified.\n");
        write_new(root / "docs" / "SPEC.md", "A loop needs an invariant.\n");
        std::string compiler = "echo";
        if (!results.empty()) {
            write_new(root / "check.json", results);
            compiler = (root / "cppl").string();
            write_new(compiler, "#!/bin/sh\nprintf '%s\\n' \"$*\" >> \"$(dirname \"$0\")/runs\"\n"
                                "[ \"$1\" = check ] || exit 2\ncat \"$(dirname \"$0\")/check.json\"\nexit 1\n");
            fs::permissions(compiler, fs::perms::owner_all);
        }
        return {Compiler(compiler), root / "workspace", documents ? root / "docs" : fs::path(), "1"};
    }
    // The answer, null when there is none.
    Value send(const std::string& message) {
        return server.handle(message).value_or(Value());
    }
    void open() {
        static_cast<void>(
            send(R"({"jsonrpc":"2.0","id":0,"method":"initialize","params":{"protocolVersion":"2025-11-25"}})"));
        static_cast<void>(send(R"({"jsonrpc":"2.0","method":"notifications/initialized"})"));
    }
    // The text a tool answers, after "ok: " or "failed: ".
    std::string call(const std::string& name, const std::string& arguments) {
        const Value answer = send(R"({"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":")" + name +
                                  R"(","arguments":)" + arguments + "}}");
        const Value* result = answer.find("result");
        if (result == nullptr) {
            return "error";
        }
        return (result->find("isError")->as_boolean() ? "failed: " : "ok: ") +
               result->find("content")->as_array().front().find("text")->as_string();
    }
};

// A `cppl-diagnostics-1` document of a unit the compiler refused, with one
// error diagnostic a line, each message but the last at least `message_size`
// bytes.
std::string refusal(std::size_t diagnostics, std::size_t message_size = 20) {
    const std::string file = "/project/src/a.cpp";
    std::string list;
    for (std::size_t index = 0; index < diagnostics; ++index) {
        std::string message = "error " + std::to_string(index) + " ";
        if (index + 1 < diagnostics) {
            message.resize(std::max(message_size, message.size()), 'x');
        }
        list += index == 0 ? "" : ",";
        list += R"({"severity":"error","category":"cpp-semantic","location":{"file":")";
        list += file;
        list += R"(","line":)";
        list += std::to_string(index + 1);
        list += R"(,"column":1},"message":")";
        list += message;
        list += R"(","notes":[]})";
    }
    return R"({"schema":"cppl-diagnostics-1","command":"check","complete":true,"diagnostics":[)" + list +
           R"(],"claims":[],"obligations":[],"selection_found":true})";
}

double code(const Value& answer) {
    return answer.find("error")->find("code")->as_number();
}

} // namespace

CPPL_TEST(a_session_is_opened_before_its_tools_are_used) {
    Session session;
    const std::string list = R"({"jsonrpc":"2.0","id":"x","method":"tools/list"})";
    CPPL_CHECK_EQ(code(session.send(list)), -32002.0);
    CPPL_CHECK(session.send(R"({"jsonrpc":"2.0","id":5,"method":"ping"})").find("result") != nullptr);
    session.open();
    const Value answer = session.send(list);
    CPPL_CHECK_EQ(answer.find("id")->as_string(), "x");
    CPPL_CHECK_EQ(answer.find("result")->find("tools")->as_array().size(), 7u);
    CPPL_CHECK_EQ(code(session.send(R"({"jsonrpc":"2.0","id":2,"method":"resources/list"})")), -32601.0);
}

CPPL_TEST(a_protocol_revision_is_agreed_on) {
    const auto agreed = [](const std::string& asked) {
        Session session;
        return session
            .send(R"({"jsonrpc":"2.0","id":0,"method":"initialize","params":{"protocolVersion":")" + asked + R"("}})")
            .find("result")
            ->find_string("protocolVersion");
    };
    CPPL_CHECK(agreed("2025-06-18") == "2025-06-18");
    CPPL_CHECK(agreed("2025-11-25") == "2025-11-25");
    CPPL_CHECK(agreed("1999-01-01") == "2025-11-25");
}

CPPL_TEST(a_message_that_is_no_request_is_answered_with_an_error) {
    Session session;
    CPPL_CHECK_EQ(code(session.send("{")), -32700.0);
    CPPL_CHECK_EQ(code(session.send("")), -32700.0);
    CPPL_CHECK_EQ(code(session.send("\"\xFF\"")), -32700.0);
    CPPL_CHECK_EQ(code(session.send(R"({"jsonrpc":"2.0","id":1,"method":"ping","method":"ping"})")), -32700.0);
    CPPL_CHECK_EQ(code(session.send("[]")), -32600.0);
    CPPL_CHECK_EQ(code(session.send("null")), -32600.0);
    CPPL_CHECK_EQ(code(session.send(R"({"jsonrpc":"1.0","id":1,"method":"ping"})")), -32600.0);
    CPPL_CHECK_EQ(code(session.send(R"({"jsonrpc":"2.0","id":null,"method":"ping"})")), -32600.0);
    CPPL_CHECK(session.send(R"({"jsonrpc":"2.0","method":"notifications/cancelled"})").is_null());
}

CPPL_TEST(a_tool_runs_the_compiler_with_the_arguments_it_takes_alone) {
    Session session;
    session.open();
    const std::string path = fs::canonical(session.directory.path()).string() + "/workspace/src/a.cpp";
    CPPL_CHECK(session.call("cppl_check", R"({"path":"src/a.cpp"})").contains("check -std=c++20 " + path));
    CPPL_CHECK(
        session.call("cppl_check", R"({"path":"src/a.cpp","standard":"c++26"})").contains("check -std=c++26 " + path));
    CPPL_CHECK(session.call("cppl_explain", R"({"path":"src/a.cpp","standard":"c++23","obligation":"1f"})")
                   .contains("explain -std=c++23 --cppl-obligation=1f " + path));
    CPPL_CHECK(session.call("cppl_check", R"({"path":"src/a.cpp"})").starts_with("ok: "));
}

CPPL_TEST(a_path_outside_the_workspace_is_refused) {
    Session session;
    session.open();
    const std::string absolute = session.directory.path().string() + "/workspace/src/a.cpp";
    for (const std::string& path :
         {std::string("../outside.cpp"), std::string("link.cpp"), std::string("src/../../outside.cpp"), absolute,
          std::string("src"), std::string("."), std::string("src/a.txt"), std::string("absent.cpp"),
          std::string("-o.cpp")}) {
        CPPL_CHECK(session.call("cppl_check", R"({"path":")" + path + R"("})").starts_with("failed: "));
        CPPL_CHECK(session.call("cppl_lint", R"({"path":")" + path + R"("})").starts_with("failed: "));
    }
}

CPPL_TEST(arguments_a_tool_does_not_take_are_refused) {
    Session session;
    session.open();
    CPPL_CHECK(session.call("cppl_check", "{}").starts_with("failed: "));
    CPPL_CHECK(session.call("cppl_check", R"({"path":1})").starts_with("failed: "));
    CPPL_CHECK(session.call("cppl_check", R"({"path":""})").starts_with("failed: "));
    CPPL_CHECK(session.call("cppl_check", R"({"path":"src/a.cpp\u0000"})").starts_with("failed: "));
    CPPL_CHECK(session.call("cppl_check", R"({"path":"src/a.cpp","flags":"-fplugin=x"})").starts_with("failed: "));
    CPPL_CHECK(session.call("cppl_check", R"({"path":"src/a.cpp","standard":"c++11"})").starts_with("failed: "));
    CPPL_CHECK(session.call("cppl_explain", R"({"path":"src/a.cpp","obligation":"1 -o x"})").starts_with("failed: "));
    CPPL_CHECK_EQ(session.call("cppl_check", "[]"), "error");
    CPPL_CHECK_EQ(session.call("cppl_run", "{}"), "error");
    CPPL_CHECK_EQ(session.call("cppl_capabilities", "{}"), "error");
}

CPPL_TEST(lint_reports_the_compilers_results_as_a_lint_document) {
    Session session(false, refusal(1));
    session.open();
    const fs::path workspace = fs::canonical(session.directory.path() / "workspace");
    const std::string answer = session.call("cppl_lint", R"({"path":"src/a.cpp","standard":"c++23"})");
    CPPL_CHECK(answer.starts_with("failed: "));
    CPPL_CHECK(answer.contains(R"("format":"cppl-lint","version":1)"));
    CPPL_CHECK(answer.contains(R"("rule":"cppl.compiler.cpp-semantic")"));
    CPPL_CHECK(answer.contains(R"("exit_status":1)"));
    CPPL_CHECK(answer.contains(R"("scope":"this source alone)"));
    CPPL_CHECK(!answer.contains("findings_left_out"));
    // One compile, of the source alone, for its results: a refused unit has no
    // trust report to ask for.
    CPPL_CHECK_EQ(read_text(session.directory.path() / "runs"),
                  "check -std=c++23 --cppl-json " + (workspace / "src" / "a.cpp").string() + "\n");
}

CPPL_TEST(lint_without_a_document_is_an_error_finding) {
    Session session;
    session.open();
    const std::string answer = session.call("cppl_lint", R"({"path":"src/a.cpp"})");
    CPPL_CHECK(answer.starts_with("failed: "));
    CPPL_CHECK(answer.contains(R"("rule":"cppl.results.missing")"));
    CPPL_CHECK(answer.contains(R"("complete":false)"));
}

CPPL_TEST(lint_applies_the_workspaces_configuration) {
    Session session(false, refusal(1));
    session.open();
    const fs::path config = session.directory.path() / "workspace" / "cppl-lint.json";
    write_new(config, R"({"format":"cppl-lint-config","version":1,"max_warnings":3})");
    CPPL_CHECK(session.call("cppl_lint", R"({"path":"src/a.cpp"})").contains(R"("max_warnings":3)"));
    fs::remove(config);
    write_new(config, R"({"format":"cppl-lint-config","version":1,"rules":{"cppl.no-such-rule":"off"}})");
    const std::string unknown = session.call("cppl_lint", R"({"path":"src/a.cpp"})");
    CPPL_CHECK(unknown.starts_with("failed: the workspace's cppl-lint.json: "));
    CPPL_CHECK(unknown.contains("cppl.no-such-rule"));
    fs::remove(config);
    write_new(config, R"({"format":"cppl-lint-config","version":1,"rules":{"cppl.results.missing":"off"}})");
    CPPL_CHECK(session.call("cppl_lint", R"({"path":"src/a.cpp"})").starts_with("failed: the workspace's"));
    // One source is not the project: whether a suppression matched nothing,
    // for this file, a directory or every file, is not judged, and the reply
    // says which rules were not. A budget of none still passes.
    for (const std::string path : {"src/other.cpp", "lib/", "src/a.cpp", "src/", ""}) {
        fs::remove(config);
        write_new(config, R"({"format":"cppl-lint-config","version":1,"max_warnings":0,"suppressions":[)"
                          R"({"rule":"cppl.contract.vacuous","path":")" +
                              path + R"(","reason":"r"}]})");
        const std::string answer = session.call("cppl_lint", R"({"path":"src/a.cpp"})");
        CPPL_CHECK(!answer.contains(R"("rule":"cppl.lint.suppression-unused")"));
        CPPL_CHECK(answer.contains(R"("warnings":0)"));
        CPPL_CHECK(
            answer.contains(R"("not_checked":["cppl.law.unused","cppl.proof.unused","cppl.lint.suppression-unused"])"));
    }
    // A configuration outside the workspace is not read through a link.
    fs::remove(config);
    write_new(session.directory.path() / "outside.json", R"({"format":"cppl-lint-config","version":1})");
    fs::create_symlink(session.directory.path() / "outside.json", config);
    CPPL_CHECK_EQ(session.call("cppl_lint", R"({"path":"src/a.cpp"})"),
                  "failed: the workspace's cppl-lint.json is not a file of the workspace");
    // One elsewhere in the workspace is, and a link to a directory is not.
    fs::remove(config);
    const fs::path kept = session.directory.path() / "workspace" / "config";
    fs::create_directories(kept);
    write_new(kept / "cppl-lint.json", R"({"format":"cppl-lint-config","version":1,"max_warnings":7})");
    fs::create_symlink(kept / "cppl-lint.json", config);
    CPPL_CHECK(session.call("cppl_lint", R"({"path":"src/a.cpp"})").contains(R"("max_warnings":7)"));
    fs::remove(config);
    fs::create_directory_symlink(kept, config);
    CPPL_CHECK_EQ(session.call("cppl_lint", R"({"path":"src/a.cpp"})"),
                  "failed: the workspace's cppl-lint.json is not a file of the workspace");
}

CPPL_TEST(lint_leaves_out_findings_past_what_a_reply_carries) {
    constexpr std::size_t kMany = 100;
    Session session(false, refusal(kMany, 5000));
    session.open();
    const std::string answer = session.call("cppl_lint", R"({"path":"src/a.cpp"})");
    CPPL_CHECK(answer.starts_with("failed: "));
    const Value reply = parse_document(answer.substr(std::string_view("failed: ").size()));
    const Value& document = *reply.find("lint");
    const double shown = static_cast<double>(document.find("findings")->as_array().size());
    CPPL_CHECK(shown > 0.0);
    CPPL_CHECK(reply.find_number("findings_left_out").has_value());
    CPPL_CHECK_EQ(shown + reply.find_number("findings_left_out").value_or(0.0), static_cast<double>(kMany));
    CPPL_CHECK_EQ(document.find("summary")->find_number("errors").value_or(0.0), static_cast<double>(kMany));
    CPPL_CHECK(document.dump().size() <= 240'000u);
    // The findings shown are the first, in their order, though the short last
    // one would fit.
    const auto& findings = document.find("findings")->as_array();
    CPPL_CHECK(findings.front().find_string("message").value_or("").starts_with("error 0 "));
    CPPL_CHECK(findings.back().find_string("message").value_or("").starts_with(
        "error " + std::to_string(findings.size() - 1) + " "));
}

CPPL_TEST(lint_refuses_a_configuration_it_cannot_look_at) {
    // A workspace whose path leaves room for a source but not for the
    // configuration's name: looking for it fails, which is not the same as
    // there being none, so the call fails rather than lint with the defaults.
    const auto too_long = [](const fs::path& path) {
        std::error_code problem;
        static_cast<void>(fs::symlink_status(path, problem));
        return problem == std::errc::filename_too_long;
    };
    const TemporaryDirectory directory;
    fs::path workspace = fs::canonical(directory.path());
    const std::string wide(100, 'w');
    while (!too_long(workspace / wide / "cppl-lint.json")) {
        workspace /= wide;
    }
    // Two bytes a step, so the step past the limit leaves "a.cpp", nine bytes
    // shorter than the configuration's name, within it.
    while (!too_long(workspace / "cppl-lint.json")) {
        workspace /= "w";
    }
    CPPL_CHECK(!too_long(workspace / "a.cpp"));
    fs::create_directories(workspace);
    write_new(workspace / "a.cpp", "int a;\n");
    McpServer server(Compiler("echo"), workspace, {}, "1");
    static_cast<void>(
        server.handle(R"({"jsonrpc":"2.0","id":0,"method":"initialize","params":{"protocolVersion":"2025-11-25"}})"));
    static_cast<void>(server.handle(R"({"jsonrpc":"2.0","method":"notifications/initialized"})"));
    const Value answer =
        server
            .handle(
                R"({"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"cppl_lint","arguments":{"path":"a.cpp"}}})")
            .value_or(Value());
    const Value* result = answer.find("result");
    CPPL_CHECK(result != nullptr);
    if (result != nullptr) {
        CPPL_CHECK(result->find("isError")->as_boolean());
        CPPL_CHECK(result->find("content")->as_array().front().find_string("text").value_or("").starts_with(
            "the workspace's cppl-lint.json cannot be read: "));
    }
}

CPPL_TEST(lint_refuses_a_summary_longer_than_a_reply_carries) {
    // The summary counts the claims by the compiler's own status words, so a
    // compiler that writes thousands of them gives a summary no reply carries.
    std::string claims;
    for (std::size_t index = 0; index < 8000; ++index) {
        claims += std::string(index == 0 ? "" : ",") + R"({"kind":"contract","subject":"f","location":)" +
                  R"({"file":"/project/src/a.cpp","line":1,"column":1},"status":"STATUS-)" + std::to_string(index) +
                  std::string(30, 'x') + R"(","identity":null,"correctness":null,"vacuous":null,"obligations":[]})";
    }
    std::string results = refusal(1);
    results.replace(results.find(R"("claims":[])"), std::string_view(R"("claims":[])").size(),
                    R"("claims":[)" + claims + "]");
    Session session(false, results);
    session.open();
    CPPL_CHECK_EQ(session.call("cppl_lint", R"({"path":"src/a.cpp"})"),
                  "failed: the lint document is longer than a reply carries, even without its findings");
}

CPPL_TEST(the_documents_are_searched_when_they_are_given) {
    Session session(true);
    session.open();
    const std::string all = session.call("cppl_search_docs", R"({"query":"LOOP"})");
    CPPL_CHECK(all.contains(R"("document":"SPEC.md","line":1)"));
    CPPL_CHECK(all.contains(R"("document":"STATUS.md","line":2)"));
    const std::string one = session.call("cppl_search_docs", R"({"query":"loop","document":"SPEC.md"})");
    CPPL_CHECK(!one.contains("STATUS.md"));
    CPPL_CHECK(
        session.call("cppl_search_docs", R"({"query":"a","document":"../outside.cpp"})").starts_with("failed: "));
}

CPPL_TEST(a_message_over_the_limit_is_refused_and_the_next_is_read) {
    Session session;
    std::istringstream input(std::string(2 * kMaxMcpMessageBytes, ' ') + "\n" +
                             R"({"jsonrpc":"2.0","id":7,"method":"ping"})" + "\n" + R"({"unfinished)");
    std::ostringstream output;
    session.server.serve(input, output);
    std::istringstream answers(output.str());
    std::string first;
    std::string second;
    std::string third;
    std::getline(answers, first);
    std::getline(answers, second);
    CPPL_CHECK_EQ(code(parse_document(first)), -32600.0);
    CPPL_CHECK_EQ(parse_document(second).find("id")->as_number(), 7.0);
    CPPL_CHECK(!std::getline(answers, third));
}
