// The Model Context Protocol server: its session, its limits, and the paths and
// arguments its tools refuse before anything is run.

#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/files.hpp"
#include "cppl/devtools/mcp.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/json/json.hpp"
#include "cppl/testing/test.hpp"

#include <filesystem>
#include <sstream>
#include <string>

using namespace cppl::devtools;
using cppl::json::Value;

namespace fs = std::filesystem;

namespace {

// A server whose compiler answers with the arguments it was run with.
struct Session {
    TemporaryDirectory directory;
    McpServer server;

    explicit Session(bool documents = false) : server(start(directory.path(), documents)) {}

    static McpServer start(const fs::path& root, bool documents) {
        fs::create_directories(root / "workspace" / "src");
        fs::create_directory(root / "docs");
        write_new(root / "workspace" / "src" / "a.cpp", "int a;\n");
        write_new(root / "workspace" / "src" / "a.txt", "text");
        write_new(root / "outside.cpp", "int secret;\n");
        fs::create_symlink(root / "outside.cpp", root / "workspace" / "link.cpp");
        write_new(root / "docs" / "STATUS.md", "# Status\nLoops are Verified.\n");
        write_new(root / "docs" / "SPEC.md", "A loop needs an invariant.\n");
        return {Compiler("echo"), root / "workspace", documents ? root / "docs" : fs::path(), "1"};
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
    CPPL_CHECK_EQ(answer.find("result")->find("tools")->as_array().size(), 6u);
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
