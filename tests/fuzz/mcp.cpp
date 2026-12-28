// cppl-mcp's standard input: the messages of an MCP client, one a line.
//
// Properties: no input ends the server or escapes it as an exception, and each
// line it answers is one JSON-RPC response, with a result or an error.

#include "cppl/devtools/mcp.hpp"

#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/temporary_directory.hpp"
#include "cppl/json/json.hpp"
#include "cppl/testing/fuzz.hpp"

#include <cstddef>
#include <cstdint>
#include <sstream>
#include <string>

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    using cppl::testing::fuzz::require;
    namespace dev = cppl::devtools;

    static const dev::TemporaryDirectory workspace;
    // No such program, so no input can run one.
    dev::McpServer server(dev::Compiler("/no/such/compiler"), workspace.path(), {}, "0");
    std::istringstream input(cppl::testing::fuzz::text({data, size}));
    std::ostringstream output;
    server.serve(input, output);

    std::istringstream answers(output.str());
    for (std::string line; std::getline(answers, line);) {
        const cppl::json::Value answer = cppl::json::parse(line);
        require(answer.find_string("jsonrpc") == "2.0", "an answer is JSON-RPC 2.0");
        require((answer.find("result") == nullptr) != (answer.find("error") == nullptr),
                "an answer holds a result or an error");
        require(answer.find("id") != nullptr, "an answer names the request");
    }
    return 0;
}
