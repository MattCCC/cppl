// The `cppl-diagnostics-1` document of an editor's compile
// (cppl::driver::check_json) is the one `cppl check --cppl-json` prints for the
// same file: the same writer, over what the same pipeline recorded, with
// nothing compiled again.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/driver/driver.hpp"
#include "cppl/json/json.hpp"
#include "cppl/testing/test.hpp"

#include <fstream>
#include <ios>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace cppl;

namespace {

const std::string kFixtures = CPPL_TEST_FIXTURES_DIR;

std::string read_fixture(const std::string& path) {
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        ::cppl::testing::fail(__FILE__, __LINE__, "could not read fixture '" + path + "'");
    }
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

// What `cppl check --cppl-json` prints for the fixture, run in this process.
std::string from_the_command(const std::string& path) {
    const std::vector<std::string> arguments{
        "cppl",       "check",          "--cppl-json",
        "-std=c++20", "-I" + kFixtures, std::string("--cppl-clang=") + CPPL_TEST_DEFAULT_CLANG,
        path};
    std::vector<const char*> argv;
    argv.reserve(arguments.size());
    for (const std::string& argument : arguments) {
        argv.push_back(argument.c_str());
    }
    // The command also renders its diagnostics to standard error, which the
    // document already holds.
    std::ostringstream printed;
    std::ostringstream rendered;
    std::streambuf* const out = std::cout.rdbuf(printed.rdbuf());
    std::streambuf* const err = std::cerr.rdbuf(rendered.rdbuf());
    static_cast<void>(driver::run_driver(static_cast<int>(argv.size()), argv.data()));
    std::cout.rdbuf(out);
    std::cerr.rdbuf(err);
    return printed.str();
}

// What an editor's compile of the same text gives, as a document.
std::string from_the_buffer(const std::string& path) {
    driver::BufferCompileRequest request;
    request.virtual_path = path;
    request.text = read_fixture(path);
    request.clang = CPPL_TEST_DEFAULT_CLANG;
    request.clang_arguments = {"-std=c++20", "-I" + kFixtures};
    diagnostics::Engine engine;
    const driver::BufferCompileOutcome outcome = driver::compile_buffer(request, engine);
    return driver::check_json(outcome, engine);
}

} // namespace

CPPL_TEST(an_editor_compile_gives_the_document_the_command_prints) {
    // A unit that verifies, one under trusted Laws, one resting on unsafe
    // code, one with counterexamples, one whose proof fails, one that includes
    // a header, one proven for partial correctness, and one Clang refuses.
    for (const char* name :
         {"verified_functions.cpp", "trust_closure.cpp", "unsafe_boundary.cpp", "counterexamples.cpp",
          "negative/arith_division_by_zero.cpp", "partial_correctness.cpp", "cppl_with_cpp_type_error.cpp"}) {
        const std::string path = kFixtures + "/" + name;
        const std::string buffer = from_the_buffer(path);
        const json::Value document = json::parse(buffer);
        CPPL_CHECK(document.find_string("schema") == "cppl-diagnostics-1");
        CPPL_CHECK(document.find_string("command") == "check");
        CPPL_CHECK_EQ(buffer, from_the_command(path));
    }
}

CPPL_TEST(an_editor_compile_with_an_error_that_is_no_refusal_is_not_complete) {
    const auto complete = [](const std::string& name) {
        const json::Value document = json::parse(from_the_buffer(kFixtures + "/" + name));
        const json::Value* found = document.find("complete");
        return found != nullptr && found->is_boolean() && found->as_boolean();
    };
    CPPL_CHECK(!complete("cppl_with_cpp_type_error.cpp"));
    // A failed proof is a refusal, which leaves nothing out.
    CPPL_CHECK(complete("negative/arith_division_by_zero.cpp"));
    CPPL_CHECK(complete("verified_functions.cpp"));
}
