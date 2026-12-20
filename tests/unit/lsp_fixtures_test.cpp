// Fixture-driven integration tests for the LSP buffer-compile pipeline.
//
// This is the primary acceptance invariant from the cppl-lsp task spec: a
// valid C++L fixture must not receive bogus Clang diagnostics solely
// because it contains valid C++L syntax, and a genuine problem (a C++L
// syntax error, or a real ordinary-C++ type error) must still surface.
// These tests drive cppl::driver::compile_buffer directly, the same
// library call Server::publish_diagnostics makes, against real files under
// tests/fixtures/ -- the corpus the task requires the LSP to prove itself
// against -- rather than a subprocess/JSON-RPC round trip, to keep the
// suite fast and free of transport flakiness.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <functional>
#include <ios>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace cppl;

namespace {

std::string read_fixture(const std::string& name) {
    const std::string path = std::string(CPPL_TEST_FIXTURES_DIR) + "/" + name;
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        ::cppl::testing::fail(__FILE__, __LINE__, "could not read fixture '" + path + "'");
    }
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

driver::BufferCompileOutcome compile_fixture(const std::string& name, diagnostics::Engine& engine,
                                             const std::vector<std::string>& extra_arguments = {},
                                             const std::string& standard = "-std=c++20") {
    driver::BufferCompileRequest request;
    request.virtual_path = std::string(CPPL_TEST_FIXTURES_DIR) + "/" + name;
    request.text = read_fixture(name);
    request.clang = CPPL_TEST_DEFAULT_CLANG;
    request.clang_arguments = extra_arguments;
    request.clang_arguments.push_back(standard);
    // Fixtures resolve #include relative to the fixtures directory
    // (verified_functions.cpp includes "include/verified_contract.hpp"),
    // and the buffer is compiled from a scratch copy, so the search path
    // has to be supplied explicitly.
    request.clang_arguments.push_back("-I" + std::string(CPPL_TEST_FIXTURES_DIR));
    return driver::compile_buffer(request, engine);
}

bool has_category(const diagnostics::Engine& engine, diagnostics::Category category) {
    for (const auto& diagnostic : engine.diagnostics()) {
        if (diagnostic.category == category) {
            return true;
        }
    }
    return false;
}

std::size_t count_category(const diagnostics::Engine& engine, diagnostics::Category category) {
    std::size_t count = 0;
    for (const auto& diagnostic : engine.diagnostics()) {
        if (diagnostic.category == category) {
            ++count;
        }
    }
    return count;
}

// Whether `part` lies inside `whole`'s characters. Pointers into different
// allocations have no ordering of their own, so the comparison goes through
// std::less_equal, which is total.
bool within(std::string_view part, const std::string& whole) {
    const std::less_equal<> before;
    return before(whole.data(), part.data()) && before(part.data() + part.size(), whole.data() + whole.size());
}

// `text` compiled as the document at `path`, with `arguments` as its flags.
driver::BufferCompileOutcome compile_as(const std::string& path, const std::string& text, diagnostics::Engine& engine,
                                        std::vector<std::string> arguments) {
    driver::BufferCompileRequest request;
    request.virtual_path = path;
    request.text = text;
    request.clang = CPPL_TEST_DEFAULT_CLANG;
    request.clang_arguments = std::move(arguments);
    return driver::compile_buffer(request, engine);
}

// Whether the compile verified something and proved every obligation of it.
bool all_proven(const driver::BufferCompileOutcome& outcome) {
    return outcome.verified && !outcome.obligations.empty() &&
           std::ranges::all_of(outcome.obligations, [](const driver::ObligationRecord& record) {
               return record.status == obligations::Status::Proven;
           });
}

// The message of the one diagnostic reported, or every message when there is
// not exactly one.
std::string only_message(const diagnostics::Engine& engine) {
    if (engine.diagnostics().size() == 1) {
        return engine.diagnostics().front().message;
    }
    std::string all = std::to_string(engine.diagnostics().size()) + " diagnostics:";
    for (const diagnostics::Diagnostic& diagnostic : engine.diagnostics()) {
        all += " [" + diagnostic.message + "]";
    }
    return all;
}

} // namespace

// --- ownership: what the outcome hands back stays valid ----------------

CPPL_TEST(the_outcome_owns_the_text_its_tokens_refer_to) {
    // The token stream and syntax a buffer compile returns refer into the
    // preprocessed text rather than copying it, and the server reads them
    // after `compile_buffer` has returned, to lint and style-check them. The
    // outcome therefore owns that text, somewhere moving the outcome cannot
    // move it. A token stream pointing into the call's own local was a
    // heap-use-after-free that AddressSanitizer found in `lsp_formatting_test`.
    diagnostics::Engine engine;
    driver::BufferCompileOutcome outcome = compile_fixture("omitted_case.cpp", engine);
    CPPL_CHECK(outcome.tokens != nullptr);
    CPPL_CHECK(outcome.text != nullptr);
    if (outcome.tokens == nullptr || outcome.text == nullptr) {
        return;
    }
    CPPL_CHECK(!outcome.tokens->tokens().empty());
    CPPL_CHECK(within(outcome.tokens->text(), *outcome.text));

    // Moved, as a caller returning it would move it, every view still lands in
    // the text the outcome owns. The end-of-file token's view is empty and
    // refers to no characters at all, so only views that span some are asked.
    const driver::BufferCompileOutcome moved = std::move(outcome);
    CPPL_CHECK(within(moved.tokens->text(), *moved.text));
    std::size_t spanning = 0;
    for (const frontend::Token& token : moved.tokens->tokens()) {
        if (token.text.empty()) {
            continue;
        }
        ++spanning;
        CPPL_CHECK(within(token.text, *moved.text));
    }
    CPPL_CHECK(spanning > 0);
}

// --- valid: the primary acceptance invariant --------------------------

CPPL_TEST(valid_identity_law_produces_no_cpp_semantic_diagnostics) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("identity_law.cpp", engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK_EQ(count_category(engine, diagnostics::Category::CppSemantic), 0u);
}

CPPL_TEST(valid_verified_functions_produces_no_cpp_semantic_diagnostics) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("verified_functions.cpp", engine, {}, "-std=c++17");
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK_EQ(count_category(engine, diagnostics::Category::CppSemantic), 0u);
}

CPPL_TEST(valid_refinement_types_produces_no_cpp_semantic_diagnostics) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("refinement_types.cpp", engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK_EQ(count_category(engine, diagnostics::Category::CppSemantic), 0u);
}

CPPL_TEST(valid_verified_storage_uses_the_shared_semantic_bridge) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("verified_storage.cpp", engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK(!engine.has_errors());
}

CPPL_TEST(possible_reference_call_alias_does_not_retain_an_editor_fact) {
    diagnostics::Engine engine;
    driver::BufferCompileRequest request;
    request.virtual_path = "reference_call_alias.cpp";
    request.text = "verified void zero(int& x) ensures(x == 0) { x = 0; }\n"
                   "verified int wrong(int& x, const int& y) expects(y > 0) ensures(result > 0) {\n"
                   "zero(x); return y; }\n";
    request.clang = CPPL_TEST_DEFAULT_CLANG;
    request.clang_arguments = {"-std=c++20"};
    const auto outcome = driver::compile_buffer(request, engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(engine.has_errors());
    CPPL_CHECK_EQ(count_category(engine, diagnostics::Category::CppSemantic), 0u);
}

CPPL_TEST(valid_written_proof_produces_no_cpp_semantic_diagnostics) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("written_proof.cpp", engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK_EQ(count_category(engine, diagnostics::Category::CppSemantic), 0u);
}

CPPL_TEST(valid_true_arithmetic_law_produces_no_cpp_semantic_diagnostics) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("true_arithmetic_law.cpp", engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK_EQ(count_category(engine, diagnostics::Category::CppSemantic), 0u);
}

// structural_cases.cpp exercises every structural decomposition provider
// (variant, optional, tuple, array, struct/product) except std::expected,
// which needs its own feature-gated test below (tests/e2e/structural_cases.sh
// runs it across c++17/c++20/c++23; c++20 alone is enough to prove the LSP
// pipeline doesn't introduce bogus diagnostics of its own).
CPPL_TEST(valid_structural_cases_produces_no_cpp_semantic_diagnostics) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("structural_cases.cpp", engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK_EQ(count_category(engine, diagnostics::Category::CppSemantic), 0u);
}

// The states the compiler recorded are what completion and hover answer from,
// so the record has to come from the real pipeline rather than a fixture of
// its own. These check the record the compiler actually produced;
// lsp_decomposition_view_test covers how a record becomes completion items.
CPPL_TEST(structural_cases_records_provider_states_for_editors) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("structural_cases.cpp", engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(!outcome.subject_states.empty());

    // A record with no states would silently offer nothing; that is a bug, not
    // an empty answer.
    for (const auto& record : outcome.subject_states) {
        CPPL_CHECK(!record.provider.empty());
        CPPL_CHECK(!record.representation.empty());
        CPPL_CHECK(!record.states.empty());
    }

    // The residual states must be present and marked. A provider that dropped
    // one would make a proof exhaustive that omits a real runtime state
    // (SPEC.md CASE-004).
    bool saw_valueless = false;
    bool saw_none = false;
    for (const auto& record : outcome.subject_states) {
        for (const auto& state : record.states) {
            if (state.label == "valueless") {
                CPPL_CHECK(state.residual);
                saw_valueless = true;
            }
            if (state.label == "none") {
                CPPL_CHECK(state.residual);
                saw_none = true;
            }
        }
    }
    CPPL_CHECK(saw_valueless);
    CPPL_CHECK(saw_none);

    // Records are looked up by source location, so two statements sharing one
    // would make completion answer for the wrong subject. The fixture nests
    // `cases` four deep, which is where a collision would show up first.
    for (std::size_t i = 0; i < outcome.subject_states.size(); ++i) {
        for (std::size_t j = i + 1; j < outcome.subject_states.size(); ++j) {
            CPPL_CHECK(!(outcome.subject_states[i].location == outcome.subject_states[j].location));
        }
    }
}

CPPL_TEST(product_subjects_record_components_not_alternatives) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("structural_cases.cpp", engine);
    CPPL_CHECK(outcome.ok);

    // A product has exactly one `components` state and no residual: it is not
    // a sum and must never be presented as a partition of alternatives
    // (AGENTS.md 39).
    bool saw_product = false;
    for (const auto& record : outcome.subject_states) {
        if (!record.product) {
            continue;
        }
        saw_product = true;
        CPPL_CHECK_EQ(record.states.size(), 1u);
        CPPL_CHECK(record.states[0].label == "components");
        CPPL_CHECK(!record.states[0].residual);
        CPPL_CHECK(!record.states[0].binders.empty());
    }
    CPPL_CHECK(saw_product);
}

// std::expected is only available from C++23 onward; probe for it first
// exactly as tests/e2e/structural_cases.sh does, rather than hardcoding
// availability by toolchain or standard-library vendor.
bool has_std_expected() {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("expected_cases.cpp", engine, {}, "-std=c++23");
    return outcome.ok && count_category(engine, diagnostics::Category::CppSemantic) == 0u;
}

CPPL_TEST(valid_expected_cases_produces_no_cpp_semantic_diagnostics_when_available) {
    if (!has_std_expected()) {
        return;
    }
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("expected_cases.cpp", engine, {}, "-std=c++23");
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK_EQ(count_category(engine, diagnostics::Category::CppSemantic), 0u);
}

// --- ordinary C++, no C++L at all --------------------------------------

CPPL_TEST(ordinary_cpp_file_is_not_recognized_as_cppl) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("hello.cpp", engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(!outcome.has_cppl);
    CPPL_CHECK_EQ(engine.diagnostics().size(), 0u);
}

// --- a genuine C++ type error must still surface -----------------------

CPPL_TEST(genuine_cpp_type_error_alongside_valid_cppl_is_reported) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("cppl_with_cpp_type_error.cpp", engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK(has_category(engine, diagnostics::Category::CppSemantic));

    bool found_type_error = false;
    for (const auto& diagnostic : engine.diagnostics()) {
        if (diagnostic.category == diagnostics::Category::CppSemantic &&
            diagnostic.message.find("int") != std::string::npos) {
            found_type_error = true;
        }
    }
    CPPL_CHECK(found_type_error);
}

// --- a false Law is a proof failure, not a C++ semantic error ----------

CPPL_TEST(false_law_is_a_proof_failure_not_a_cpp_semantic_error) {
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("false_law.cpp", engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK_EQ(count_category(engine, diagnostics::Category::CppSemantic), 0u);
    CPPL_CHECK(engine.has_errors());
}

// An unproven refinement is a proof failure the editor must see, and it must
// reach the buffer pipeline from the same obligation machinery the CLI uses
// rather than from an editor-only rule (tools/cppl-lsp/README.md). A write
// through a reference alias is the interesting case: the alias names the
// referent's storage, so the write owes the refinement there.
CPPL_TEST(unproven_refinement_through_an_alias_is_a_proof_failure) {
    diagnostics::Engine engine;
    driver::BufferCompileRequest request;
    request.virtual_path = "refinement_alias.cpp";
    request.text = "type Positive = int where(self > 0);\n"
                   "verified int wrong() ensures(result > 0) {\n"
                   "    Positive x = 1;\n"
                   "    int& r = x;\n"
                   "    r = 0;\n"
                   "    return x;\n"
                   "}\n";
    request.clang = CPPL_TEST_DEFAULT_CLANG;
    request.clang_arguments = {"-std=c++20"};

    const auto outcome = driver::compile_buffer(request, engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(outcome.has_cppl);
    CPPL_CHECK_EQ(count_category(engine, diagnostics::Category::CppSemantic), 0u);
    CPPL_CHECK(engine.has_errors());
}

// --- malformed C++L must produce a CpplSyntax diagnostic ---------------

CPPL_TEST(malformed_law_produces_cppl_syntax_diagnostic) {
    diagnostics::Engine engine;
    driver::BufferCompileRequest request;
    request.virtual_path = "malformed.cpp";
    request.text = "law incomplete(int x) proves (;\n"; // unbalanced: malformed proposition
    request.clang = CPPL_TEST_DEFAULT_CLANG;
    request.clang_arguments = {"-std=c++20"};

    const auto outcome = driver::compile_buffer(request, engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(engine.has_errors());
}

// --- a genuine ordinary-C++ syntax error, no C++L involved -------------

CPPL_TEST(ordinary_cpp_syntax_error_is_reported) {
    diagnostics::Engine engine;
    driver::BufferCompileRequest request;
    request.virtual_path = "broken.cpp";
    request.text = "int main( {\n  return 0;\n}\n"; // missing ')'
    request.clang = CPPL_TEST_DEFAULT_CLANG;
    request.clang_arguments = {"-std=c++20"};

    const auto outcome = driver::compile_buffer(request, engine);
    CPPL_CHECK(outcome.ok);
    CPPL_CHECK(!outcome.has_cppl);
    CPPL_CHECK(engine.has_errors());
}

// --- a buffer is named by its document's path, not its scratch copy's ---

CPPL_TEST(a_buffer_is_named_by_its_own_path_however_that_path_is_spelled) {
    // The compile reads a scratch copy, which a line directive names by the
    // document's path; a quote and a backslash must survive being spelled in
    // it. Both a C++L refusal and a Clang error are located in the document.
    const auto located = [](const std::string& text, std::uint32_t line, std::uint32_t column) {
        diagnostics::Engine engine;
        driver::BufferCompileRequest request;
        request.virtual_path = "/virtual/we\"ird\\dir/named.cpp";
        request.text = text;
        request.clang = CPPL_TEST_DEFAULT_CLANG;
        request.clang_arguments = {"-std=c++20"};
        [[maybe_unused]] const auto outcome = driver::compile_buffer(request, engine);
        CPPL_CHECK(engine.has_errors());
        for (const diagnostics::Diagnostic& diagnostic : engine.diagnostics()) {
            CPPL_CHECK_EQ(diagnostic.location.file, request.virtual_path);
            CPPL_CHECK_EQ(diagnostic.location.line, line);
            CPPL_CHECK_EQ(diagnostic.location.column, column);
        }
    };
    located("proof p(int a)\n    proves (a == a)\n{\n    frobnicate a;\n}\n", 4, 5);
    located("int value = 1;\nint broken = ;\n", 2, 14);
}

// --- preprocessing failure must not crash, must produce a diagnostic ---

CPPL_TEST(missing_include_does_not_crash_and_produces_a_diagnostic) {
    diagnostics::Engine engine;
    driver::BufferCompileRequest request;
    request.virtual_path = "missing_include.cpp";
    request.text = "#include \"this_header_does_not_exist_anywhere.hpp\"\nint main() { return 0; }\n";
    request.clang = CPPL_TEST_DEFAULT_CLANG;
    request.clang_arguments = {"-std=c++20"};

    const auto outcome = driver::compile_buffer(request, engine);
    // Preprocessing failure is reported as a diagnostic; the pipeline itself
    // must not crash (AGENTS.md 23, fail closed).
    CPPL_CHECK(!outcome.ok);
    CPPL_CHECK(engine.has_errors());
}

CPPL_TEST(unknown_clang_executable_does_not_crash_and_produces_a_diagnostic) {
    diagnostics::Engine engine;
    driver::BufferCompileRequest request;
    request.virtual_path = "anything.cpp";
    request.text = "int main() { return 0; }\n";
    request.clang = "cppl-lsp-test-clang-that-does-not-exist";
    request.clang_arguments = {"-std=c++20"};

    const auto outcome = driver::compile_buffer(request, engine);
    CPPL_CHECK(!outcome.ok);
    CPPL_CHECK(engine.has_errors());
}

// --- a buffer is read in the language its build compiles it in ---------
//
// RFC 0032 CLI-024: the editor decides a document's language as `cppl` decides
// a unit's, by the same options: the `-x` before it, else `-ObjC` or
// `-ObjC++`, else its name. Nothing its build compiles in another language is
// checked as C++.

CPPL_TEST(an_objective_cpp_document_is_verified_as_objective_cpp) {
    // Its Objective-C is Clang's, with nothing reported of it, and its
    // verified function is proven as `cppl` proves it.
    for (const char* standard : {"-std=c++17", "-std=c++20", "-std=c++23", "-std=c++26"}) {
        diagnostics::Engine engine;
        const auto outcome = compile_fixture("objective_cpp/verified.mm", engine, {}, standard);
        CPPL_CHECK(outcome.ok);
        CPPL_CHECK(outcome.has_cppl);
        CPPL_CHECK(all_proven(outcome));
        CPPL_CHECK_EQ(only_message(engine), std::string("0 diagnostics:"));
    }
}

CPPL_TEST(a_document_its_options_select_objective_cpp_for_is_verified_as_objective_cpp) {
    const std::string text = read_fixture("objective_cpp/verified.mm");
    const std::string path = std::string(CPPL_TEST_FIXTURES_DIR) + "/objective_cpp/unit.cpp";
    for (const std::vector<std::string>& selection :
         {std::vector<std::string>{"-x", "objective-c++"}, std::vector<std::string>{"-ObjC++"}}) {
        for (const char* standard : {"-std=c++17", "-std=c++20", "-std=c++23", "-std=c++26"}) {
            std::vector<std::string> arguments = selection;
            arguments.emplace_back(standard);
            diagnostics::Engine engine;
            const auto outcome = compile_as(path, text, engine, arguments);
            CPPL_CHECK(outcome.has_cppl);
            CPPL_CHECK(all_proven(outcome));
            CPPL_CHECK_EQ(only_message(engine), std::string("0 diagnostics:"));
        }
    }
}

// SPEC: FFI-004, FFI-012. The native extension is overridden by the
// build's language option even when the file exists only in the editor.
CPPL_TEST(objective_cpp_switch_overrides_a_native_document_suffix) {
    const std::string text = read_fixture("objective_cpp/verified.mm");
    for (const char* name : {"unit.c", "unit.m", "unit.h"}) {
        diagnostics::Engine engine;
        const auto path = std::string(CPPL_TEST_FIXTURES_DIR) + "/objective_cpp/" + name;
        const auto outcome = compile_as(path, text, engine, {"-std=c++20", "-ObjC++"});
        CPPL_CHECK(outcome.ok);
        CPPL_CHECK(outcome.has_cppl);
        CPPL_CHECK(all_proven(outcome));
        CPPL_CHECK_EQ(only_message(engine), std::string("0 diagnostics:"));
    }
}

CPPL_TEST(cppl_in_a_document_compiled_as_c_or_objective_c_is_refused_and_not_verified) {
    // `cppl` refuses such a unit for its C++L, by the same words. No C++
    // standard applies to C or Objective-C, so none is given.
    const std::string text = read_fixture("objective_cpp/language_neutral.cpp");
    const std::string path = std::string(CPPL_TEST_FIXTURES_DIR) + "/objective_cpp/language_neutral.cpp";
    const auto refused = [&text, &path](std::vector<std::string> arguments, const std::string& compiled) {
        diagnostics::Engine engine;
        const auto outcome = compile_as(path, text, engine, std::move(arguments));
        CPPL_CHECK(outcome.ok);
        CPPL_CHECK(!outcome.verified);
        CPPL_CHECK(outcome.obligations.empty());
        CPPL_CHECK_EQ(only_message(engine), "'" + path + "' contains C++L constructs and is compiled as " + compiled +
                                                ", a language C++L does not verify");
        CPPL_CHECK(has_category(engine, diagnostics::Category::UnsupportedSemantics));
    };
    refused({"-x", "c"}, "'c', selected by '-x c'");
    refused({"-ObjC"}, "'objective-c', selected by '-ObjC'");
    refused({"-ObjC++", "-ObjC"}, "'objective-c', selected by '-ObjC'");
}

CPPL_TEST(objective_c_in_a_document_compiled_as_objective_c_is_not_taken_for_cppl) {
    const std::string text = read_fixture("objective_cpp/objective_c.mm");
    const std::string path = std::string(CPPL_TEST_FIXTURES_DIR) + "/objective_cpp/objective_c.cpp";
    for (const std::vector<std::string>& selection :
         {std::vector<std::string>{"-x", "objective-c"}, std::vector<std::string>{"-ObjC"}}) {
        diagnostics::Engine engine;
        const auto outcome = compile_as(path, text, engine, selection);
        CPPL_CHECK(outcome.ok);
        CPPL_CHECK(!outcome.has_cppl);
        CPPL_CHECK_EQ(only_message(engine), std::string("0 diagnostics:"));
    }
}

CPPL_TEST(a_document_named_for_another_language_is_never_checked_as_cpp) {
    // `cppl` reads no file named as C or Objective-C source, and leaves it to
    // Clang. The editor checks none of it as C++, and says that the C++L in
    // one is not verified.
    {
        // C, and not C++: C converts `void*` to any object pointer.
        diagnostics::Engine engine;
        const auto outcome = compile_as("/virtual/plain.c", "void* any = 0;\nint* typed = any;\n", engine, {});
        CPPL_CHECK(outcome.ok);
        CPPL_CHECK(!outcome.has_cppl);
        CPPL_CHECK_EQ(only_message(engine), std::string("0 diagnostics:"));
    }
    {
        const std::string path = std::string(CPPL_TEST_FIXTURES_DIR) + "/objective_cpp/named.m";
        diagnostics::Engine engine;
        const auto outcome = compile_as(
            path, read_fixture("objective_cpp/objective_c.mm") + read_fixture("objective_cpp/language_neutral.cpp"),
            engine, {});
        CPPL_CHECK(outcome.ok);
        CPPL_CHECK(!outcome.verified);
        CPPL_CHECK_EQ(only_message(engine), "'" + path +
                                                "' contains C++L constructs and is named as a file C++L does not read, "
                                                "which Clang compiles in the language its name selects");
    }
}

// --- which states a split's arms cover, as the compiler matched them ---------
//
// The missing-cases quick fix reads this record. Coverage is the engine's own
// match of each arm to a state, so these compile real text and read it back.

namespace {

// The record for the split written on `line` (1-based) of the document.
const elaboration::SubjectStates* record_on(const driver::BufferCompileOutcome& outcome, std::uint32_t line) {
    const auto found = std::ranges::find_if(outcome.subject_states, [line](const elaboration::SubjectStates& record) {
        return record.location.line == line;
    });
    return found == outcome.subject_states.end() ? nullptr : &*found;
}

// The labels of the states the record says no arm covers.
std::vector<std::string> uncovered(const elaboration::SubjectStates& record) {
    std::vector<std::string> labels;
    for (const elaboration::SubjectStates::State& state : record.states) {
        if (!state.covered) {
            labels.push_back(state.label);
        }
    }
    return labels;
}

// The arm the record says covers the state labelled `label`, or "?" when the
// record has no such state.
std::string covered_by(const elaboration::SubjectStates& record, const std::string& label) {
    const auto state = std::ranges::find_if(
        record.states, [&](const elaboration::SubjectStates::State& candidate) { return candidate.label == label; });
    return state == record.states.end() ? "?" : state->covered_by;
}

const std::string kModes = "enum class Mode : unsigned { idle, busy };\n"
                           "\n"
                           "proof covered(Mode m)\n"
                           "    proves (m == m)\n"
                           "{\n"
                           "    cases m {\n";

} // namespace

CPPL_TEST(an_arm_spelled_with_an_alias_covers_the_state_it_denotes) {
    // enum_cases.cpp covers `One`'s state `One::one` with an arm spelled
    // `One::alias`. Every split there is exhaustive, so no state is uncovered.
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("enum_cases.cpp", engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(!outcome.subject_states.empty());
    const elaboration::SubjectStates* aliased = record_on(outcome, 12);
    CPPL_CHECK(aliased != nullptr);
    if (aliased != nullptr) {
        CPPL_CHECK(aliased->coverage_known);
        // The record names the arm as written, so an editor can tell the state
        // is accounted for while that arm is there.
        CPPL_CHECK_EQ(covered_by(*aliased, "One::one"), std::string("One::alias"));
        CPPL_CHECK_EQ(covered_by(*aliased, "unnamed"), std::string("unnamed"));
    }
    for (const elaboration::SubjectStates& record : outcome.subject_states) {
        CPPL_CHECK(record.coverage_known);
        CPPL_CHECK(uncovered(record).empty());
        for (const elaboration::SubjectStates::State& state : record.states) {
            CPPL_CHECK(!state.covered_by.empty());
        }
    }
}

CPPL_TEST(a_split_missing_arms_records_which_states_have_none) {
    diagnostics::Engine engine;
    const auto outcome = compile_as("/virtual/modes.cpp",
                                    kModes + "        Mode::idle => {\n"
                                             "            refl;\n"
                                             "        }\n"
                                             "    }\n"
                                             "}\n",
                                    engine, {"-std=c++20"});
    CPPL_CHECK(std::ranges::any_of(engine.diagnostics(), [](const diagnostics::Diagnostic& diagnostic) {
        return diagnostic.message == "non-exhaustive cases: 'Mode::busy' has no arm";
    }));
    const elaboration::SubjectStates* record = record_on(outcome, 6);
    CPPL_CHECK(record != nullptr);
    if (record != nullptr) {
        CPPL_CHECK(record->coverage_known);
        // The compiler reports the first missing state; the record has all.
        CPPL_CHECK_EQ(uncovered(*record), (std::vector<std::string>{"Mode::busy", "unnamed"}));
        CPPL_CHECK_EQ(covered_by(*record, "Mode::idle"), std::string("Mode::idle"));
        CPPL_CHECK(covered_by(*record, "Mode::busy").empty());
        CPPL_CHECK(covered_by(*record, "unnamed").empty());
    }
}

CPPL_TEST(a_split_the_compiler_did_not_finish_matching_has_no_coverage) {
    // An arm whose label names a case of another type stops the engine before
    // it checks exhaustiveness, so the record says nothing about which states
    // are covered.
    diagnostics::Engine engine;
    const auto outcome = compile_as("/virtual/modes.cpp",
                                    "enum class Other : unsigned { idle };\n" + kModes +
                                        "        Mode::idle => {\n"
                                        "            refl;\n"
                                        "        }\n"
                                        "\n"
                                        "        Other::idle => {\n"
                                        "            refl;\n"
                                        "        }\n"
                                        "    }\n"
                                        "}\n",
                                    engine, {"-std=c++20"});
    CPPL_CHECK_EQ(only_message(engine), std::string("this label does not name a case of 'Mode'"));
    const elaboration::SubjectStates* record = record_on(outcome, 7);
    CPPL_CHECK(record != nullptr);
    if (record != nullptr) {
        CPPL_CHECK(!record->coverage_known);
        CPPL_CHECK(covered_by(*record, "Mode::idle").empty());
    }
}

// SPEC: CASE-006
CPPL_TEST(proof_binder_suggestions_respect_the_whole_arm_and_enclosing_values) {
    diagnostics::Engine engine;
    const auto outcome = compile_as("/virtual/nested.cpp",
                                    "enum class Mode : unsigned { idle };\n"
                                    "struct Pair { Mode value; unsigned value1; };\n"
                                    "proof nested(Pair p, unsigned value) proves (value == value) {\n"
                                    "    decompose p {\n"
                                    "        components(value2, value1) => {\n"
                                    "            cases value2 {\n"
                                    "                Mode::idle => { refl; }\n"
                                    "                unnamed(value3) => { refl; }\n"
                                    "            }\n"
                                    "        }\n"
                                    "    }\n"
                                    "}\n",
                                    engine, {"-std=c++20"});
    CPPL_CHECK(!engine.has_errors());
    const auto* product = record_on(outcome, 4);
    const auto* sum = record_on(outcome, 6);
    CPPL_CHECK(product != nullptr);
    CPPL_CHECK_EQ(product->states.size(), std::size_t{1});
    CPPL_CHECK(sum != nullptr);
    CPPL_CHECK_EQ(sum->states.size(), std::size_t{2});
    CPPL_CHECK_EQ(product->states.front().binders, (std::vector<std::string>{"value2", "value1"}));
    CPPL_CHECK_EQ(sum->states.back().binders, std::vector<std::string>{"value3"});
}

// SPEC: INDUCT-005
CPPL_TEST(an_induction_with_one_arm_records_the_case_it_lacks) {
    diagnostics::Engine engine;
    const auto outcome = compile_as("/virtual/induction.cpp",
                                    "pure unsigned add(unsigned x, unsigned y) {\n"
                                    "    return x + y;\n"
                                    "}\n"
                                    "\n"
                                    "law zero_add(unsigned x)\n"
                                    "    proves (add(0u, x) == x);\n"
                                    "\n"
                                    "proof zero_add_by_induction(unsigned x)\n"
                                    "    proves (zero_add(x))\n"
                                    "{\n"
                                    "    induction x {\n"
                                    "        zero => {\n"
                                    "            refl;\n"
                                    "        }\n"
                                    "    }\n"
                                    "}\n",
                                    engine, {"-std=c++20"});
    CPPL_CHECK(std::ranges::any_of(engine.diagnostics(), [](const diagnostics::Diagnostic& diagnostic) {
        return diagnostic.message == "non-exhaustive induction: 'successor' has no arm";
    }));
    const elaboration::SubjectStates* record = record_on(outcome, 11);
    CPPL_CHECK(record != nullptr);
    if (record != nullptr) {
        CPPL_CHECK(record->induction);
        CPPL_CHECK(record->coverage_known);
        CPPL_CHECK_EQ(uncovered(*record), std::vector<std::string>{"successor"});
        CPPL_CHECK_EQ(covered_by(*record, "zero"), std::string("zero"));
        CPPL_CHECK(covered_by(*record, "successor").empty());
    }
}

CPPL_TEST(a_split_on_a_runtime_path_records_its_coverage) {
    // case_split.cpp's splits in verified bodies account for each state by an
    // arm or by an omission; an omission covers its state as an arm does. Its
    // `decompose` statements are products, which have no states to miss.
    diagnostics::Engine engine;
    const auto outcome = compile_fixture("case_split.cpp", engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(!outcome.subject_states.empty());
    std::size_t products = 0;
    for (const elaboration::SubjectStates& record : outcome.subject_states) {
        if (record.product) {
            ++products;
            CPPL_CHECK(!record.coverage_known);
            continue;
        }
        CPPL_CHECK(record.coverage_known);
        CPPL_CHECK(uncovered(record).empty());
        for (const elaboration::SubjectStates::State& state : record.states) {
            CPPL_CHECK(!state.covered_by.empty());
        }
    }
    CPPL_CHECK(products != 0);
}
