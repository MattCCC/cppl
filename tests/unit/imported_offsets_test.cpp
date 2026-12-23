// SPEC: REFINEOBL-001, TEMPLATE-001, MODULE-001.
// A selection names declarations by their offsets in the unit's own text. A
// declaration of another file, which a header keeps out of that text where
// the unit imports it as a module, or where its text is parsed as it stands,
// has an offset in that file: one equal to a selected offset selects nothing.
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <filesystem>
#include <fstream>
#include <ios>
#include <random>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>

namespace {

using cppl::clangbridge::Function;
using cppl::clangbridge::ParseRequest;
using cppl::clangbridge::Selection;

// A directory of this test's own, removed with the header written into it.
class Directory {
  public:
    Directory() {
        std::error_code failed;
        const std::filesystem::path base = std::filesystem::temp_directory_path(failed);
        std::random_device random;
        for (int attempt = 0; attempt < 64 && path_.empty(); ++attempt) {
            std::filesystem::path candidate = base / ("cppl-imported-offsets-" + std::to_string(random()));
            if (std::filesystem::create_directory(candidate, failed)) {
                path_ = std::move(candidate);
            }
        }
    }
    Directory(const Directory&) = delete;
    Directory& operator=(const Directory&) = delete;
    ~Directory() {
        std::error_code ignored;
        if (!path_.empty()) {
            std::filesystem::remove_all(path_, ignored);
        }
    }

    // Whether "other.h" now holds `content`.
    [[nodiscard]] bool write_header(std::string_view content) const {
        if (path_.empty()) {
            return false;
        }
        std::ofstream header(path_ / "other.h", std::ios::binary | std::ios::trunc);
        header << content;
        header.flush();
        return header.good();
    }

    // The unit `content`, which may include "other.h".
    [[nodiscard]] ParseRequest request_for(std::string content) const {
        ParseRequest request;
        request.path = (path_ / "unit.cpp").string();
        request.arguments = {
            "-x", "c++", "-std=c++20", "-nostdinc++", "--target=x86_64-unknown-linux-gnu", "-I" + path_.string()};
        request.content = std::move(content);
        return request;
    }

  private:
    std::filesystem::path path_;
};

// `declaration` after as many spaces as put `name` in it at `offset`.
std::string placed_at(std::size_t offset, std::string_view declaration, std::string_view name) {
    return std::string(offset - declaration.find(name), ' ') + std::string(declaration);
}

} // namespace

// SPEC: TEMPLATE-001. A function a header defines at the offset the unit's
// text has a verified one at is not that function, and is not verified.
CPPL_TEST(a_function_of_another_file_at_a_selected_offset_is_not_selected) {
    const Directory directory;
    const std::string unit = "#include \"other.h\"\nint own(int x) { return x; }\n";
    const std::size_t offset = unit.find("own");
    CPPL_CHECK(directory.write_header(placed_at(offset, "int imported(int x) { return x - 1; }\n", "imported")));
    ParseRequest request = directory.request_for(unit);
    request.selection.offsets.push_back(offset);
    const auto parsed = cppl::clangbridge::parse(request);
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(!parsed->has_errors);
    CPPL_CHECK_EQ(parsed->functions.size(), std::size_t{1});
    CPPL_CHECK_EQ(parsed->functions.front().name, std::string("own"));
}

// SPEC: REFINEOBL-001. A plain alias a header declares at the offset the
// unit's text declares a refinement at is not that refinement: a parameter
// written with it carries no predicate.
CPPL_TEST(an_alias_of_another_file_at_the_offset_of_a_refinement_is_plain) {
    const Directory directory;
    const std::string unit = "#include \"other.h\"\n"
                             "using Positive = int;\n"
                             "int plain(Raw x) { return x; }\n"
                             "int refined(Positive x) { return x; }\n";
    const std::size_t alias = unit.find("Positive");
    CPPL_CHECK(directory.write_header(placed_at(alias, "using Raw = int;\n", "Raw")));
    ParseRequest request = directory.request_for(unit);
    request.selection.offsets = {unit.find("plain"), unit.find("refined")};
    Selection::Refinement positive;
    positive.name = "Positive";
    positive.probe = "positive_holds";
    positive.alias_offset = alias;
    request.selection.refinements.push_back(std::move(positive));
    const auto parsed = cppl::clangbridge::parse(request);
    CPPL_CHECK(parsed.has_value());
    const Function* plain = parsed->find_by_name("plain");
    const Function* refined = parsed->find_by_name("refined");
    CPPL_CHECK(plain != nullptr);
    CPPL_CHECK(refined != nullptr);
    CPPL_CHECK_EQ(plain->parameters.size(), std::size_t{1});
    CPPL_CHECK(plain->parameters.front().type.refinements.empty());
    // The unit's own alias at that offset is the refinement.
    CPPL_CHECK_EQ(refined->parameters.size(), std::size_t{1});
    CPPL_CHECK_EQ(refined->parameters.front().type.refinements.size(), std::size_t{1});
    CPPL_CHECK_EQ(refined->parameters.front().type.refinements.front().name, std::string("Positive"));
}

// SPEC: TEMPLATE-001. A declaration whose name a macro writes stands where the
// macro expands, in the unit's text, also where a header defines the macro.
CPPL_TEST(a_declaration_a_macro_names_stands_where_the_macro_expands) {
    const Directory directory;
    CPPL_CHECK(directory.write_header("#define NAMED own\n"));
    const std::string unit = "#include \"other.h\"\nint NAMED(int x) { return x; }\n";
    ParseRequest request = directory.request_for(unit);
    request.selection.offsets.push_back(unit.find("NAMED"));
    const auto parsed = cppl::clangbridge::parse(request);
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(!parsed->has_errors);
    CPPL_CHECK_EQ(parsed->functions.size(), std::size_t{1});
    CPPL_CHECK_EQ(parsed->functions.front().name, std::string("own"));
}
