// Which language `cppl` reads each input in: the one Clang's driver compiles
// it in (RFC 0032 CLI-001). An explicit `-x`, in any spelling, selects it for
// every input after it until another; otherwise the input's name does, and
// `-ObjC` or `-ObjC++`, wherever they stand, override the name. An input whose
// name says C++ but which Clang compiles in another language is read only to
// refuse what C++L it holds, never as C++.

#include "cppl/driver/options.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <string>
#include <string_view>
#include <vector>

using cppl::driver::Input;
using cppl::driver::Language;
using cppl::driver::Options;
using cppl::driver::parse;

namespace {

Options read(const std::vector<std::string>& arguments) {
    std::vector<const char*> argv{"cppl"};
    for (const std::string& argument : arguments) {
        argv.push_back(argument.c_str());
    }
    return parse(static_cast<int>(argv.size()), argv.data());
}

// The one input `options` reads, which a test names.
const Input& only(const Options& options) {
    static const Input none{};
    CPPL_CHECK_EQ(options.inputs.size(), std::size_t{1});
    return options.inputs.empty() ? none : options.inputs.front();
}

} // namespace

// RFC 0032: CLI-001
CPPL_TEST(a_name_selects_cpp_or_objective_cpp) {
    const Options cpp = read({"unit.cpp"});
    CPPL_CHECK(only(cpp).language == Language::Cpp);
    CPPL_CHECK_EQ(only(cpp).type, std::string("c++"));
    CPPL_CHECK(only(cpp).selected_by.empty());
    for (const std::string name : {"unit.mm", "unit.M"}) {
        const Options objective = read({name});
        CPPL_CHECK(only(objective).language == Language::ObjectiveCpp);
        CPPL_CHECK_EQ(only(objective).type, std::string("objective-c++"));
        CPPL_CHECK(!only(objective).is_header);
    }
    for (const std::string name : {"unit.h", "unit.H", "unit.hh", "unit.hpp", "unit.hxx"}) {
        const Options header = read({name});
        CPPL_CHECK(only(header).language == Language::Cpp);
        CPPL_CHECK(only(header).is_header);
        CPPL_CHECK_EQ(only(header).type, std::string("c++-header"));
    }
    CPPL_CHECK(read({"unit.H.o"}).inputs.empty());
    // Objective-C and C are the native compiler's alone.
    CPPL_CHECK(read({"unit.m"}).inputs.empty());
    CPPL_CHECK(read({"unit.c"}).inputs.empty());
}

CPPL_TEST(native_c_standards_are_distinct_from_cpp_and_option_values) {
    using cppl::driver::is_c_standard;
    for (const auto* standard :
         {"c89", "c90", "c99", "iso9899:199x", "gnu11", "iso9899:201x", "c17", "iso9899:2018", "gnu2x", "c23"})
        CPPL_CHECK(is_c_standard(standard));
    for (const auto* standard : {"", "c++17", "gnu++20", "c++23", "cl2.0", "c_invalid"})
        CPPL_CHECK(!is_c_standard(standard));
    CPPL_CHECK(!is_c_standard(read({"-I", "-std=c17", "source.c"}).standard));
    CPPL_CHECK(is_c_standard(read({"--std", "c17", "source.c"}).standard));
}

// RFC 0032: CLI-001
CPPL_TEST(an_explicit_language_is_read_in_every_spelling) {
    for (const std::vector<std::string>& command : {std::vector<std::string>{"-x", "objective-c++", "unit.txt"},
                                                    std::vector<std::string>{"-xobjective-c++", "unit.txt"},
                                                    std::vector<std::string>{"--language", "objective-c++", "unit.txt"},
                                                    std::vector<std::string>{"--language=objective-c++", "unit.txt"}}) {
        const Options options = read(command);
        CPPL_CHECK(options.explicit_language);
        CPPL_CHECK(only(options).language == Language::ObjectiveCpp);
        CPPL_CHECK_EQ(only(options).type, std::string("objective-c++"));
        CPPL_CHECK_EQ(only(options).selected_by, std::string("-x objective-c++"));
        CPPL_CHECK_EQ(only(options).explicit_type, std::string("objective-c++"));
        CPPL_CHECK_EQ(options.arguments[only(options).argument_index], std::string("unit.txt"));
    }
    // The value of `-x` is never an input.
    const Options value = read({"-x", "c++", "unit.cpp"});
    CPPL_CHECK(value.option_value[1]);
    CPPL_CHECK_EQ(only(value).argument_index, std::size_t{2});
}

// RFC 0032: CLI-001
CPPL_TEST(an_explicit_language_holds_until_another_or_none) {
    const Options options = read({"-x", "objective-c++", "first.txt", "second.cpp", "-x", "none", "third.txt",
                                  "fourth.mm", "-xc++", "fifth.mm"});
    CPPL_CHECK_EQ(options.inputs.size(), std::size_t{4});
    if (options.inputs.size() != 4) {
        return;
    }
    CPPL_CHECK_EQ(options.inputs[0].path, std::string("first.txt"));
    CPPL_CHECK(options.inputs[0].language == Language::ObjectiveCpp);
    CPPL_CHECK_EQ(options.inputs[1].path, std::string("second.cpp"));
    CPPL_CHECK(options.inputs[1].language == Language::ObjectiveCpp);
    CPPL_CHECK_EQ(options.inputs[2].path, std::string("fourth.mm"));
    CPPL_CHECK(options.inputs[2].language == Language::ObjectiveCpp);
    CPPL_CHECK(options.inputs[2].explicit_type.empty());
    CPPL_CHECK_EQ(options.inputs[3].path, std::string("fifth.mm"));
    CPPL_CHECK(options.inputs[3].language == Language::Cpp);
    CPPL_CHECK_EQ(options.inputs[3].explicit_type, std::string("c++"));
}

// RFC 0032: CLI-001
CPPL_TEST(a_header_language_reads_a_header_and_a_source_language_a_source) {
    const Options objective = read({"-x", "objective-c++-header", "unit.h"});
    CPPL_CHECK(only(objective).language == Language::ObjectiveCpp);
    CPPL_CHECK(only(objective).is_header);
    const Options source = read({"-x", "c++", "unit.h"});
    CPPL_CHECK(only(source).language == Language::Cpp);
    CPPL_CHECK(!only(source).is_header);
}

// RFC 0032: CLI-001
CPPL_TEST(another_language_for_a_cpp_name_is_unsupported_and_never_cpp) {
    const Options c = read({"-x", "c", "unit.cpp"});
    CPPL_CHECK(only(c).language == Language::Unsupported);
    CPPL_CHECK_EQ(only(c).type, std::string("c"));
    CPPL_CHECK_EQ(only(c).selected_by, std::string("-x c"));
    const Options objective_c = read({"unit.mm", "-ObjC"});
    CPPL_CHECK(only(objective_c).language == Language::Unsupported);
    CPPL_CHECK_EQ(only(objective_c).type, std::string("objective-c"));
    CPPL_CHECK_EQ(only(objective_c).selected_by, std::string("-ObjC"));
    const Options preprocessed = read({"-x", "c++-cpp-output", "unit.cpp"});
    CPPL_CHECK(only(preprocessed).language == Language::Unsupported);
    // A name CPPL does not read, in a language it does not verify, is Clang's.
    CPPL_CHECK(read({"-x", "c", "unit.txt"}).inputs.empty());
}

// RFC 0032: CLI-001
CPPL_TEST(objc_options_select_for_every_input_no_x_selects_for) {
    const Options after = read({"unit.cpp", "-ObjC++"});
    CPPL_CHECK(only(after).language == Language::ObjectiveCpp);
    CPPL_CHECK_EQ(only(after).selected_by, std::string("-ObjC++"));
    const Options explicit_cpp = read({"-ObjC++", "-x", "c++", "unit.cpp"});
    CPPL_CHECK(only(explicit_cpp).language == Language::Cpp);
    // `-ObjC` is read before `-ObjC++`, as Clang reads them.
    const Options both = read({"-ObjC++", "-ObjC", "unit.cpp"});
    CPPL_CHECK(only(both).language == Language::Unsupported);
    // An option's value is no language option.
    const Options value = read({"-Xclang", "-ObjC++", "unit.cpp"});
    CPPL_CHECK(only(value).language == Language::Cpp);
}

// SPEC: FFI-004, FFI-012. Position-independent driver options override
// the inferred source language, preserving -x and linker inputs.
CPPL_TEST(objective_cpp_selects_native_suffixes_and_compiles_headers_as_source) {
    for (const std::string name :
         {"translation.m", "translation.c", "translation.h", "translation.ii", "translation.s", "translation.cppm"}) {
        const auto selected = read({name, "-ObjC++"});
        CPPL_CHECK(only(selected).language == Language::ObjectiveCpp);
        CPPL_CHECK(!only(selected).is_header);
        CPPL_CHECK_EQ(only(selected).type, std::string("objective-c++"));
        const auto buffer = cppl::driver::buffer_language(name, {"-ObjC++"});
        CPPL_CHECK(buffer.language == only(selected).language);
        CPPL_CHECK_EQ(buffer.type, only(selected).type);
    }
    const auto sources = read({"-ObjC++", "-x", "c++", "a.c", "-x", "none", "a.m", "lib.a", "file.o", "file.txt"});
    CPPL_CHECK_EQ(sources.inputs.size(), std::size_t{2});
    CPPL_CHECK(sources.inputs.front().language == Language::Cpp);
    CPPL_CHECK(sources.inputs.back().language == Language::ObjectiveCpp);
    CPPL_CHECK(only(read({"-ObjC", "-ObjC++", "a.c"})).language == Language::Unsupported);
    CPPL_CHECK(only(read({"-ObjC++", "-x", "objective-c++-header", "a.h"})).is_header);
}

// RFC 0032: CLI-008
CPPL_TEST(each_language_names_its_preprocessed_text) {
    CPPL_CHECK_EQ(std::string_view(cppl::driver::preprocessed_type(Language::Cpp)), std::string_view("c++-cpp-output"));
    CPPL_CHECK_EQ(std::string_view(cppl::driver::preprocessed_type(Language::ObjectiveCpp)),
                  std::string_view("objective-c++-cpp-output"));
    CPPL_CHECK_EQ(std::string_view(cppl::driver::source_type(Language::Cpp)), std::string_view("c++"));
    CPPL_CHECK_EQ(std::string_view(cppl::driver::source_type(Language::ObjectiveCpp)),
                  std::string_view("objective-c++"));
}
