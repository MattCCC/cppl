// SPEC: BIND-008
// What a definition does, read from the LLVM IR that Clang writes of a unit
// before it optimizes anything (compiler/driver/src/code_meaning.cpp). Two units
// that define a function alike give it one meaning, whatever else they hold and
// however they are compiled. A definition that differs has another meaning, and
// one that cannot be compared has none.
#include "code_meaning.hpp"
#include "cppl/testing/test.hpp"
#include "unit_code.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

namespace {

using cppl::driver::detail::CodeDefinition;
using cppl::driver::detail::CodeMeaning;
using cppl::driver::detail::Meanings;
using cppl::driver::detail::Throwers;
using cppl::driver::detail::UnitCode;

constexpr std::string_view kElf = "e-m:e-i64:64-n8:16:32:64-S128";
constexpr std::string_view kMach = "e-m:o-i64:64-n32:64-S128";

// A unit with these definitions, between the lines Clang writes around them.
std::string unit(std::string_view definitions, std::string_view layout = kElf) {
    std::string text = "; ModuleID = 'unit.cpp'\nsource_filename = \"unit.cpp\"\ntarget datalayout = \"";
    text += layout;
    text += "\"\ntarget triple = \"x86_64-unknown-linux-gnu\"\n\n";
    text += definitions;
    text += "\nattributes #0 = { inlinehint mustprogress nounwind uwtable \"no-trapping-math\"=\"true\" }\n"
            "attributes #1 = { inlinehint mustprogress uwtable \"no-trapping-math\"=\"true\" }\n"
            "attributes #2 = { nounwind }\n"
            "\n!llvm.module.flags = !{!0}\n!0 = !{i32 1, !\"wchar_size\", i32 4}\n";
    return text;
}

UnitCode read(const std::string& text) {
    auto code = UnitCode::read(text, {});
    CPPL_CHECK(code.has_value());
    return std::move(*code);
}

std::optional<CodeMeaning> meaning(const std::string& text, const std::string& symbol) {
    const UnitCode code = read(text);
    return Meanings(code).of(symbol);
}

// Whether a function has a meaning in both units, and the same one.
bool alike(const std::string& left, const std::string& right, const std::string& symbol = "_Z4partj") {
    const auto one = meaning(left, symbol);
    const auto other = meaning(right, symbol);
    CPPL_CHECK(one.has_value());
    CPPL_CHECK(other.has_value());
    return one.has_value() && one == other;
}

constexpr std::string_view kPart = R"(
%struct.Pair = type { i32, i32 }

define linkonce_odr dso_local noundef i32 @_Z4partj(i32 noundef %0) #0 comdat {
  %2 = alloca %struct.Pair, align 4
  %3 = getelementptr inbounds nuw %struct.Pair, ptr %2, i32 0, i32 0
  store i32 %0, ptr %3, align 4
  %4 = load i32, ptr %3, align 4
  %5 = icmp ugt i32 %4, 3
  br i1 %5, label %6, label %8

6:                                                ; preds = %1
  %7 = add nsw i32 %4, 2
  store i32 %7, ptr %3, align 4
  br label %8

8:                                                ; preds = %6, %1
  %9 = load i32, ptr %3, align 4
  ret i32 %9
}
)";

// kPart with one text in place of another, which has to be there.
std::string changed(std::string_view from, std::string_view to) {
    std::string text(kPart);
    const std::size_t at = text.find(from);
    CPPL_CHECK(at != std::string::npos);
    return unit(text.replace(at, from.size(), to));
}

} // namespace

CPPL_TEST(one_function_of_two_units_has_one_meaning) {
    // The other unit has a function ahead of it, names its values, its type and
    // its groups of attributes otherwise, and has lines of debug information.
    const std::string other = unit(R"(
%struct.First = type { ptr }
%struct.Pair.7 = type { i32, i32 }

define dso_local noundef i32 @_Z5firstv() #1 {
  ret i32 9
}

define linkonce_odr hidden noundef i32 @_Z4partj(i32 noundef %n) #0 comdat !dbg !7 {
entry:
  %p = alloca %struct.Pair.7, align 4
  %first = getelementptr inbounds nuw %struct.Pair.7, ptr %p, i32 0, i32 0, !dbg !8
  store i32 %n, ptr %first, align 4, !dbg !8
  %0 = load i32, ptr %first, align 4, !dbg !8
  %cmp = icmp ugt i32 %0, 3, !dbg !8
  br i1 %cmp, label %if.then, label %if.end, !dbg !8

if.then:                                          ; preds = %entry
  %add = add nsw i32 %0, 2, !dbg !8
  store i32 %add, ptr %first, align 4, !dbg !8
  br label %if.end, !dbg !8

if.end:                                           ; preds = %if.then, %entry
  %1 = load i32, ptr %first, align 4, !dbg !8
  ret i32 %1, !dbg !8
}
)");
    CPPL_CHECK(alike(unit(kPart), other));
}

CPPL_TEST(a_definition_that_differs_has_another_meaning) {
    const std::string part = unit(kPart);
    CPPL_CHECK(!alike(part, changed("i32 %4, 3", "i32 %4, 4")));
    CPPL_CHECK(!alike(part, changed("icmp ugt", "icmp uge")));
    CPPL_CHECK(!alike(part, changed("label %6, label %8", "label %8, label %6")));
    // What lets LLVM assume more, or less: no signed overflow, no undefined
    // argument, another alignment.
    CPPL_CHECK(!alike(part, changed("add nsw", "add")));
    CPPL_CHECK(!alike(part, changed("(i32 noundef %0)", "(i32 %0)")));
    CPPL_CHECK(!alike(part, changed("store i32 %7, ptr %3, align 4", "store i32 %7, ptr %3, align 1")));
    // The type of a variable, though no instruction names the member added.
    CPPL_CHECK(!alike(part, changed("type { i32, i32 }", "type { i32, i32, i32 }")));
}

CPPL_TEST(how_a_function_is_compiled_does_not_count) {
    std::string other = unit(kPart);
    const std::string_view group = "inlinehint mustprogress nounwind uwtable";
    const std::size_t at = other.find(group);
    CPPL_CHECK(at != std::string::npos);
    other.replace(at, group.size(),
                  "nounwind noinline optnone sspstrong \"frame-pointer\"=\"all\" \"target-cpu\"=\"x86-64-v3\"");
    CPPL_CHECK(alike(unit(kPart), other));
    // Nor does it that Clang found the function to throw nothing: what it calls
    // tells that.
    CPPL_CHECK(alike(unit(kPart), changed("#0 comdat", "#1 comdat")));
    // An attribute the reader does not know counts.
    std::string unknown = unit(kPart);
    unknown.insert(unknown.find(group), "\"no-such-attribute\"=\"1\" ");
    CPPL_CHECK(!alike(unit(kPart), unknown));
}

CPPL_TEST(a_function_of_the_unit_alone_stands_by_what_it_does) {
    const auto uses = [](std::string_view name, std::string_view does) {
        std::string text =
            "\ndefine linkonce_odr noundef i32 @_Z4partj(i32 noundef %0) #1 comdat {\n  %2 = call noundef "
            "i32 @";
        text.append(name).append("(i32 noundef %0)\n  ret i32 %2\n}\n\ndefine internal noundef i32 @");
        text.append(name).append("(i32 noundef %0) #0 {\n  %2 = add i32 %0, ");
        text.append(does).append("\n  ret i32 %2\n}\n");
        return unit(text);
    };
    CPPL_CHECK(alike(uses("_ZL5localj", "1"), uses("_ZL5otherj", "1")));
    CPPL_CHECK(!alike(uses("_ZL5localj", "1"), uses("_ZL5localj", "2")));
}

CPPL_TEST(another_function_stands_by_its_symbol) {
    const auto calls = [](std::string_view name) {
        std::string text =
            "\ndefine linkonce_odr noundef i32 @_Z4partj(i32 noundef %0) #1 comdat {\n  %2 = call noundef "
            "i32 @";
        text.append(name).append("(i32 noundef %0)\n  ret i32 %2\n}\n\ndeclare noundef i32 @");
        text.append(name).append("(i32 noundef)\n");
        return unit(text);
    };
    CPPL_CHECK(alike(calls("_Z3onej"), calls("_Z3onej")));
    CPPL_CHECK(!alike(calls("_Z3onej"), calls("_Z3twoj")));
}

CPPL_TEST(a_variable_of_the_unit_alone_leaves_no_meaning_to_compare) {
    const auto reads = [](std::string_view variable) {
        std::string text = "\n";
        text.append(variable);
        text += "\n\ndefine linkonce_odr noundef i32 @_Z4partj(i32 noundef %0) #0 comdat {\n"
                "  %2 = load i32, ptr @_ZL5count, align 4\n  ret i32 %2\n}\n";
        return unit(text);
    };
    // Each unit has a count of its own, and the program one of the functions.
    CPPL_CHECK(!meaning(reads("@_ZL5count = internal global i32 0, align 4"), "_Z4partj").has_value());
    // A constant is the same in both where its value is.
    CPPL_CHECK(alike(reads("@_ZL5count = internal constant i32 4, align 4"),
                     reads("@_ZL5count = internal constant i32 4, align 4")));
    CPPL_CHECK(!alike(reads("@_ZL5count = internal constant i32 4, align 4"),
                      reads("@_ZL5count = internal constant i32 5, align 4")));
}

CPPL_TEST(an_instruction_the_reader_does_not_know_leaves_no_meaning) {
    CPPL_CHECK(meaning(unit(kPart), "_Z4partj").has_value());
    CPPL_CHECK(!meaning(changed("add nsw i32 %4, 2", "frobnicate i32 %4, 2"), "_Z4partj").has_value());
    CPPL_CHECK(!meaning(unit(kPart), "_Z5absentv").has_value());
}

CPPL_TEST(a_node_that_stands_for_itself_leaves_no_meaning) {
    const auto noted = [](std::string_view note, std::string_view node) {
        std::string text =
            changed("store i32 %7, ptr %3, align 4", "store i32 %7, ptr %3, align 4, " + std::string(note));
        return text.append(node).append("\n");
    };
    CPPL_CHECK(alike(noted("!tbaa !9", "!9 = !{!\"int\", i64 0}"), noted("!tbaa !5", "!5 = !{!\"int\", i64 0}")));
    CPPL_CHECK(!alike(noted("!tbaa !9", "!9 = !{!\"int\", i64 0}"), noted("!tbaa !9", "!9 = !{!\"long\", i64 0}")));
    // The accesses of a loop that `#pragma clang loop vectorize(assume_safety)`
    // stands before: LLVM may take its rounds to be independent.
    CPPL_CHECK(!meaning(noted("!llvm.access.group !9", "!9 = distinct !{}"), "_Z4partj").has_value());
}

// `outside(n)` while an object with a destructor is alive. Clang leaves out the
// handler in a unit that defines `outside`, where it found that to throw nothing.
constexpr std::string_view kGuarded = R"(
define linkonce_odr noundef i32 @_Z4partj(i32 noundef %0) #1 comdat personality ptr @__gxx_personality_v0 {
  %2 = alloca i32, align 4
  %3 = invoke noundef i32 @_Z7outsidej(i32 noundef %0)
          to label %4 unwind label %5

4:                                                ; preds = %1
  call void @_Z4donePj(ptr noundef %2) #2
  ret i32 %3

5:                                                ; preds = %1
  %6 = landingpad { ptr, i32 }
          cleanup
  call void @_Z4donePj(ptr noundef %2) #2
  resume { ptr, i32 } %6
}

declare noundef i32 @_Z7outsidej(i32 noundef)

declare void @_Z4donePj(ptr noundef) #2

declare i32 @__gxx_personality_v0(...)
)";
constexpr std::string_view kSilent = R"(
define dso_local noundef i32 @_Z7outsidej(i32 noundef %0) #0 {
  ret i32 %0
}

define linkonce_odr noundef i32 @_Z4partj(i32 noundef %0) #0 comdat {
  %2 = alloca i32, align 4
  %3 = call noundef i32 @_Z7outsidej(i32 noundef %0)
  call void @_Z4donePj(ptr noundef %2) #2
  ret i32 %3
}

declare void @_Z4donePj(ptr noundef) #2
)";

CPPL_TEST(a_handler_that_one_unit_leaves_out_stands_apart) {
    const auto guarded = meaning(unit(kGuarded), "_Z4partj");
    const auto silent = meaning(unit(kSilent), "_Z4partj");
    CPPL_CHECK(guarded.has_value());
    CPPL_CHECK(silent.has_value());
    // What it does where nothing throws is the same in both. The cleanup runs
    // where `outside` throws, and only the first unit says what that is.
    CPPL_CHECK(guarded->digest == silent->digest);
    CPPL_CHECK_EQ(guarded->unwinding.size(), 1U);
    CPPL_CHECK(guarded->unwinding.contains(Throwers{"_Z7outsidej"}));
    CPPL_CHECK(silent->unwinding.empty());

    // Another cleanup is another entry, and the rest stays as it was.
    std::string text(kGuarded);
    const std::string_view cleanup = "          cleanup\n  call void @_Z4donePj(ptr noundef %2) #2\n";
    const std::size_t at = text.find(cleanup);
    CPPL_CHECK(at != std::string::npos);
    const auto bare = meaning(unit(text.replace(at, cleanup.size(), "          cleanup\n")), "_Z4partj");
    CPPL_CHECK(bare.has_value());
    CPPL_CHECK(bare->digest == guarded->digest);
    CPPL_CHECK(bare->unwinding != guarded->unwinding);
}

CPPL_TEST(the_functions_that_have_to_throw) {
    const auto throwers = [](const std::string& text) {
        const UnitCode code = read(text);
        return Meanings(code).throwers("_Z4partj");
    };
    CPPL_CHECK(throwers(unit(kGuarded)) == Throwers{"_Z7outsidej"});
    // That this unit's `outside` throws nothing is told where it is defined.
    CPPL_CHECK(throwers(unit(kSilent)) == Throwers{"_Z7outsidej"});
    CPPL_CHECK(throwers(unit(kPart)).empty());
    // A call through a pointer may always throw.
    CPPL_CHECK(throwers(unit("\ndefine linkonce_odr noundef i32 @_Z4partj(ptr noundef %0) #1 comdat {\n"
                             "  %2 = call noundef i32 %0(i32 noundef 1)\n  ret i32 %2\n}\n")) == Throwers{""});
}

CPPL_TEST(what_a_definition_is_to_the_linker) {
    const UnitCode code = read(unit(R"(
@_ZL5count = internal global i32 0, align 4
@.str = private unnamed_addr constant [2 x i8] c"a\00", align 1
@limit = dso_local constant i32 4, align 4

define dso_local void @_Z6strongv() #0 {
  ret void
}

define linkonce_odr dso_local void @_Z6inlinev() #0 comdat {
  ret void
}

define weak dso_local void @_Z4weakv() #0 {
  ret void
}

define available_externally void @_Z4heldv() #0 {
  ret void
}

define internal void @_ZL5localv() #0 {
  ret void
}

define linkonce_odr dso_local void @_ZNSt6vectorIiSaIiEE5clearEv() #0 comdat {
  ret void
}
)"));
    const auto find = [&code](std::string_view symbol) {
        const CodeDefinition* const found = code.find(symbol);
        CPPL_CHECK(found != nullptr);
        return *found;
    };
    CPPL_CHECK(find("_Z6strongv").function);
    CPPL_CHECK(!find("_Z6strongv").replaceable);
    CPPL_CHECK(!find("_Z6strongv").internal);
    CPPL_CHECK(find("_Z6inlinev").replaceable);
    CPPL_CHECK(find("_Z4weakv").replaceable);
    CPPL_CHECK(find("_Z4heldv").elsewhere);
    CPPL_CHECK(!find("_Z6inlinev").elsewhere);
    CPPL_CHECK(find("_ZL5localv").internal);
    CPPL_CHECK(!find("_ZL5count").constant);
    CPPL_CHECK(!find("_ZL5count").function);
    CPPL_CHECK(find("limit").constant);
    CPPL_CHECK(find(".str").nameless);
    CPPL_CHECK(!find("limit").nameless);
    CPPL_CHECK(code.find("_Z5otherv") == nullptr);

    CPPL_CHECK(UnitCode::of_library("_ZNSt6vectorIiSaIiEE5clearEv"));
    CPPL_CHECK(UnitCode::of_library("__cxa_throw"));
    CPPL_CHECK(!UnitCode::of_library("_Z6strongv"));
    CPPL_CHECK(!UnitCode::of_library("_ZN5Stack5clearEv"));
}

CPPL_TEST(the_symbol_of_a_name) {
    CPPL_CHECK_EQ(read(unit(kPart)).symbol("_Z4partj"), "_Z4partj");
    // A Mach-O object has a line ahead of each, but for one an `asm` label gives.
    const UnitCode mach = read(unit(kPart, kMach));
    CPPL_CHECK_EQ(mach.symbol("_Z4partj"), "__Z4partj");
    CPPL_CHECK_EQ(mach.symbol("\\01_custom"), "_custom");
    CPPL_CHECK(mach.find("__Z4partj") != nullptr);
}
