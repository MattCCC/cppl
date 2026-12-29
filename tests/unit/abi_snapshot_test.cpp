// SPEC: ABI-001, ABI-002, ABI-003, ERASE-010, CXXTYPE-001.
// Observe two independently parsed translation units. A matching symbol,
// size and alignment alone cannot distinguish the changes below.
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/testing/test.hpp"

#include <array>
#include <cstddef>
#include <string>
#include <string_view>

namespace {

constexpr std::array<std::string_view, 5> targets{"x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu",
                                                  "x86_64-pc-windows-msvc", "arm64-apple-macosx11.0.0",
                                                  "x86_64-apple-macosx11.0.0"};

bool corresponding(std::string_view target, std::string_view before, std::string_view after,
                   std::string_view declaration) {
    cppl::clangbridge::ParseRequest request;
    request.path = "abi.cpp";
    request.arguments = {"-x", "c++", "-std=c++20", "-nostdinc++", "--target=" + std::string(target)};
    request.content = std::string(before) + "\n" + std::string(declaration);
    request.selection.offsets = {request.content->find("inspect(")};
    const auto analyzed = cppl::clangbridge::parse(request);
    CPPL_CHECK(analyzed.has_value());
    CPPL_CHECK(!analyzed->has_errors);
    const auto* expected = analyzed->find_by_name("inspect");
    CPPL_CHECK(expected != nullptr);
    CPPL_CHECK(expected->abi_snapshot.has_value());
    CPPL_CHECK(!expected->usr.empty());
    // SPEC: TUBOUND-004. Foreign declarations have to preserve the
    // canonical signature even when no native symbol changes.
    CPPL_CHECK(expected->interface_type.has_value());
    request.content = std::string(after) + "\n" + std::string(declaration);
    request.selection.offsets = {request.content->find("inspect(")};
    const auto compared = cppl::clangbridge::parse(request);
    CPPL_CHECK(compared.has_value());
    CPPL_CHECK(!compared->has_errors);
    const auto* other = compared->find_by_name("inspect");
    CPPL_CHECK(other != nullptr);
    CPPL_CHECK(other->interface_type.has_value());
    CPPL_CHECK_EQ(other->usr, expected->usr);

    request.selection = {};
    request.abi_symbols = {{expected->usr, expected->linkage_name}};
    const auto erased = cppl::clangbridge::parse(request);
    CPPL_CHECK(erased.has_value());
    CPPL_CHECK(!erased->has_errors);
    CPPL_CHECK_EQ(erased->target, analyzed->target);
    CPPL_CHECK(erased->functions.size() == 1);
    const auto& actual = erased->functions.front();
    CPPL_CHECK(actual.abi_snapshot);
    CPPL_CHECK_EQ(actual.linkage_name, expected->linkage_name);
    const bool same = *expected->abi_snapshot == *actual.abi_snapshot;
    CPPL_CHECK((expected->interface_type == other->interface_type) == same);
    return same;
}

} // namespace

CPPL_TEST(indirect_parameters_record_the_target_layout) {
    const std::string normal = "struct Row { unsigned value; unsigned flag; Row* next; };";
    const std::string renamed = "using Index = unsigned; struct Row { Index value; unsigned flag; Row* next; };";
    const std::string changed = "struct Row { unsigned flag; unsigned value; Row* next; };";
    for (const auto target : targets) {
        for (const auto function :
             {"unsigned inspect(const Row& r) { return r.value; }", "unsigned inspect(Row* p) { return p->value; }",
              "unsigned inspect(Row&& r) { return r.value; }", "Row* inspect() { return nullptr; }"}) {
            CPPL_CHECK(corresponding(target, normal, renamed, function));
            CPPL_CHECK(!corresponding(target, normal, changed, function));
        }
    }
}

CPPL_TEST(reference_layout_includes_bit_widths_enumerators_and_base_subobjects) {
    for (const auto target : targets) {
        constexpr std::string_view function = "void inspect(const Row&) {}";
        CPPL_CHECK(!corresponding(target, "struct Row { unsigned a:3, b:5; };", "struct Row { unsigned a:4, b:4; };",
                                  function));
        CPPL_CHECK(!corresponding(target, "enum class Row : unsigned { up=1, down=0 };",
                                  "enum class Row : unsigned { up=0, down=1 };", function));
        CPPL_CHECK(!corresponding(target, "struct A { int x,y; }; struct Row : A { int n; };",
                                  "struct A { int y,x; }; struct Row : A { int n; };", function));
        CPPL_CHECK(!corresponding(target, "struct Row { virtual void up(); virtual void down(); };",
                                  "struct Row { virtual void down(); virtual void up(); };", function));
    }
}

// SPEC: TUBOUND-004, ABI-001. A directive in the source can change where a
// record keeps a field, how wide the field is, or how large the record is,
// and leave every name, every type and the symbol as they were.
CPPL_TEST(source_directives_that_change_a_layout_are_told_apart) {
    const auto packed = [](std::string_view limit, std::string_view record) {
        return "#pragma pack(push, " + std::string(limit) + ")\n" + std::string(record) + "\n#pragma pack(pop)";
    };
    // Packing to two bytes keeps both offsets and shrinks the record.
    constexpr std::string_view sized = "struct Row { unsigned long long wide; unsigned narrow; };";
    // In the Microsoft layout the alignment that is written keeps the record's
    // size and alignment, and packing moves only the fields after the first.
    constexpr std::string_view placed = "struct Row { alignas(8) unsigned char tag; unsigned value; long long wide; };";
    // There likewise only the second base moves.
    const std::string bases = "struct A { unsigned char tag; }; struct B { unsigned value; };\n";
    constexpr std::string_view derived = "struct alignas(8) Row : A, B {};";
    for (const auto target : targets) {
        for (const auto function : {"void inspect(const Row&) {}", "void inspect(Row*) {}", "void inspect(Row) {}"}) {
            CPPL_CHECK(corresponding(target, packed("2", sized), packed("2", sized), function));
            CPPL_CHECK(!corresponding(target, sized, packed("2", sized), function));
            CPPL_CHECK(!corresponding(target, placed, packed("1", placed), function));
            CPPL_CHECK(!corresponding(target, bases + std::string(derived), bases + packed("1", derived), function));
            CPPL_CHECK(!corresponding(target, "struct Row { unsigned char tag; unsigned value; };",
                                      "struct Row { unsigned char tag; [[gnu::packed]] unsigned value; };", function));
            CPPL_CHECK(!corresponding(target, "struct Row { unsigned a:3, b:5; };",
                                      "struct Row { unsigned a:3, b:6; };", function));
            CPPL_CHECK(!corresponding(target, "enum Row : unsigned char { low = 1 };",
                                      "enum Row : unsigned { low = 1 };", function));
        }
    }
}

// SPEC: ABI-001, ABI-002. The C symbol is identical under the
// two calling conventions, even for an aggregate result.
CPPL_TEST(c_linkage_does_not_hide_a_different_calling_convention) {
    constexpr std::string_view function = R"cpp(
struct Row { unsigned long words[5]; };
extern "C" Row CALL inspect(Row row) { return row; }
)cpp";
    constexpr std::string_view sysv = "#define CALL __attribute__((sysv_abi))";
    constexpr std::string_view microsoft = "#define CALL __attribute__((ms_abi))";
    CPPL_CHECK(corresponding(targets[0], microsoft, microsoft, function));
    CPPL_CHECK(!corresponding(targets[0], sysv, microsoft, function));
}

// SPEC: TUBOUND-004, ABI-001. Clang works out the exception specification of a
// defaulted member once something asks for it. Whether something did is no
// difference of the class, and one that is written is.
CPPL_TEST(a_defaulted_member_is_the_same_before_and_after_it_is_asked_about) {
    constexpr std::string_view function = "Row inspect(const Row& r) { return r; }";
    const std::string plain = "struct Row { int n; Row(int); Row(const Row&) = default; ~Row() = default; "
                              "Row& operator=(const Row&) = default; };";
    const std::string stated = "struct Row { int n; Row(int); Row(const Row&) noexcept(false) = default; "
                               "~Row() = default; Row& operator=(const Row&) = default; };";
    const std::string asked = "\nstatic_assert(noexcept(Row(static_cast<const Row&>(*static_cast<Row*>(nullptr)))));"
                              "\nstatic_assert(noexcept(*static_cast<Row*>(nullptr) = *static_cast<Row*>(nullptr)));";
    const std::string dispatched =
        "struct Row { int n; Row(int); Row(const Row&) = default; virtual ~Row() = default; };";
    for (const auto target : targets) {
        CPPL_CHECK(corresponding(target, plain, plain + asked, function));
        CPPL_CHECK(corresponding(target, plain + asked, plain, function));
        CPPL_CHECK(!corresponding(target, plain, stated, function));
        CPPL_CHECK(corresponding(target, dispatched, dispatched + "\nvoid gone(Row* r) { delete r; }", function));
        CPPL_CHECK(!corresponding(target, plain, dispatched, function));
    }
}

CPPL_TEST(an_opaque_handle_does_not_need_a_definition) {
    for (const auto target : targets) {
        CPPL_CHECK(
            corresponding(target, "struct Handle;", "struct Handle;", "unsigned inspect(Handle*) { return 1; }"));
    }
}

// SPEC: TUBOUND-004, STDMODEL-018, ABI-001
// A caller that constructs a sequence can force the exception specification
// of a storage constructor that the other unit never instantiates.
CPPL_TEST(sequence_interface_binds_the_storage_constructor_pattern) {
    const auto observe = [](std::string_view condition, std::string_view field, std::string_view use) {
        cppl::clangbridge::ParseRequest request;
        request.path = "abi.cpp";
        request.arguments = {"-x", "c++", "-std=c++20", "-nostdinc++"};
        request.content = R"cpp(# 1 "vector" 1 3
namespace std {
template<class T> struct Base {
    struct Storage {
        Storage() noexcept()cpp" +
                          std::string(condition) + ") {}\n" + std::string(field) + R"cpp( data;
    } storage;
};
template<class T> struct vector : Base<T> {};
}
# 1 "abi.cpp" 2
void inspect(std::vector<int>& v) { v.storage.data = 1; }
)cpp" + std::string(use);
        request.selection.offsets = {request.content->find("inspect(")};
        const auto parsed = cppl::clangbridge::parse(request);
        CPPL_CHECK(parsed.has_value());
        CPPL_CHECK(!parsed->has_errors);
        const auto* function = parsed->find_by_name("inspect");
        CPPL_CHECK(function && function->interface_type.has_value());
        return *function->interface_type;
    };
    const auto declaration = observe("sizeof(T) > 1", "int", "");
    CPPL_CHECK(declaration == observe("sizeof(T) > 1", "int", "std::vector<int> v;"));
    CPPL_CHECK(declaration != observe("sizeof(T) == 1", "int", ""));
    CPPL_CHECK(declaration != observe("sizeof(T) > 1", "unsigned", ""));
}

// SPEC: RUNTIMECHECK-018, RUNTIMECHECK-021. Test the projected C++ buffer
// directly. The second callee has the same spelling, signature, presumed
// location and linkage as the first, but belongs to a different namespace.
CPPL_TEST(validator_lookup_requires_the_same_physical_definition) {
    cppl::clangbridge::ParseRequest request;
    request.path = "lookup.cpp";
    request.arguments = {"-x", "c++", "-std=c++20", "-nostdinc++"};
    request.content = R"cpp(using Positive = int;
#line 11 "source.cpp"
static inline bool __cppl_v_Positive(int self) { return self > 0; }
namespace nested {
#line 11 "source.cpp"
static inline bool __cppl_v_Positive(int self) { return self < 0; }
bool check(int x) { return ((void)sizeof(Positive*), __cppl_v_Positive(x)); }
}
)cpp";
    const auto& text = *request.content;
    const auto outer = text.find("__cppl_v_Positive(");
    const auto inner = text.find("__cppl_v_Positive(", outer + 1);
    request.validation_lookups.push_back({text.find("Positive*"),
                                          text.find("Positive ="),
                                          text.find("__cppl_v_Positive(x)"),
                                          inner,
                                          "Positive",
                                          {"source.cpp", 12, 28}});
    const auto correct = cppl::clangbridge::parse(request);
    CPPL_CHECK(correct.has_value());
    CPPL_CHECK(!correct->has_errors);
    request.validation_lookups.front().function_declaration = outer;
    const auto changed = cppl::clangbridge::parse(request);
    CPPL_CHECK(changed.has_value());
    CPPL_CHECK(changed->has_errors);
    CPPL_CHECK_EQ(changed->diagnostics.size(), std::size_t{1});
    CPPL_CHECK(changed->diagnostics.front().message.contains("RUNTIMECHECK-021"));
}
