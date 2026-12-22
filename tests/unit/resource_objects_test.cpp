// Objects of trivial class type under the memory safety profile (SPEC.md
// MEM-066).
//
// Each body is lowered by the bridge, certified through the checker's own
// rules from the lowering's plan with every cited proposition put to the
// kernel, and decided by the independent checker: aggregate, value- and
// default-initialization, member reads and writes through `.`, `->`, a
// reference, a pointer to the object and a pointer to a member, nested
// classes, array members, memberwise copy and assignment, routes that write
// different members, every exit of a scope and the exceptional edge of `new`
// are Checked. Their nearest twins are refused by the checker's rules: a read
// of a member never written, a copy of an object one of whose members was
// never written, an access through a pointer to an object or to a member
// whose scope ended, and an access past a member. Forms the lowering does not
// model are refused by name. Each case runs in C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-009, MEM-011, MEM-013, MEM-020, MEM-048, MEM-055, MEM-057, MEM-066, MEM-067, MEM-068
// TRUST.md TCB-MEM-006

#include "cppl/clang/resource_program.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/testing/test.hpp"
#include "resource_objects_support.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

using namespace cppl;
using namespace resource_objects_test;

namespace {

constexpr std::string_view kClasses = "struct S { int a; int b; };\n"
                                      "struct Inner { int x; unsigned y; };\n"
                                      "struct Outer { Inner in; bool z; };\n"
                                      "struct Row { int n; int v[3]; };\n";

std::string with_classes(std::string_view body) {
    return std::string(kClasses) + std::string(body);
}

} // namespace

// An object of class type is one region of its scalar members: acquired and
// begun whole as an array of one element of all its leaves, a member reached
// by `Member` at its leaf offset and read one leaf at a time, ended whole and
// released. A write of one member of an indeterminate object is planned as
// its own run.
CPPL_TEST(a_class_object_is_one_region_of_its_members) {
    const std::string source = with_classes("int first() {\n"
                                            "    S s = {1, 2};\n"
                                            "    return s.b;\n"
                                            "}\n"
                                            "int runs() {\n"
                                            "    S s;\n"
                                            "    s.b = 5;\n"
                                            "    return s.b;\n"
                                            "}\n"
                                            "unsigned nested() {\n"
                                            "    Outer o = {{1, 2u}, true};\n"
                                            "    return o.in.y;\n"
                                            "}\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const auto first = lower(unit, "first");
        CPPL_CHECK(first.has_value());
        if (!first) {
            continue;
        }
        const auto acquired = all_of<resource::Acquire>(first->program);
        CPPL_CHECK_EQ(acquired.size(), std::size_t{1});
        CPPL_CHECK(acquired.front()->leaves == resource::integer(2));
        CPPL_CHECK_EQ(acquired.front()->stride, std::uint32_t{2});
        const auto begun = all_of<resource::Begin>(first->program);
        CPPL_CHECK_EQ(begun.size(), std::size_t{1});
        CPPL_CHECK_EQ(begun.front()->leaves, std::uint32_t{2});
        CPPL_CHECK_EQ(begun.front()->stride, std::uint32_t{2});
        CPPL_CHECK(begun.front()->established == resource::ObjectState::Initialized);
        const auto members = all_of<resource::Member>(first->program);
        CPPL_CHECK_EQ(members.size(), std::size_t{1});
        CPPL_CHECK(members.front()->pointer == begun.front()->result);
        CPPL_CHECK_EQ(members.front()->leaf_offset, std::uint32_t{1});
        CPPL_CHECK_EQ(members.front()->leaves, std::uint32_t{1});
        const auto reads = all_of<resource::Read>(first->program);
        CPPL_CHECK_EQ(reads.size(), std::size_t{1});
        CPPL_CHECK(reads.front()->pointer == members.front()->result);
        const auto ended = all_of<resource::End>(first->program);
        CPPL_CHECK_EQ(ended.size(), std::size_t{1});
        CPPL_CHECK_EQ(ended.front()->leaves, std::uint32_t{2});

        const auto runs = lower(unit, "runs");
        CPPL_CHECK(runs.has_value());
        if (!runs) {
            continue;
        }
        const auto indeterminate = all_of<resource::Begin>(runs->program);
        CPPL_CHECK(indeterminate.size() == 1);
        CPPL_CHECK(indeterminate.front()->established == resource::ObjectState::Indeterminate);
        std::size_t write = 0;
        for (std::size_t index = 0; index < runs->program.nodes.size(); ++index) {
            if (std::holds_alternative<resource::Write>(runs->program.nodes[index].operation)) {
                write = index;
            }
        }
        CPPL_CHECK(write != 0);
        // Where the write stands its member is a run of its own, so that the
        // write leaves it alone initialized.
        const auto& split = runs->live[write].front().runs;
        CPPL_CHECK_EQ(split.size(), std::size_t{2});
        const auto& written = runs->live[write + 1].front().runs;
        CPPL_CHECK(written.size() == 2);
        CPPL_CHECK(written[1].state == resource::ObjectState::Initialized);
        CPPL_CHECK(written[0].state == resource::ObjectState::Indeterminate);

        const auto nested = lower(unit, "nested");
        CPPL_CHECK(nested.has_value());
        if (!nested) {
            continue;
        }
        const auto inner = all_of<resource::Member>(nested->program);
        CPPL_CHECK(inner.size() == 1);
        CPPL_CHECK(inner.front()->leaf_offset == 1);
        const auto whole = all_of<resource::Begin>(nested->program);
        CPPL_CHECK(whole.size() == 1);
        CPPL_CHECK(whole.front()->leaves == 3);
    }
}

// Initialization, member access through every admitted path, nested classes,
// array members, copy, assignment, routes, scope exits and the exceptional
// edge, each certified and checked with no assumption.
CPPL_TEST(class_objects_are_certified) {
    const std::string source = with_classes(
        "int aggregate() { S s = {1, 2}; int x = s.a; return s.b; }\n"
        "int braced() { S s{3, 4}; return s.b; }\n"
        "int partial() { S s = {1}; return s.b; }\n"
        "int valued() { S s{}; return s.a; }\n"
        "int defaulted() { S s; s.a = 1; s.b = 2; int x = s.a; return s.b; }\n"
        "unsigned nested() { Outer o = {{1, 2u}, true}; o.in.x = 3; return o.in.y; }\n"
        "int rows() { Row r = {1, {2, 3, 4}}; r.v[1] = 7; int x = r.v[1]; int y = r.v[2]; return r.n; }\n"
        "int copied() { S s = {1, 2}; S t = s; S u(s); S w{s}; int x = t.a; int y = u.b; return w.a; }\n"
        "int assigned() { S s = {1, 2}; S t; t = s; return t.b; }\n"
        "int through() { S s; S* p = &s; p->a = 3; (*p).b = 4; int x = p->a; return s.b; }\n"
        "int referred() { S s = {1, 2}; S& r = s; r.b = 5; int x = s.b; return r.a; }\n"
        "int member_pointer() { S s = {1, 2}; int* q = &s.a; *q = 4; return s.a; }\n"
        "int member_reference() { S s = {1, 2}; int& m = s.b; m = 4; return m; }\n"
        "int inner_pointer() { Outer o = {}; Inner* q = &o.in; q->x = 1; return o.in.x; }\n"
        "int one_past() { S s = {1, 2}; int* q = &s.a; int* e = q + 1; return s.a; }\n"
        "int routes(bool c) { S s; if (c) { s.a = 1; } else { s.a = 2; } return s.a; }\n"
        "int scopes(bool c) { S s = {1, 2}; { S t = {3, 4}; if (c) { return t.a; } } return s.b; }\n"
        "int exits(bool c) { int r = 0; while (c) { S t = {3, 4}; if (t.a == 3) { break; } r = t.b; } return r; }\n"
        "int allocates() { S s = {1, 2}; int* p = new int(3); int v = *p; delete p; return s.a; }\n");
    const std::vector<std::string_view> names{
        "aggregate", "braced",   "partial", "valued",   "defaulted",      "nested",           "rows",
        "copied",    "assigned", "through", "referred", "member_pointer", "member_reference", "inner_pointer",
        "one_past",  "routes",   "scopes",  "exits",    "allocates"};
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        for (const std::string_view name : names) {
            expect_checked(decide_named(unit, {name}, standard, __LINE__), name, standard, __LINE__);
        }
    }
}

// The nearest twins of the certified cases, each refused by the checker's
// rules and never by the lowering: the lowering states the access, the
// checker finds what the state does not allow.
CPPL_TEST(misuses_of_class_objects_are_refused_by_the_checker) {
    const std::string source = with_classes(
        "int unwritten() { S s; s.a = 1; return s.b; }\n"
        "int copied_unwritten() { S s; s.a = 1; S t = s; return t.a; }\n"
        "int assigned_unwritten() { S s; S t = {1, 2}; t = s; return t.a; }\n"
        "int some_routes(bool c) { S s; if (c) { s.a = 1; } return s.a; }\n"
        "int dangling_member() { int keep = 0; int* q = &keep; { S s = {1, 2}; q = &s.a; } return *q; }\n"
        "int dangling_object() { S keep = {}; S* p = &keep; { S s = {1, 2}; p = &s; } return p->b; }\n"
        "int dangling_write() { S keep = {}; S* p = &keep; { S s = {1, 2}; p = &s; } p->a = 1; return 0; }\n"
        "int past_member() { S s = {1, 2}; int* q = &s.a; return *(q + 1); }\n"
        "int beyond_member() { S s = {1, 2}; int* q = &s.a; int* e = q + 2; return 0; }\n"
        "int row_beyond() { Row r = {1, {2, 3, 4}}; return r.v[3]; }\n");
    struct Twin {
        std::string_view name;
        std::string_view rule;
    };
    const std::vector<Twin> twins{{"unwritten", "MEM-011"},          {"copied_unwritten", "MEM-011"},
                                  {"assigned_unwritten", "MEM-011"}, {"some_routes", "MEM-011"},
                                  {"dangling_member", "MEM-013"},    {"dangling_object", "MEM-013"},
                                  {"dangling_write", "MEM-013"},     {"past_member", "MEM-020"},
                                  {"beyond_member", "MEM-020"},      {"row_beyond", "MEM-020"}};
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        for (const Twin& twin : twins) {
            expect_refused(decide_named(unit, {twin.name}, standard, __LINE__), twin.name, twin.rule, standard,
                           __LINE__);
        }
    }
}

// Every other form of class type is refused where it stands, by name.
CPPL_TEST(other_forms_of_class_type_are_refused_by_name) {
    const std::string source = with_classes("struct Base { int a; };\n"
                                            "struct Derived : Base { int b; };\n"
                                            "struct Virtual { virtual int f() { return 0; } int a; };\n"
                                            "union U { int a; unsigned b; };\n"
                                            "struct Bits { int a : 3; int b; };\n"
                                            "struct Defaulted { int a = 1; int b; };\n"
                                            "struct Hidden { int a; private: int b; };\n"
                                            "struct Empty {};\n"
                                            "struct Pointed { int* p; };\n"
                                            "struct Built { Built() {} int a; };\n"
                                            "struct Wide { double d; };\n"
                                            "struct Method { int a; int get() const { return a; } };\n"
                                            "int derived() { Derived d = {}; return d.b; }\n"
                                            "int virtual_function() { Virtual v; return v.a; }\n"
                                            "int of_union() { U u = {1}; return u.a; }\n"
                                            "int bit_field() { Bits b = {1, 2}; return b.b; }\n"
                                            "int default_member() { Defaulted d; return d.b; }\n"
                                            "int hidden() { Hidden h; return 0; }\n"
                                            "int empty() { Empty e; return 0; }\n"
                                            "int pointer_member() { Pointed p = {nullptr}; return 0; }\n"
                                            "int user_constructor() { Built b; return b.a; }\n"
                                            "int floating() { Wide w = {1.0}; return 0; }\n"
                                            "int temporary() { S s = S{1, 2}; return s.a; }\n"
                                            "int temporary_member() { return S{1, 2}.a; }\n"
                                            "int extended() { const S& r = S{1, 2}; return r.a; }\n"
                                            "int elided() { Outer o = {1, 2u, true}; return o.in.x; }\n"
                                            "int elided_inner() { Outer o = {1, 2u}; return o.in.x; }\n"
                                            "int designated() { S s{.a = 1, .b = 2}; return s.b; }\n"
                                            "int whole() { S s = {1, 2}; S* p = &s; *p; return 0; }\n"
                                            "int parameter(S s) { return s.a; }\n"
                                            "S result() { S s = {1, 2}; return s; }\n"
                                            "int by_reference(S&& s) { return s.a; }\n"
                                            "int array_of_objects() { S a[2] = {}; return 0; }\n"
                                            "int allocated() { S* p = new S; delete p; return 0; }\n"
                                            "int method() { Method m = {1}; return m.get(); }\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const auto refused = [&](std::string_view name, std::string_view rule, std::string_view what, int line) {
            expect_unmodeled(lower(unit, name), name, rule, what, standard, line);
        };
        refused("derived", "MEM-066", "a base class", __LINE__);
        refused("virtual_function", "MEM-066", "a virtual function", __LINE__);
        refused("of_union", "MEM-066", "union", __LINE__);
        refused("bit_field", "MEM-066", "bit-field", __LINE__);
        refused("default_member", "MEM-066", "default member initializer", __LINE__);
        refused("hidden", "MEM-066", "not public", __LINE__);
        refused("empty", "MEM-066", "no scalar member", __LINE__);
        refused("pointer_member", "MEM-068", "member 'p'", __LINE__);
        refused("user_constructor", "MEM-067", "whose resource summary the lowering is not given", __LINE__);
        refused("floating", "MEM-066", "member 'd'", __LINE__);
        refused("temporary", "MEM-066", "temporary", __LINE__);
        refused("temporary_member", "MEM-066", "temporary", __LINE__);
        refused("extended", "MEM-066", "temporary", __LINE__);
        refused("elided", "MEM-066", "brace elision", __LINE__);
        refused("elided_inner", "MEM-066", "braced list of its own", __LINE__);
        refused("designated", "MEM-066", "designated", __LINE__);
        refused("whole", "MEM-066", "used other than by a member access", __LINE__);
        refused("parameter", "MEM-066", "parameter 's' of class type", __LINE__);
        refused("result", "MEM-066", "a result of class type", __LINE__);
        refused("by_reference", "MEM-069", "an rvalue reference", __LINE__);
        refused("array_of_objects", "MEM-057", "an array of", __LINE__);
        refused("allocated", "MEM-066", "CXXNewExpr", __LINE__);
        refused("method", "MEM-065", "whose resource summary the lowering is not given", __LINE__);
    }
}
