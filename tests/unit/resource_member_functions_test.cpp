// Member functions under the memory safety profile (SPEC.md MEM-065), and the
// compile's gate over constructors, destructors and member functions (SPEC.md
// MEM-065, MEM-067).
//
// Each non-static member function is lowered as a function of its own whose
// first pointer parameter is `this`, its summary of `this` derived in the one
// form whether it is `const` fixes; each function calling one is lowered given
// those summaries, and the document is certified through the checker's own
// rules and decided by the independent checker. A getter, a setter, a call
// chain through two objects, calls through a pointer and a reference, calls on
// `this` from a member function, calls on a constructed object, a static
// member function, and a `const` call through a pointer holding a share are
// Checked. Their nearest twins are refused by the checker's rules: a call
// through a pointer to an object whose scope ended, a call after an explicit
// destructor call, a call on an object whose member the function reads was
// never written, a call of a function that is not `const` on an object not all
// of whose members are written (its summary takes the object initialized,
// whatever its body writes), a call of a function that is not `const` through
// a pointer holding only a share, and a write in a `const` function. Forms the
// lowering
// does not model are refused by name. The value an assignment stores in a
// member is followed into a division's definedness only where the object is
// automatic: a constructed object's member is, a member of the object `this`
// designates is not, nor is a member only a constructor initialized. The
// compile derives the summaries of a unit's constructors, destructors and
// member functions until no more is found, and its gate admits each program
// only where it states its rule's form. Each case runs in C++17, C++20, C++23
// and C++26.
//
// SPEC: MEM-010, MEM-011, MEM-013, MEM-019, MEM-032, MEM-058, MEM-059, MEM-065, MEM-066, MEM-067
// TRUST.md TCB-MEM-006

#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/testing/test.hpp"
#include "resource_gate.hpp"
#include "resource_lowering.hpp"
#include "resource_member_summaries.hpp"
#include "resource_objects_support.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <filesystem>
#include <fstream>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace cppl;
using namespace resource_objects_test;

namespace {

using clangbridge::detail::ResourceSummaries;

constexpr std::string_view kClasses =
    "struct Cell {\n"
    "    unsigned v;\n"
    "    unsigned get() const { return v; }\n"
    "    void set(unsigned x) { v = x; }\n"
    "    unsigned twice() const { const unsigned a = get(); return a; }\n"
    "    void reset() { this->set(0u); }\n"
    "};\n"
    "struct Counter {\n"
    "    Counter(unsigned start) : value(start) {}\n"
    "    ~Counter() {}\n"
    "    unsigned read() const;\n"
    "    void bump(unsigned by);\n"
    "    unsigned value;\n"
    "};\n"
    "unsigned Counter::read() const { return value; }\n"
    "void Counter::bump(unsigned by) { value = by; }\n"
    "struct Pair { unsigned a; unsigned b; unsigned second() const { return b; } };\n"
    "struct Util { unsigned k; static unsigned id(unsigned x) { return x; } };\n"
    "struct Loose { mutable unsigned m; unsigned touch() const { m = 1u; return m; } };\n";

const std::vector<std::string_view> kMembers{"Cell::get",     "Cell::set",        "Cell::twice",
                                             "Cell::reset",   "Counter::Counter", "Counter::~Counter",
                                             "Counter::read", "Counter::bump",    "Pair::second"};

std::string with_classes(std::string_view body) {
    return std::string(kClasses) + std::string(body);
}

// A document of `members`, each lowered in order given the summaries of those
// before it, and of `functions` given all of them and `given`.
Document lower_members(const Unit& unit, const std::vector<std::string_view>& members,
                       const std::vector<std::string_view>& functions, ResourceSummaries given = {}) {
    Document document;
    ResourceSummaries summaries = std::move(given);
    for (const std::vector<std::string_view>* names : {&members, &functions}) {
        for (const std::string_view name : *names) {
            const CXCursor cursor = unit.definition(name);
            auto lowered =
                clangbridge::detail::lower_contracted_resource_program(cursor, Unit::usr(cursor), {}, summaries);
            if (!lowered) {
                document.refused = std::string(name) + ": " + lowered.error().rule + ": " + lowered.error().message;
                return document;
            }
            summaries.emplace(Unit::usr(cursor), lowered->program.contract);
            document.programs.emplace_back(std::string(name), std::move(*lowered));
        }
    }
    return document;
}

Decided decide_document(const Document& document, std::string_view name, std::string_view standard, int line) {
    if (!document.refused.empty()) {
        testing::fail(__FILE__, line, named(name, standard) + " was not lowered: " + document.refused);
        return Decided{"not lowered", std::nullopt};
    }
    return decide(document.programs);
}

// The summary of a function `symbol` whose pointer parameter designates a
// share of a whole initialized class object of `leaves`, given back as it was
// taken: a `readable` of the object, as no verified contract can state of a
// pointer to a class yet (MEM-059).
resource::Summary class_share(const std::string& symbol, std::uint32_t leaves,
                              const std::vector<kernel::Type>& results) {
    resource::Summary summary;
    summary.symbol = symbol;
    summary.origin = resource::SummaryOrigin::Checked;
    summary.pointer_parameters = 1;
    summary.regions = 1;
    summary.logical_results = results;
    summary.pre.chunks = {resource::Chunk{resource::Footprint{resource::RegionVar{0}, resource::Generation{0},
                                                              resource::integer(0), resource::integer(leaves)},
                                          resource::Fraction{1, 1}, resource::ObjectState::Initialized,
                                          resource::Version{0}}};
    summary.pre.provenance = {resource::Provenance{resource::PointerVar{0}, resource::RegionVar{0},
                                                   resource::Generation{0}, resource::integer(0), resource::integer(0),
                                                   resource::integer(leaves), leaves}};
    summary.normal.state.chunks = summary.pre.chunks;
    return summary;
}

} // namespace

// A member function is a function of its own whose pointer parameter 0 is
// `this`: a `const` one takes a share of the object initialized and gives it
// back as it was; one that is not takes the whole and gives it back at
// version 1. A call passes the object's pointer.
CPPL_TEST(member_functions_are_functions_of_their_own) {
    const std::string source = with_classes("unsigned getter() { Cell c{1u}; c.set(2u); return c.get(); }\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const Document document = lower_members(unit, kMembers, {"getter"});
        if (!document.refused.empty()) {
            testing::fail(__FILE__, __LINE__, document.refused);
            continue;
        }
        const resource::Summary& get = document.programs[0].second.program.contract;
        CPPL_CHECK_EQ(get.pointer_parameters, std::uint32_t{1});
        CPPL_CHECK(get.pre.chunks.size() == 1);
        CPPL_CHECK(!get.pre.chunks.front().permission.is_whole());
        CPPL_CHECK(get.pre.chunks.front().state == resource::ObjectState::Initialized);
        CPPL_CHECK(get.normal.state.chunks == get.pre.chunks);
        CPPL_CHECK_EQ(get.logical_results.size(), std::size_t{1});
        const resource::Summary& set = document.programs[1].second.program.contract;
        CPPL_CHECK(set.pre.chunks.size() == 1);
        CPPL_CHECK(set.pre.chunks.front().permission.is_whole());
        CPPL_CHECK(set.pre.chunks.front().state == resource::ObjectState::Initialized);
        CPPL_CHECK(set.normal.state.chunks.size() == 1);
        CPPL_CHECK(set.normal.state.chunks.front().version == resource::Version{1});
        CPPL_CHECK(set.normal.state.chunks.front().state == resource::ObjectState::Initialized);
        CPPL_CHECK(set.logical_results.empty());
        // The caller passes the object's pointer to each call, its first
        // pointer, and takes the getter's value.
        const resource::Function& caller = document.programs.back().second.program;
        const auto calls = all_of<resource::Call>(caller);
        CPPL_CHECK_EQ(calls.size(), std::size_t{2});
        if (calls.size() == 2) {
            CPPL_CHECK(calls[0]->pointers.size() == 1);
            CPPL_CHECK(calls[0]->pointers == calls[1]->pointers);
            CPPL_CHECK(calls[0]->logical_results.empty());
            CPPL_CHECK(calls[1]->logical_results.size() == 1);
        }
    }
}

// Every admitted form, certified with the member functions it calls in one
// document and checked with no assumption.
CPPL_TEST(member_calls_are_certified) {
    const std::string source = with_classes("unsigned getter() { Cell c{1u}; return c.get(); }\n"
                                            "unsigned setter() { Cell c{1u}; c.set(2u); return c.v; }\n"
                                            "unsigned chain() {\n"
                                            "    Cell a{1u};\n"
                                            "    Counter b(2u);\n"
                                            "    const unsigned x = a.get();\n"
                                            "    b.bump(x);\n"
                                            "    Cell* p = &a;\n"
                                            "    p->set(3u);\n"
                                            "    Cell& r = a;\n"
                                            "    const unsigned y = r.twice();\n"
                                            "    return b.read();\n"
                                            "}\n"
                                            "unsigned written() { Cell c{0u}; c.set(4u); c.reset(); return c.get(); }\n"
                                            "unsigned scoped(bool early) {\n"
                                            "    Counter c(1u);\n"
                                            "    if (early) { return c.read(); }\n"
                                            "    { Counter d(2u); d.bump(3u); }\n"
                                            "    return c.read();\n"
                                            "}\n"
                                            "unsigned statics() { return Util::id(2u); }\n"
                                            "unsigned both() { Pair q{1u, 2u}; return q.second(); }\n"
                                            "unsigned shared_get(Cell* p) { return p->get(); }\n");
    const std::vector<std::string_view> names{"getter", "setter",  "chain", "written",
                                              "scoped", "statics", "both",  "shared_get"};
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const Document members = lower_members(unit, kMembers, {});
        if (!members.refused.empty()) {
            testing::fail(__FILE__, __LINE__, members.refused);
            continue;
        }
        ResourceSummaries given;
        const std::string shared = Unit::usr(unit.definition("shared_get"));
        given.emplace(shared, class_share(shared, 1, members.programs[0].second.program.contract.logical_results));
        for (const std::string_view name : names) {
            std::vector<std::string_view> functions{name};
            if (name == "statics") {
                functions = {"Util::id", name};
            }
            const Document document = lower_members(unit, kMembers, functions, given);
            expect_checked(decide_document(document, name, standard, __LINE__), name, standard, __LINE__);
        }
    }
}

// The nearest twins, each refused by the checker's rules: the lowering states
// the call and the object it is called for, and the checker finds what the
// state does not allow.
CPPL_TEST(misuses_of_member_calls_are_refused_by_the_checker) {
    const std::string source =
        with_classes("unsigned after_scope() { Cell* p = nullptr; { Cell c{1u}; p = &c; } return p->get(); }\n"
                     "unsigned destroyed() { Counter c(1u); c.~Counter(); return c.read(); }\n"
                     "unsigned unwritten() { Pair q; q.a = 1u; return q.second(); }\n"
                     "unsigned shared_set(Cell* p) { p->set(1u); return 0u; }\n"
                     "unsigned only_set() { Cell c; c.set(1u); return c.get(); }\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const auto refused = [&](std::string_view name, std::string_view rule, const ResourceSummaries& given,
                                 int line) {
            const Document document = lower_members(unit, kMembers, {name}, given);
            expect_refused(decide_document(document, name, standard, line), name, rule, standard, line);
        };
        refused("after_scope", "MEM-019", {}, __LINE__);
        refused("destroyed", "MEM-019", {}, __LINE__);
        refused("unwritten", "MEM-019", {}, __LINE__);
        refused("only_set", "MEM-019", {}, __LINE__);
        ResourceSummaries given;
        const std::string shared = Unit::usr(unit.definition("shared_set"));
        const Document members = lower_members(unit, kMembers, {});
        given.emplace(shared, class_share(shared, 1, members.programs[0].second.program.contract.logical_results));
        refused("shared_set", "MEM-019", given, __LINE__);
        // A `const` function writing a `mutable` member through its share.
        const Document loose = lower_members(unit, {"Loose::touch"}, {});
        expect_refused(decide_document(loose, "Loose::touch", standard, __LINE__), "Loose::touch", "MEM-011", standard,
                       __LINE__);
    }
}

namespace {

// A refused program, written out beside this file's directory.
std::string written_out(std::string_view name) {
    const std::filesystem::path twins = std::filesystem::path(__FILE__).parent_path().parent_path() / "fixtures" /
                                        "negative" / "resource_member_contents";
    std::ifstream file(twins / (std::string(name) + ".cpp"));
    std::ostringstream text;
    text << file.rdbuf();
    return text.str();
}

} // namespace

// The value an assignment stores in a member is named only where the object
// is automatic (MEM-062): the member of a constructed object, with a
// destructor to call or without, is followed into a division's definedness
// (MEM-063). Their twins are refused: a member of the object `this`
// designates, which is the caller's, and a member only the constructor
// initialized (`tests/fixtures/negative/resource_member_contents`).
// SPEC: MEM-020, MEM-062, MEM-063, MEM-067
CPPL_TEST(only_an_automatic_objects_assigned_members_are_named) {
    const std::string accepted =
        "struct Made { Made(unsigned start) : a(start), b(0u) {} unsigned a; unsigned b; };\n"
        "struct Kept { Kept(unsigned start) : a(start), b(0u) {} ~Kept() { b = a; } unsigned a; unsigned b; };\n"
        "unsigned made(unsigned x, unsigned d) {\n"
        "    Made m(1u);\n"
        "    m.b = d;\n"
        "    if (m.b != 0u) { return x / m.b; }\n"
        "    return 0u;\n"
        "}\n"
        "unsigned kept(unsigned x, unsigned d) {\n"
        "    Kept k(1u);\n"
        "    k.b = d;\n"
        "    if (k.b != 0u) { return x / k.b; }\n"
        "    return 0u;\n"
        "}\n";
    const std::string of_this = written_out("of_this");
    const std::string constructed = written_out("constructed");
    CPPL_CHECK(!of_this.empty());
    CPPL_CHECK(!constructed.empty());
    for (const std::string_view standard : kStandards) {
        const Unit unit(accepted, standard);
        for (const std::string_view name : {"made", "kept"}) {
            const Document document = lower_members(unit, {"Made::Made", "Kept::Kept", "Kept::~Kept"}, {name});
            expect_checked(decide_document(document, name, standard, __LINE__), name, standard, __LINE__);
        }
        const Unit member(of_this, standard);
        const Document divide = lower_members(member, {"Cell::divide"}, {});
        expect_refused(decide_document(divide, "Cell::divide", standard, __LINE__), "Cell::divide", "MEM-020", standard,
                       __LINE__);
        const Unit initialized(constructed, standard);
        const Document only = lower_members(initialized, {"Made::Made"}, {"constructed_only"});
        expect_refused(decide_document(only, "constructed_only", standard, __LINE__), "constructed_only", "MEM-020",
                       standard, __LINE__);
    }
}

// Forms the lowering does not model, each refused by name where it is met.
CPPL_TEST(member_forms_are_refused_by_name) {
    const std::string source = with_classes(
        "struct V { unsigned v; virtual unsigned f() const { return v; } };\n"
        "struct B { unsigned b; };\n"
        "struct D : B { unsigned d; unsigned f() const { return d; } };\n"
        "struct R { unsigned v; unsigned f() const & { return v; } };\n"
        "struct W { unsigned v; unsigned f() volatile { return 1u; } };\n"
        "struct O { unsigned v; unsigned operator()() const { return v; } };\n"
        "struct P { unsigned v; void put(unsigned* q) { *q = v; } };\n"
        "struct T { unsigned v; template <typename U> U as() const { return v; } };\n"
        "struct Declared { unsigned v; unsigned f() const; };\n"
        "struct Rec { unsigned v; unsigned f() const { return f(); } };\n"
        "struct Thrower { unsigned v; unsigned f() { unsigned* p = new unsigned(1u); delete p; return v; } };\n"
        "struct Outer { Cell in; unsigned w; };\n"
        "unsigned operated() { O o{1u}; return o(); }\n"
        "unsigned templated() { T t{1u}; return t.as<unsigned>(); }\n"
        "unsigned undefined() { Declared d{1u}; return d.f(); }\n"
        "unsigned subobject() { Outer o{{1u}, 2u}; return o.in.get(); }\n"
        "unsigned through_object() { Util u{1u}; return u.id(2u); }\n"
        "unsigned member_pointer() { Cell c{1u}; unsigned (Cell::*f)() const = &Cell::get; return (c.*f)(); }\n"
        "unsigned lambda() { auto f = [](unsigned x) { return x; }; return f(1u); }\n"
        "unsigned unsummarized() { Cell c{1u}; return c.get(); }\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const auto unmodeled = [&](std::string_view name, std::string_view rule, std::string_view what, int line) {
            const CXCursor cursor = unit.definition(name);
            expect_unmodeled(clangbridge::detail::lower_resource_program(cursor, Unit::usr(cursor), {}), name, rule,
                             what, standard, line);
        };
        unmodeled("V::f", "MEM-065", "the virtual function 'f'", __LINE__);
        unmodeled("D::f", "MEM-065", "which has a base class", __LINE__);
        unmodeled("R::f", "MEM-065", "ref-qualified member function 'f'", __LINE__);
        unmodeled("W::f", "MEM-065", "volatile member function 'f'", __LINE__);
        unmodeled("O::operator()", "MEM-065", "the overloaded operator 'operator()'", __LINE__);
        unmodeled("P::put", "MEM-065", "whose parameter 'q' is", __LINE__);
        unmodeled("Rec::f", "MEM-065", "recursion", __LINE__);
        unmodeled("unsummarized", "MEM-065", "whose resource summary the lowering is not given", __LINE__);
        const auto refused = [&](std::string_view name, std::string_view rule, std::string_view what, int line) {
            const Document document = lower_members(unit, kMembers, {name});
            if (document.refused.find(std::string(rule) + ": ") == std::string::npos ||
                document.refused.find(what) == std::string::npos) {
                testing::fail(__FILE__, line, named(name, standard) + " was refused otherwise: " + document.refused);
            }
        };
        refused("Thrower::f", "MEM-065", "may exit by an exception", __LINE__);
        refused("operated", "MEM-065", "the overloaded operator 'operator()'", __LINE__);
        refused("templated", "MEM-065", "a specialization of a member function template", __LINE__);
        refused("undefined", "MEM-065", "which this unit does not define", __LINE__);
        refused("subobject", "MEM-065", "on a member subobject", __LINE__);
        refused("through_object", "MEM-058", "a call through anything but the name of the function", __LINE__);
        refused("member_pointer", "MEM-052", "", __LINE__);
        refused("lambda", "MEM-066", "", __LINE__);
    }
    // A function with an explicit object parameter, in C++23 and later.
    for (const std::string_view standard : {std::string_view("c++23"), std::string_view("c++26")}) {
        const Unit unit("struct E { unsigned v; unsigned f(this const E& self) { return self.v; } };\n", standard);
        const CXCursor cursor = unit.definition("E::f");
        expect_unmodeled(clangbridge::detail::lower_resource_program(cursor, Unit::usr(cursor), {}), "E::f", "MEM-065",
                         "with an explicit object parameter", standard, __LINE__);
    }
}

// The compile derives the summaries of every constructor, destructor and
// member function of the unit, whatever order they are defined in, and its
// gate covers each program stating its rule's form, and refuses one that
// states any other.
CPPL_TEST(the_gate_admits_only_the_implicit_forms) {
    const std::string source = "struct Box {\n"
                               "    Box(unsigned v);\n"
                               "    ~Box();\n"
                               "    unsigned get() const;\n"
                               "    void put(unsigned v);\n"
                               "    unsigned v;\n"
                               "};\n"
                               "unsigned early_use() { Box b(1u); return b.get(); }\n"
                               "struct Holder { Holder(unsigned x); unsigned k; };\n"
                               "Holder::Holder(unsigned x) : k(x) { Box inner(x); inner.put(2u); }\n"
                               "Box::Box(unsigned v) : v(v) {}\n"
                               "Box::~Box() {}\n"
                               "unsigned Box::get() const { return v; }\n"
                               "void Box::put(unsigned v) { this->v = v; }\n"
                               "unsigned late_use() { Holder h(3u); return h.k; }\n";
    const std::vector<std::string_view> names{"early_use", "Holder::Holder", "Box::Box", "Box::~Box",
                                              "Box::get",  "Box::put",       "late_use"};
    const std::string digest(64, 'a');
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const ResourceSummaries summaries =
            clangbridge::detail::resource_unit_summaries(unit.translation_unit(), {}, {});
        std::vector<clangbridge::ResourceProgram> programs;
        for (const std::string_view name : names) {
            const CXCursor cursor = unit.definition(name);
            auto lowered =
                clangbridge::detail::lower_runtime_resource_program(cursor, Unit::usr(cursor), summaries, {});
            if (!lowered) {
                testing::fail(__FILE__, __LINE__, named(name, standard) + ": " + lowered.error().message);
                programs.emplace_back();
                continue;
            }
            programs.push_back(std::move(*lowered));
        }
        if (programs.size() != names.size() || programs[0].program.nodes.empty()) {
            continue;
        }
        CPPL_CHECK(programs[2].implicit == clangbridge::ImplicitSummary::Constructor);
        CPPL_CHECK(programs[3].implicit == clangbridge::ImplicitSummary::Destructor);
        CPPL_CHECK(programs[4].implicit == clangbridge::ImplicitSummary::ConstMember);
        CPPL_CHECK(programs[5].implicit == clangbridge::ImplicitSummary::Member);
        CPPL_CHECK(programs[0].implicit == clangbridge::ImplicitSummary::None);
        const auto gate = [&](const std::vector<clangbridge::ResourceProgram>& lowered) {
            std::vector<driver::detail::RuntimeFunction> functions;
            functions.reserve(names.size());
            for (std::size_t index = 0; index < names.size(); ++index) {
                functions.push_back(driver::detail::RuntimeFunction{
                    &lowered[index], std::string(names[index]), {}, Unit::usr(unit.definition(names[index])), {}});
            }
            return driver::detail::certify_runtime_unit(functions, digest, "x86_64-unknown-linux-gnu;c++;memory-safe");
        };
        const auto covered = gate(programs);
        for (std::size_t index = 0; index < names.size(); ++index) {
            if (!covered[index]) {
                testing::fail(__FILE__, __LINE__, named(names[index], standard) + ": " + covered[index].error());
            }
        }
        const auto refused_with = [&](const std::expected<void, std::string>& judged, std::string_view text, int line) {
            if (judged || judged.error().find(text) == std::string::npos) {
                testing::fail(__FILE__, line,
                              "in " + std::string(standard) + ": " + (judged ? "covered" : judged.error()));
            }
        };
        const std::string_view unlike = "does not state the summary its rule derives";
        // A constructor taking initialized objects, not storage.
        auto changed = programs;
        changed[2].program.contract.pre.chunks.front().state = resource::ObjectState::Initialized;
        auto judged = gate(changed);
        refused_with(judged[2], unlike, __LINE__);
        refused_with(judged[0], "it calls 'Box::Box', which is not covered", __LINE__);
        CPPL_CHECK(judged[3].has_value());
        // A destructor giving back the storage in the same generation.
        changed = programs;
        changed[3].program.contract.normal.state.chunks.front().footprint.generation = resource::Generation{0};
        refused_with(gate(changed)[3], unlike, __LINE__);
        // A `const` member function taking the whole object.
        changed = programs;
        changed[4].program.contract.pre.chunks.front().permission = resource::Fraction::whole();
        changed[4].program.contract.normal.state.chunks.front().permission = resource::Fraction::whole();
        refused_with(gate(changed)[4], unlike, __LINE__);
        // A member function stating a precondition of its own.
        changed = programs;
        changed[5].program.contract.preconditions.push_back(kernel::Proposition{kernel::Falsity{}});
        refused_with(gate(changed)[5], unlike, __LINE__);
        // A program of a constructor not marked as one states a contract no
        // verified definition states.
        changed = programs;
        changed[2].implicit = clangbridge::ImplicitSummary::None;
        refused_with(gate(changed)[2], "cannot rest on a contract assumption", __LINE__);
        // A function that is no member marked as one.
        changed = programs;
        changed[0].implicit = clangbridge::ImplicitSummary::Member;
        refused_with(gate(changed)[0], unlike, __LINE__);
    }
}
