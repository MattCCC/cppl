// Constructors and destructors under the memory safety profile (SPEC.md
// MEM-067).
//
// Each user-provided constructor and destructor is lowered as a function of
// its own, its summary derived from its class and its body; each function
// constructing objects is lowered given those summaries, and the document is
// certified through the checker's own rules and decided by the independent
// checker. Mem-initializers, default member initializers, declaration order,
// early returns, a class with a destructor and no constructor, destruction on
// every route out of a scope -- the exceptional edge of `new` among them --
// and accesses through pointers and references are Checked. Their nearest
// twins are refused by the checker's rules: a member the constructor left
// indeterminate read, an object destroyed while not fully initialized, an
// access after an explicit destructor call, a second destruction, a dangling
// pointer to a member, a constructor reading a member it did not write, a
// summary its body does not meet, a destructor skipped and a destructor run
// where no constructor ran. Forms the lowering does not model are refused by
// name, owning classes among them (MEM-068). Each case runs in C++17, C++20,
// C++23 and C++26.
//
// SPEC: MEM-011, MEM-012, MEM-013, MEM-019, MEM-048, MEM-056, MEM-066, MEM-067, MEM-068
// TRUST.md TCB-MEM-006

#include "cppl/clang/resource_program.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/testing/test.hpp"
#include "resource_objects_support.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

using namespace cppl;
using namespace resource_objects_test;

namespace {

constexpr std::string_view kClasses =
    "struct Inner { int x; unsigned y; };\n"
    "struct Counter {\n"
    "    Counter(int start) : value(start), steps(0) {}\n"
    "    ~Counter() { steps = value; }\n"
    "    int value;\n"
    "    int steps;\n"
    "};\n"
    "struct Pair { Pair() : a(1) {} int a; int b; };\n"
    "struct Ordered { Ordered(int x) : second(x), first(2) {} int first; int second; };\n"
    "struct Defaults { Defaults() {} int a = 3; int b{4}; int c; };\n"
    "struct Body {\n"
    "    Body(bool c) {\n"
    "        if (c) {\n"
    "            x = 1;\n"
    "            return;\n"
    "        }\n"
    "        this->x = 2;\n"
    "    }\n"
    "    int x;\n"
    "};\n"
    "struct Only { ~Only() {} int a; int b; };\n"
    "class Hidden {\n"
    "  public:\n"
    "    Hidden(int v) : v_(v) {}\n"
    "    ~Hidden() {}\n"
    "  private:\n"
    "    int v_;\n"
    "};\n"
    "struct Nested { Nested() : in(), z(true) {} Inner in; bool z; };\n"
    "struct Half { Half() : a(1) {} ~Half() {} int a; int b; };\n"
    "struct Early { Early() { b = a; } int a; int b; };\n";

std::string with_classes(std::string_view body) {
    return std::string(kClasses) + std::string(body);
}

const std::vector<Special> kSpecials{{"Counter::Counter"}, {"Counter::~Counter"},  {"Pair::Pair"},
                                     {"Ordered::Ordered"}, {"Defaults::Defaults"}, {"Body::Body"},
                                     {"Only::~Only"},      {"Hidden::Hidden"},     {"Hidden::~Hidden"},
                                     {"Nested::Nested"},   {"Half::Half"},         {"Half::~Half"}};

// The node of `program` that calls `symbol`, the `index`th in node order.
std::optional<std::size_t> call_of(const resource::Function& program, const std::string& symbol, std::size_t index) {
    std::size_t seen = 0;
    for (std::size_t node = 0; node < program.nodes.size(); ++node) {
        const auto* call = std::get_if<resource::Call>(&program.nodes[node].operation);
        if (call != nullptr && program.callees[call->callee].symbol == symbol && seen++ == index) {
            return node;
        }
    }
    return std::nullopt;
}

std::string usr_of(const Unit& unit, std::string_view name) {
    return Unit::usr(unit.definition(name));
}

// The call at `node` removed from a lowered program, and the plan of every
// later node holding the object it was passed as it held it there: the
// lowering's twin that never called it, whose plan the checker then decides.
void drop_call(cppl::clangbridge::ResourceProgram& lowered, std::size_t node) {
    resource::Function& program = lowered.program;
    const resource::PointerVar passed = std::get<resource::Call>(program.nodes[node].operation).pointers.front();
    program.nodes[node].operation = resource::Null{resource::PointerVar{program.pointers++}};
    std::optional<clangbridge::LiveObject> held;
    for (const clangbridge::LiveObject& object : lowered.live[node]) {
        if (object.storage == passed) {
            held = object;
        }
    }
    if (!held.has_value()) {
        cppl::testing::fail(__FILE__, __LINE__, "the object a call was passed is not planned there");
        return;
    }
    for (std::size_t later = node + 1; later < lowered.live.size(); ++later) {
        for (clangbridge::LiveObject& object : lowered.live[later]) {
            if (object.region == held->region) {
                object = *held;
            }
        }
    }
}

Decided decide_document(const Document& document, std::string_view name, std::string_view standard, int line) {
    if (!document.refused.empty()) {
        cppl::testing::fail(__FILE__, line, named(name, standard) + " was not lowered: " + document.refused);
        return Decided{"not lowered", std::nullopt};
    }
    return decide(document.programs);
}

} // namespace

// A constructor begins its object in the storage it is given and gives back
// its leaves; a destructor ends it; a caller acquires the storage, calls the
// constructor with it, calls the destructor where its scope ends, the last
// constructed first, and releases the storage.
CPPL_TEST(constructors_and_destructors_are_functions_of_their_own) {
    const std::string source = with_classes("int two() { Counter a(1); Counter b(2); return a.value; }\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const Document document = lower_document(unit, kSpecials, {"two"});
        CPPL_CHECK(document.refused.empty());
        if (!document.refused.empty()) {
            cppl::testing::fail(__FILE__, __LINE__, document.refused);
            continue;
        }
        const resource::Function& constructor = document.programs[0].second.program;
        CPPL_CHECK_EQ(constructor.contract.pointer_parameters, std::uint32_t{1});
        CPPL_CHECK_EQ(constructor.contract.regions, std::uint32_t{1});
        CPPL_CHECK(constructor.contract.pre.chunks.size() == 1);
        CPPL_CHECK(constructor.contract.pre.chunks.front().state == resource::ObjectState::Absent);
        CPPL_CHECK(constructor.contract.normal.state.chunks.size() == 1);
        CPPL_CHECK(constructor.contract.normal.state.chunks.front().state == resource::ObjectState::Initialized);
        // Its parameter's object is begun first, then the object `this`
        // designates, in the storage of pointer parameter 0.
        std::vector<const resource::Begin*> begun;
        for (const resource::Begin* each : all_of<resource::Begin>(constructor)) {
            if (each->storage == resource::PointerVar{0}) {
                begun.push_back(each);
            }
        }
        CPPL_CHECK(begun.size() == 1);
        CPPL_CHECK(begun.front()->leaves == 2);
        CPPL_CHECK(begun.front()->stride == 2);
        CPPL_CHECK(begun.front()->established == resource::ObjectState::Indeterminate);

        const resource::Function& destructor = document.programs[1].second.program;
        CPPL_CHECK(destructor.contract.pre.chunks.size() == 1);
        CPPL_CHECK(destructor.contract.pre.chunks.front().state == resource::ObjectState::Initialized);
        CPPL_CHECK(destructor.contract.normal.state.chunks.size() == 1);
        CPPL_CHECK(destructor.contract.normal.state.chunks.front().state == resource::ObjectState::Absent);
        CPPL_CHECK(destructor.contract.normal.state.chunks.front().footprint.generation == resource::Generation{1});
        const auto ended = all_of<resource::End>(destructor);
        CPPL_CHECK(ended.size() == 1);
        CPPL_CHECK(ended.front()->pointer == resource::PointerVar{0});
        CPPL_CHECK(ended.front()->leaves == 2);
        CPPL_CHECK(all_of<resource::Begin>(destructor).empty());

        const resource::Function& caller = document.programs.back().second.program;
        const std::string made = usr_of(unit, "Counter::Counter");
        const std::string unmade = usr_of(unit, "Counter::~Counter");
        const auto first = call_of(caller, made, 0);
        const auto second = call_of(caller, made, 1);
        const auto last = call_of(caller, unmade, 0);
        const auto other = call_of(caller, unmade, 1);
        CPPL_CHECK(first.has_value() && second.has_value() && last.has_value() && other.has_value());
        if (!first || !second || !last || !other) {
            continue;
        }
        const auto pointer = [&](std::size_t node) {
            return std::get<resource::Call>(caller.nodes[node].operation).pointers.front();
        };
        // The last constructed is the first destroyed.
        CPPL_CHECK(pointer(*last) == pointer(*second));
        CPPL_CHECK(pointer(*other) == pointer(*first));
        CPPL_CHECK(*first < *second);
        CPPL_CHECK(*second < *last);
        CPPL_CHECK(*last < *other);
        CPPL_CHECK(all_of<resource::Begin>(caller).empty());
        CPPL_CHECK(all_of<resource::End>(caller).empty());
        CPPL_CHECK_EQ(all_of<resource::Release>(caller).size(), std::size_t{2});
    }
}

// Every admitted form, certified with its constructors and destructors in
// one document and checked with no assumption.
CPPL_TEST(constructed_objects_are_certified) {
    const std::string source = with_classes(
        "int constructed() { Counter c(5); int x = c.value; return c.steps; }\n"
        "int braced() { Counter c{5}; return c.value; }\n"
        "int two() { Counter a(1); Counter b(2); int x = a.value; return b.value; }\n"
        "int partial() { Pair p; p.b = 2; int x = p.a; return p.b; }\n"
        "int ordered() { Ordered o(1); int x = o.first; return o.second; }\n"
        "int defaults() { Defaults d; d.c = 1; int x = d.a; int y = d.b; return d.c; }\n"
        "int early(bool c) { Body b(c); return b.x; }\n"
        "int aggregate() { Only o = {1, 2}; return o.b; }\n"
        "int hidden() { Hidden h(1); return 0; }\n"
        "unsigned nested() { Nested n; return n.in.y; }\n"
        "int routes(bool c) { Counter k(1); if (c) { return k.value; } Counter m(2); return m.steps; }\n"
        "int loop(bool c) { int r = 0; while (c) { Counter k(3); r = k.value; break; } return r; }\n"
        "int exceptional() { Counter k(1); int* p = new int(2); int v = *p; delete p; return k.value; }\n"
        "int through() { Counter k(1); Counter* p = &k; p->steps = 2; Counter& r = k; return r.steps; }\n");
    const std::vector<std::string_view> names{"constructed", "braced", "two",         "partial", "ordered",
                                              "defaults",    "early",  "aggregate",   "hidden",  "nested",
                                              "routes",      "loop",   "exceptional", "through"};
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        for (const std::string_view name : names) {
            const Document document = lower_document(unit, kSpecials, {name});
            expect_checked(decide_document(document, name, standard, __LINE__), name, standard, __LINE__);
        }
    }
}

// The nearest twins, each refused by the checker's rules: the lowering states
// the construction, the access and the destruction, and the checker finds
// what the state does not allow.
CPPL_TEST(misuses_of_constructed_objects_are_refused_by_the_checker) {
    const std::string source =
        with_classes("int unwritten() { Pair p; return p.b; }\n"
                     "int half() { Half h; return h.a; }\n"
                     "int use_after() { Counter c(1); c.~Counter(); return c.value; }\n"
                     "int twice() { Counter c(1); c.~Counter(); return 0; }\n"
                     "int dangling() { int keep = 0; int* q = &keep; { Counter c(1); q = &c.value; } return *q; }\n"
                     "int skipped() { Counter c(1); return c.value; }\n"
                     "int unmade() { Counter c(1); return 0; }\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const auto refused = [&](std::string_view name, std::string_view rule, int line) {
            const Document document = lower_document(unit, kSpecials, {name});
            expect_refused(decide_document(document, name, standard, line), name, rule, standard, line);
        };
        refused("unwritten", "MEM-011", __LINE__);
        refused("half", "MEM-019", __LINE__);
        refused("use_after", "MEM-013", __LINE__);
        refused("twice", "MEM-019", __LINE__);
        refused("dangling", "MEM-013", __LINE__);

        // A constructor reading a member it has not written.
        const Document early = lower_document(unit, {{"Early::Early"}}, {});
        expect_refused(decide_document(early, "Early::Early", standard, __LINE__), "Early::Early", "MEM-011", standard,
                       __LINE__);

        // A summary the constructor's body does not meet: it claims every
        // member initialized, and Pair's constructor leaves one indeterminate.
        Document lying = lower_document(unit, {{"Pair::Pair"}}, {});
        if (lying.refused.empty()) {
            resource::Summary& contract = lying.programs.front().second.program.contract;
            contract.normal.state.chunks = {contract.pre.chunks.front()};
            contract.normal.state.chunks.front().state = resource::ObjectState::Initialized;
            contract.normal.state.chunks.front().version = resource::Version{1};
            expect_refused(decide(lying.programs), "Pair::Pair", "MEM-019", standard, __LINE__);
        }

        // The destructor's call removed: the storage is released with the
        // object alive in it.
        Document skipped = lower_document(unit, kSpecials, {"skipped"});
        if (skipped.refused.empty()) {
            resource::Function& caller = skipped.programs.back().second.program;
            const auto node = call_of(caller, usr_of(unit, "Counter::~Counter"), 0);
            CPPL_CHECK(node.has_value());
            if (node.has_value()) {
                drop_call(skipped.programs.back().second, *node);
                expect_refused(decide(skipped.programs), "skipped", "MEM-012", standard, __LINE__);
            }
        }

        // The constructor's call removed: the destructor runs where no
        // constructor did.
        Document unmade = lower_document(unit, kSpecials, {"unmade"});
        if (unmade.refused.empty()) {
            resource::Function& caller = unmade.programs.back().second.program;
            const auto node = call_of(caller, usr_of(unit, "Counter::Counter"), 0);
            CPPL_CHECK(node.has_value());
            if (node.has_value()) {
                drop_call(unmade.programs.back().second, *node);
                expect_refused(decide(unmade.programs), "unmade", "MEM-019", standard, __LINE__);
            }
        }
    }
}

// Every other form is refused where it stands, by name.
CPPL_TEST(other_forms_of_constructors_and_destructors_are_refused_by_name) {
    const std::string source =
        with_classes("struct Delegates { Delegates(int x) : v(x) {} Delegates() : Delegates(1) {} int v; };\n"
                     "struct Throws { Throws() { int* p = new int(1); v = *p; delete p; } int v; };\n"
                     "struct Declared { Declared(int); int v; };\n"
                     "struct Virtual { virtual ~Virtual() {} int v; };\n"
                     "struct Raises { ~Raises() noexcept(false) {} int v; };\n"
                     "struct Holds { Holds() : c(1) {} Counter c; int z; };\n"
                     "struct Dmi { ~Dmi() {} int a = 1; int b; };\n"
                     "struct Copyable { Copyable(int v) : v(v) {} Copyable(const Copyable& o) : v(o.v) {} int v; };\n"
                     "int copied() { Counter a(1); Counter b = a; return b.value; }\n"
                     "int assigned() { Counter a(1); Counter b(2); b = a; return 0; }\n"
                     "int undefined() { Declared d(1); return d.v; }\n"
                     "int virtual_destructor() { Virtual v; return 0; }\n"
                     "int raising() { Raises r; return 0; }\n"
                     "int holds() { Holds h; return 0; }\n"
                     "int initializers() { Dmi d; return d.b; }\n"
                     "int trivial() { Inner i = {1, 2u}; i.~Inner(); return 0; }\n"
                     "int temporary() { Counter c = Counter(1); return c.value; }\n"
                     "int unsummarized() { Counter c(1); return c.value; }\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const auto refused = [&](const std::vector<Special>& specials, std::string_view name, std::string_view rule,
                                 std::string_view what, int line) {
            const Document document = lower_document(
                unit, specials, name.empty() ? std::vector<std::string_view>{} : std::vector<std::string_view>{name});
            if (document.refused.empty()) {
                cppl::testing::fail(__FILE__, line, named(name, standard) + " was not refused by name");
                return;
            }
            if (document.refused.find(std::string(rule) + ": ") == std::string::npos ||
                document.refused.find(what) == std::string::npos) {
                cppl::testing::fail(__FILE__, line,
                                    named(name, standard) + " was refused otherwise: " + document.refused);
            }
        };
        refused({{"Delegates::Delegates", 1}}, "", "MEM-067", "delegating constructor", __LINE__);
        refused({{"Throws::Throws"}}, "", "MEM-067", "may exit by an exception", __LINE__);
        refused({{"Copyable::Copyable", 1}}, "", "MEM-067", "copy or move constructor", __LINE__);
        refused(kSpecials, "copied", "MEM-067", "a copy or a move", __LINE__);
        refused(kSpecials, "assigned", "MEM-067", "an assignment", __LINE__);
        refused(kSpecials, "undefined", "MEM-067", "which this unit does not define", __LINE__);
        refused(kSpecials, "virtual_destructor", "MEM-066", "a virtual destructor", __LINE__);
        refused(kSpecials, "raising", "MEM-066", "a destructor that may exit by an exception", __LINE__);
        refused(kSpecials, "holds", "MEM-066", "which declares a constructor or destructor", __LINE__);
        refused(kSpecials, "initializers", "MEM-067", "default member initializers", __LINE__);
        refused(kSpecials, "trivial", "MEM-067", "not user-provided", __LINE__);
        refused(kSpecials, "temporary", "MEM-066", "temporary", __LINE__);
        refused({}, "unsummarized", "MEM-067", "whose resource summary the lowering is not given", __LINE__);
    }
}

// Owning classes (MEM-068): a member of pointer type has no provenance in the
// calculus, so a class owning `new` storage through one -- its constructor
// allocating, its destructor deleting, its copy deleted -- is refused by name
// wherever it is met, as is one designating other storage. The same
// ownership held by a local pointer, which the calculus follows, is Checked.
CPPL_TEST(owning_classes_are_refused_by_name) {
    const std::string source = with_classes("struct Box {\n"
                                            "    Box(int v) : p(new int(v)) {}\n"
                                            "    ~Box() { delete p; }\n"
                                            "    Box(const Box&) = delete;\n"
                                            "    Box& operator=(const Box&) = delete;\n"
                                            "    int* p;\n"
                                            "};\n"
                                            "struct View { int* p; };\n"
                                            "struct Alias { Alias(int& x) : r(x) {} int& r; };\n"
                                            "int boxed() { Box b(1); return *b.p; }\n"
                                            "int viewed() { int x = 1; View v = {&x}; return *v.p; }\n"
                                            "int aliased() { int x = 1; Alias a(x); return a.r; }\n"
                                            "int manual() { int* p = new int(1); int v = *p; delete p; return v; }\n");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const auto refused = [&](const std::vector<Special>& specials, std::string_view name, int line) {
            const Document document = lower_document(
                unit, specials, name.empty() ? std::vector<std::string_view>{} : std::vector<std::string_view>{name});
            if (document.refused.find("MEM-068: ") == std::string::npos ||
                document.refused.find("is a pointer or reference") == std::string::npos) {
                cppl::testing::fail(__FILE__, line,
                                    named(name, standard) + " was not refused by MEM-068: " + document.refused);
            }
        };
        refused({{"Box::Box"}}, "", __LINE__);
        refused({{"Box::~Box"}}, "", __LINE__);
        refused({}, "boxed", __LINE__);
        refused({}, "viewed", __LINE__);
        refused({}, "aliased", __LINE__);
        const Document manual = lower_document(unit, {}, {"manual"});
        expect_checked(decide_document(manual, "manual", standard, __LINE__), "manual", standard, __LINE__);
    }
}
