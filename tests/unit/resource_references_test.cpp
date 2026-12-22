// Reference parameters under the memory safety profile (SPEC.md MEM-069), and
// the compile's gate over their summaries.
//
// Each function with an lvalue reference parameter is lowered as a function
// whose pointer parameters are its references, after `this` in a member
// function, its summary of each derived from the reference's type alone: a
// reference to const takes a share of the object initialized and gives it
// back as it was taken, any other takes the object whole and initialized and
// gives it back at a version of its own. Each caller is lowered given the
// summaries of the functions before it and the document is certified through
// the checker's own rules and decided by the independent checker. Reads
// through `const int&`, writes through `int&`, class objects by `const T&` and
// `T&`, relays through two functions, an array element, a member and a
// dynamic object as arguments, a member function taking a reference, one
// object for two `const T&` parameters, a local reference bound to a
// reference parameter and distinct objects for two references are Checked.
// Their nearest twins are refused by the checker's rules: one object for two
// `T&` parameters and for a `T&` and a `const T&`, an argument whose lifetime
// ended, a deleted dynamic object, an uninitialized argument for `const T&`
// and for `T&`, a share passed where the whole is required, `delete &r` and a
// destructor called through a reference; so are two defined programs the
// lowering does not plan, pinned as conservative refusals. Forms the lowering
// does not model are refused by name. The compile derives the summaries of a
// unit's functions with reference parameters, and its gate admits each
// program only where it states its rule's form. Each case runs in
// C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-011, MEM-012, MEM-013, MEM-017, MEM-019, MEM-020, MEM-032, MEM-055, MEM-057, MEM-058, MEM-065, MEM-069
// TRUST.md TCB-MEM-006

#include "cppl/clang/resource_program.hpp"
#include "cppl/resource/certificate.hpp"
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
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace cppl;
using namespace resource_objects_test;

namespace {

using clangbridge::detail::ResourceSummaries;

constexpr std::string_view kCallees = "struct Pair { unsigned a; unsigned b; };\n"
                                      "struct Cell {\n"
                                      "    unsigned v;\n"
                                      "    unsigned get() const { return v; }\n"
                                      "    void set(unsigned x) { v = x; }\n"
                                      "    void take(const unsigned& x) { v = x; }\n"
                                      "    void give(unsigned& out) const { out = v; }\n"
                                      "};\n"
                                      "unsigned read(const unsigned& r) { return r; }\n"
                                      "void write(unsigned& r) { r = 2u; }\n"
                                      "unsigned first(const Pair& p) { return p.a; }\n"
                                      "void swap_in(Pair& p) { const unsigned t = p.a; p.a = p.b; p.b = t; }\n"
                                      "unsigned relay(const unsigned& r) { return read(r); }\n"
                                      "void relay_write(unsigned& r) { write(r); }\n"
                                      "void two(unsigned& a, unsigned& b) { a = 1u; b = 2u; }\n"
                                      "void mixed(unsigned& a, const unsigned& b) { a = b; }\n"
                                      "unsigned both(const unsigned& a, const unsigned& b) { return b; }\n"
                                      "unsigned peek(const Cell& c) { return c.get(); }\n"
                                      "void poke(Cell& c) { c.set(3u); }\n";

const std::vector<std::string_view> kOrder{"read",        "write",      "first",      "swap_in", "relay",
                                           "relay_write", "two",        "mixed",      "both",    "Cell::get",
                                           "Cell::set",   "Cell::take", "Cell::give", "peek",    "poke"};

std::string with_callees(std::string_view body) {
    return std::string(kCallees) + std::string(body);
}

// A document of `names`, each lowered in order given the summaries of those
// before it, as the compile finds them; the first refusal by name otherwise.
Document lower_in_order(const Unit& unit, const std::vector<std::string_view>& names) {
    Document document;
    ResourceSummaries summaries;
    for (const std::string_view name : names) {
        const CXCursor cursor = unit.definition(name);
        auto lowered = clangbridge::detail::lower_contracted_resource_program(cursor, Unit::usr(cursor), {}, summaries);
        if (!lowered) {
            document.refused = std::string(name) + ": " + lowered.error().rule + ": " + lowered.error().message;
            return document;
        }
        summaries.emplace(Unit::usr(cursor), lowered->program.contract);
        document.programs.emplace_back(std::string(name), std::move(*lowered));
    }
    return document;
}

std::vector<std::string_view> with_order(std::string_view name) {
    std::vector<std::string_view> names = kOrder;
    names.push_back(name);
    return names;
}

Decided decide_document(const Document& document) {
    if (!document.refused.empty()) {
        return Decided{"not lowered: " + document.refused, std::nullopt};
    }
    return decide(document.programs);
}

// Each case's problem, collected so that one run reports every case it finds
// wrong and not only the first.
using Problems = std::vector<std::string>;

void checked(Problems& problems, const Decided& decided, std::string_view name, std::string_view standard) {
    if (!decided.refused.empty()) {
        problems.push_back(named(name, standard) + " has no certificate: " + decided.refused);
    } else if (decided.verdict->assurance != resource::Assurance::Checked || !decided.verdict->assumptions.empty()) {
        problems.push_back(named(name, standard) + " is not checked: " + decided.verdict->refusal);
    }
}

void refused(Problems& problems, const Decided& decided, std::string_view name, std::string_view rule,
             std::string_view standard) {
    const bool produced = decided.refused.empty() && decided.verdict.has_value();
    const std::string refusal = produced ? decided.verdict->refusal : decided.refused;
    if (produced && decided.verdict->assurance != resource::Assurance::Rejected) {
        problems.push_back(named(name, standard) + " was not refused");
    } else if (refusal.find(rule) == std::string::npos) {
        problems.push_back(named(name, standard) + " was refused otherwise: " + refusal);
    }
}

void unmodeled(Problems& problems, const Program& lowered, std::string_view name, std::string_view rule,
               std::string_view what, std::string_view standard) {
    if (lowered) {
        problems.push_back(named(name, standard) + " was not refused by name");
    } else if (lowered.error().rule != rule || lowered.error().message.find(what) == std::string::npos) {
        problems.push_back(named(name, standard) + " was refused otherwise: " + lowered.error().rule + ": " +
                           lowered.error().message);
    }
}

void report(const Problems& problems, int line) {
    if (problems.empty()) {
        return;
    }
    std::string message;
    for (const std::string& problem : problems) {
        message += "\n  " + problem;
    }
    testing::fail(__FILE__, line, std::to_string(problems.size()) + " cases failed:" + message);
}

} // namespace

// A reference parameter is a pointer parameter of its own region: a scalar's
// one element at ghost offset and bounds, a class object's leaves at offset
// 0; a reference to const takes a share and gives it back as it was, any
// other the whole, given back at a version of its own. A member function's
// references follow `this`.
CPPL_TEST(reference_parameters_are_pointer_parameters) {
    const std::string source = with_callees("");
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const Document document = lower_in_order(unit, kOrder);
        if (!document.refused.empty()) {
            testing::fail(__FILE__, __LINE__, document.refused);
            continue;
        }
        const resource::Summary& read = document.programs[0].second.program.contract;
        CPPL_CHECK_EQ(read.pointer_parameters, std::uint32_t{1});
        CPPL_CHECK_EQ(read.ghost_parameters.size(), std::size_t{3});
        CPPL_CHECK_EQ(read.preconditions.size(), std::size_t{2});
        CPPL_CHECK(read.pre.chunks.size() == 1);
        CPPL_CHECK(!read.pre.chunks.front().permission.is_whole());
        CPPL_CHECK(read.pre.chunks.front().state == resource::ObjectState::Initialized);
        CPPL_CHECK(read.normal.state.chunks == read.pre.chunks);
        const resource::Summary& write = document.programs[1].second.program.contract;
        CPPL_CHECK(write.pre.chunks.size() == 1);
        CPPL_CHECK(write.pre.chunks.front().permission.is_whole());
        CPPL_CHECK(write.pre.chunks.front().state == resource::ObjectState::Initialized);
        CPPL_CHECK(write.normal.state.chunks.size() == 1);
        CPPL_CHECK(write.normal.state.chunks.front().state == resource::ObjectState::Initialized);
        CPPL_CHECK(!(write.normal.state.chunks.front().version == write.pre.chunks.front().version));
        const resource::Summary& first = document.programs[2].second.program.contract;
        CPPL_CHECK(first.ghost_parameters.empty());
        CPPL_CHECK(first.pre.provenance.size() == 1);
        CPPL_CHECK(first.pre.provenance.front().stride == 2);
        const resource::Summary& two = document.programs[6].second.program.contract;
        CPPL_CHECK_EQ(two.pointer_parameters, std::uint32_t{2});
        CPPL_CHECK_EQ(two.regions, std::uint32_t{2});
        const resource::Summary& give = document.programs[12].second.program.contract;
        CPPL_CHECK_EQ(give.pointer_parameters, std::uint32_t{2});
        CPPL_CHECK(give.pre.chunks.size() == 2);
        CPPL_CHECK(!give.pre.chunks[0].permission.is_whole());
        CPPL_CHECK(give.pre.chunks[1].permission.is_whole());
        CPPL_CHECK(give.normal.state.chunks.size() == 2);
        CPPL_CHECK(give.normal.state.chunks[0] == give.pre.chunks[0]);
        // A caller passes the pointer of each object its argument designates.
        const resource::Function& relay = document.programs[5].second.program;
        const auto calls = all_of<resource::Call>(relay);
        CPPL_CHECK(calls.size() == 1);
        CPPL_CHECK(calls.front()->pointers.size() == 1);
        CPPL_CHECK(calls.front()->pointers.front() == resource::PointerVar{0});
    }
}

// Every admitted form, certified with its callees in one document and checked
// with no assumption.
CPPL_TEST(reference_calls_are_certified) {
    const std::string source =
        with_callees("unsigned local_read() { unsigned x = 1u; return read(x); }\n"
                     "unsigned local_write() { unsigned x = 1u; write(x); return x; }\n"
                     "unsigned objects() { Pair p{1u, 2u}; swap_in(p); return first(p); }\n"
                     "unsigned relayed() { unsigned x = 1u; relay_write(x); return relay(x); }\n"
                     "unsigned element() { unsigned a[3] = {1u, 2u, 3u}; write(a[1]); return read(a[2]); }\n"
                     "unsigned member() { Pair p{1u, 2u}; write(p.b); return read(p.b); }\n"
                     "unsigned dynamic() {\n"
                     "    unsigned* p = new unsigned(1u);\n"
                     "    write(*p);\n"
                     "    const unsigned v = read(*p);\n"
                     "    delete p;\n"
                     "    return v;\n"
                     "}\n"
                     "unsigned through_reference() { unsigned x = 1u; unsigned& r = x; write(r); return read(r); }\n"
                     "unsigned distinct() { unsigned x = 1u; unsigned y = 2u; two(x, y); mixed(x, y); return x; }\n"
                     "unsigned methods() { Cell c{1u}; unsigned out = 0u; c.take(out); c.give(out); return out; }\n"
                     "unsigned cells() { Cell c{1u}; poke(c); return peek(c); }\n"
                     "unsigned kept(const unsigned& r) { const unsigned v = read(r); return v + r; }\n"
                     "unsigned scalar_param(unsigned n, const unsigned& r) { return n + r; }\n"
                     "unsigned shared_twice() { unsigned x = 1u; return both(x, x); }\n"
                     "unsigned bound_again(unsigned& r) { unsigned& s = r; s = 1u; return r; }\n"
                     "unsigned class_relay(Cell& c) { poke(c); return c.get(); }\n");
    const std::vector<std::string_view> names{"local_read",   "local_write",  "objects",     "relayed",
                                              "element",      "member",       "dynamic",     "through_reference",
                                              "distinct",     "methods",      "cells",       "kept",
                                              "scalar_param", "shared_twice", "bound_again", "class_relay"};
    Problems problems;
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        for (const std::string_view name : names) {
            checked(problems, decide_document(lower_in_order(unit, with_order(name))), name, standard);
        }
    }
    report(problems, __LINE__);
}

// The nearest twins, each refused by the checker's rules: the lowering binds
// each argument to the object it designates, and the checker finds what the
// state does not allow.
CPPL_TEST(misuses_of_references_are_refused_by_the_checker) {
    const std::string source =
        with_callees("unsigned same_twice() { unsigned x = 1u; two(x, x); return x; }\n"
                     "unsigned write_and_read() { unsigned x = 1u; mixed(x, x); return x; }\n"
                     "unsigned ended() { unsigned* p = nullptr; { unsigned x = 1u; p = &x; } return read(*p); }\n"
                     "unsigned deleted() { unsigned* p = new unsigned(1u); delete p; return read(*p); }\n"
                     "unsigned uninitialized() { unsigned x; return read(x); }\n"
                     "unsigned out_parameter() { unsigned x; write(x); return x; }\n"
                     "struct Loose { mutable unsigned m; void leak() const { write(m); } };\n"
                     "struct Life { Life(unsigned x) : v(x) {} ~Life() {} unsigned v; };\n"
                     "void end(Life& l) { l.~Life(); }\n"
                     "unsigned self_alias() { Cell c{1u}; c.take(c.v); return c.v; }\n"
                     "void destroy(unsigned& r) { delete &r; }\n"
                     "unsigned relay_then_read(unsigned& r) { write(r); return r; }\n"
                     "unsigned looped(unsigned& r) {\n"
                     "    unsigned i = 0u;\n"
                     "    while (i < 1u) { r = i; i = 1u; }\n"
                     "    return r;\n"
                     "}\n");
    Problems problems;
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const auto twin = [&](const std::vector<std::string_view>& names, std::string_view rule) {
            refused(problems, decide_document(lower_in_order(unit, names)), names.back(), rule, standard);
        };
        twin(with_order("same_twice"), "MEM-019");
        twin(with_order("write_and_read"), "MEM-019");
        twin(with_order("ended"), "MEM-017");
        twin(with_order("deleted"), "MEM-017");
        twin(with_order("uninitialized"), "MEM-019");
        twin(with_order("out_parameter"), "MEM-019");
        twin({"write", "Loose::leak"}, "MEM-019");
        twin({"Life::~Life", "end"}, "cannot be brought to the state planned for it");
        twin(with_order("self_alias"), "MEM-019");
        twin({"destroy"}, "MEM-012");
        // Conservative refusals of defined programs: the producer gives the
        // contents a callee gives back of the caller's own reference parameter
        // a version the lowering does not plan, and a loop's head keeps no
        // precondition that the object a reference parameter designates lies
        // within its bounds where its body changes a fact it keeps.
        twin({"write", "relay_then_read"}, "MEM-011");
        twin({"looped"}, "MEM-020");
    }
    report(problems, __LINE__);
}

// Forms the lowering does not model, each refused by name where it is met.
CPPL_TEST(reference_forms_are_refused_by_name) {
    const std::string source =
        with_callees("unsigned rvalue(unsigned&& r) { return r; }\n"
                     "unsigned array(const unsigned (&a)[2]) { return 0u; }\n"
                     "unsigned pointer(unsigned*& p) { return 0u; }\n"
                     "unsigned function(unsigned (&g)()) { return 0u; }\n"
                     "unsigned volatiles(volatile unsigned& r) { return 0u; }\n"
                     "unsigned& returned(unsigned& r) { return r; }\n"
                     "unsigned literal() { return read(1u); }\n"
                     "unsigned computed(unsigned x) { const unsigned y = read(x + 1u); return y; }\n"
                     "unsigned converted() { unsigned short s = 1u; return read(s); }\n"
                     "struct Made { Made(const unsigned& x) : v(x) {} unsigned v; };\n"
                     "void mix(unsigned* p, unsigned& r) { r = 1u; }\n"
                     "struct Outer { Pair in; unsigned w; };\n"
                     "unsigned subobject() { Outer o{{1u, 2u}, 3u}; return first(o.in); }\n"
                     "struct Row { unsigned m[2]; };\n"
                     "unsigned row_element() { Row s{{1u, 2u}}; return read(s.m[1]); }\n"
                     "unsigned indexed(unsigned i) { unsigned a[2] = {1u, 2u}; return read(a[i]); }\n"
                     "unsigned past() { unsigned a[2] = {1u, 2u}; return read(a[2]); }\n"
                     "void cast(const unsigned& r) { const_cast<unsigned&>(r) = 1u; }\n"
                     "struct Holds { unsigned& r; };\n"
                     "unsigned held(Holds& h) { return 0u; }\n"
                     "struct Rv { unsigned v; unsigned f(unsigned&& r) { return r; } };\n"
                     "unsigned unsummarized() { unsigned x = 1u; return read(x); }\n");
    Problems problems;
    for (const std::string_view standard : kStandards) {
        const Unit unit(source, standard);
        const auto by_name = [&](std::string_view name, std::string_view rule, std::string_view what) {
            const CXCursor cursor = unit.definition(name);
            unmodeled(problems, clangbridge::detail::lower_resource_program(cursor, Unit::usr(cursor), {}), name, rule,
                      what, standard);
        };
        by_name("rvalue", "MEM-069", "an rvalue reference");
        by_name("array", "MEM-069", "a reference to an array");
        by_name("pointer", "MEM-069", "a reference to a pointer");
        by_name("function", "MEM-069", "a reference to a function");
        by_name("volatiles", "MEM-069", "a reference to a volatile object");
        by_name("returned", "MEM-069", "returning a reference");
        by_name("literal", "MEM-069", "a temporary the call materializes");
        by_name("computed", "MEM-069", "a temporary the call materializes");
        by_name("converted", "MEM-069", "a temporary the call materializes");
        by_name("Made::Made", "MEM-069", "constructor 'Made'");
        by_name("mix", "MEM-069", "both a reference parameter and a pointer parameter");
        by_name("cast", "MEM-052", "CXXConstCastExpr");
        by_name("held", "MEM-066", "class 'Holds'");
        by_name("Rv::f", "MEM-069", "an rvalue reference");
        by_name("unsummarized", "MEM-069", "whose summary the lowering is not given");
        const auto in_order = [&](std::string_view name, std::string_view rule, std::string_view what) {
            const Document document = lower_in_order(unit, with_order(name));
            if (document.refused.find(std::string(name) + ": " + std::string(rule)) != 0 ||
                document.refused.find(what) == std::string::npos) {
                problems.push_back(named(name, standard) + " was refused otherwise: " + document.refused);
            }
        };
        in_order("subobject", "MEM-069", "a member subobject or an array element of class type");
        in_order("row_element", "MEM-069", "an element of an array member");
        in_order("indexed", "MEM-069", "an index that is not a literal");
        in_order("past", "MEM-069", "an index that is not a literal within its array");
    }
    report(problems, __LINE__);
}

// The compile derives the summary of each function with a reference parameter
// the unit defines, and its gate admits each program only where it states
// its rule's form; a caller of a function whose form it refuses is not
// covered.
CPPL_TEST(the_gate_admits_only_the_reference_forms) {
    const std::string source = with_callees("unsigned caller() { unsigned x = 1u; write(x); Pair p{1u, 2u};\n"
                                            "    swap_in(p); Cell c{1u}; c.give(x); return read(x); }\n");
    const std::vector<std::string_view> names{"read", "write", "swap_in", "Cell::give", "caller"};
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
        if (programs.size() != names.size() || programs[4].program.nodes.empty()) {
            continue;
        }
        const auto one = [](bool shared, bool object) {
            return std::vector<clangbridge::ImplicitReference>(1, clangbridge::ImplicitReference{shared, object});
        };
        CPPL_CHECK(programs[0].references == one(true, false));
        CPPL_CHECK(programs[1].references == one(false, false));
        CPPL_CHECK(programs[2].references == one(false, true));
        CPPL_CHECK(programs[3].implicit == clangbridge::ImplicitSummary::ConstMember);
        CPPL_CHECK(programs[3].references == one(false, false));
        CPPL_CHECK(programs[4].references.empty());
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
        // A reference to const taking the whole object.
        auto changed = programs;
        changed[0].program.contract.pre.chunks.front().permission = resource::Fraction::whole();
        changed[0].program.contract.normal.state.chunks.front().permission = resource::Fraction::whole();
        auto judged = gate(changed);
        refused_with(judged[0], unlike, __LINE__);
        refused_with(judged[4], "it calls 'read', which is not covered", __LINE__);
        CPPL_CHECK(judged[1].has_value());
        // A reference giving its object back indeterminate, an out-parameter.
        changed = programs;
        changed[1].program.contract.pre.chunks.front().state = resource::ObjectState::Indeterminate;
        refused_with(gate(changed)[1], unlike, __LINE__);
        // A scalar reference without the bound that its element lies within
        // its object.
        changed = programs;
        changed[1].program.contract.preconditions.pop_back();
        refused_with(gate(changed)[1], unlike, __LINE__);
        // A class reference designating less than the whole object.
        changed = programs;
        changed[2].program.contract.pre.chunks.front().footprint.hi = resource::integer(1);
        refused_with(gate(changed)[2], unlike, __LINE__);
        // A reference marked as one to const.
        changed = programs;
        changed[1].references.front().shared = true;
        refused_with(gate(changed)[1], unlike, __LINE__);
        // A member function's reference given back before `this`.
        changed = programs;
        std::swap(changed[3].program.contract.normal.state.chunks[0],
                  changed[3].program.contract.normal.state.chunks[1]);
        refused_with(gate(changed)[3], unlike, __LINE__);
        // A program of a function with references not marked as one states a
        // contract no verified definition states.
        changed = programs;
        changed[1].references.clear();
        refused_with(gate(changed)[1], "cannot rest on a contract assumption", __LINE__);
    }
}
