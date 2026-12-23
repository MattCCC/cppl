// What a loop's head keeps of what a contract grants (SPEC.md MEM-020,
// MEM-059, MEM-061, MEM-065, MEM-069).
//
// A loop's head is a meet a back edge reaches after it was produced. Where the
// back edge does not bring a fact the head's context holds, the head gives up
// that fact and keeps the others, such as the precondition that the object a
// reference parameter, a contracted pointer parameter or `this` designates
// lies within its bounds, which every route brings as it is. After a call,
// what the callee gives back takes the version the lowering planned for it,
// by the checker's Revise. The lowered functions are certified together in
// one document and checked by the independent checker: loops over `const T&`,
// `T&`, a contracted pointer and `this`, and a reference relayed to a callee
// and read, are Checked with no assumption. Their twins, a body that ends or
// releases the object the head needs, are refused by the checker's own rules.
// Each case runs in C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-012, MEM-018, MEM-020, MEM-059, MEM-061, MEM-065, MEM-069

#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/resource_contract.hpp"
#include "cppl/testing/test.hpp"
#include "resource_lowering.hpp"
#include "resource_objects_support.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace cppl;
using namespace resource_objects_test;

namespace {

using clangbridge::detail::ResourceSummaries;
using Kind = obligations::ResourceClauseKind;

// A clause of one kind over pointer parameter `parameter`.
obligations::ResourceClause clause(Kind kind, std::uint32_t parameter) {
    obligations::ResourceClause made;
    made.kind = kind;
    made.pointers = {obligations::ResourcePointer{false, parameter}};
    return made;
}

struct Contract {
    std::string_view function;
    std::uint32_t pointers = 0;
    std::vector<obligations::ResourceClause> pre;
    std::vector<obligations::ResourceClause> post;
};

// A document of `names`, each lowered in order given the summaries of those
// before it and the contracts stated, as the compile finds them; the first
// refusal by name otherwise.
Document lower_in_order(const Unit& unit, const std::vector<std::string_view>& names,
                        const std::vector<Contract>& contracts = {}) {
    Document document;
    ResourceSummaries summaries;
    for (const Contract& contract : contracts) {
        const CXCursor cursor = unit.definition(contract.function);
        obligations::ResourceContract stated;
        stated.symbol = Unit::usr(cursor);
        stated.pointer_strides.assign(contract.pointers, 1);
        const CXType result = clang_getCursorResultType(cursor);
        if (clang_getCanonicalType(result).kind != CXType_Void) {
            const auto scalar = clangbridge::detail::resource_scalar(result);
            if (!scalar) {
                document.refused = std::string(contract.function) + ": a result the test does not model";
                return document;
            }
            stated.logical_result = kernel::Type{*scalar};
        }
        stated.preconditions = contract.pre;
        stated.postconditions = contract.post;
        auto lowered = obligations::lower_resource_contract(stated);
        if (!lowered) {
            document.refused =
                std::string(contract.function) + ": " + lowered.error().rule + ": " + lowered.error().message;
            return document;
        }
        summaries.emplace(stated.symbol, std::move(*lowered));
    }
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

Decided decide_document(const Document& document) {
    if (!document.refused.empty()) {
        return Decided{"not lowered: " + document.refused, std::nullopt};
    }
    return decide(document.programs);
}

constexpr std::string_view kSource = "struct Cell {\n"
                                     "    unsigned v;\n"
                                     "    void spin() {\n"
                                     "        unsigned i = 0u;\n"
                                     "        while (i < 3u) { v = i; i = i + 1u; }\n"
                                     "    }\n"
                                     "    unsigned twice() const {\n"
                                     "        unsigned t = 0u;\n"
                                     "        for (unsigned i = 0u; i < 2u; ++i) { t = t + v; }\n"
                                     "        return t;\n"
                                     "    }\n"
                                     "};\n"
                                     "struct Life { Life(unsigned x) : v(x) {} ~Life() {} unsigned v; };\n"
                                     "void write(unsigned& r) { r = 2u; }\n"
                                     "unsigned summed(const unsigned& r) {\n"
                                     "    unsigned t = 0u;\n"
                                     "    for (unsigned i = 0u; i < 3u; ++i) { t = t + r; }\n"
                                     "    return t;\n"
                                     "}\n"
                                     "unsigned looped(unsigned& r) {\n"
                                     "    unsigned i = 0u;\n"
                                     "    while (i < 1u) { r = i; i = 1u; }\n"
                                     "    return r;\n"
                                     "}\n"
                                     "unsigned counted(unsigned& r) {\n"
                                     "    for (unsigned i = 0u; i < 4u; ++i) { r = r + i; }\n"
                                     "    return r;\n"
                                     "}\n"
                                     "unsigned relay_then_read(unsigned& r) { write(r); return r; }\n"
                                     "unsigned relayed_in_loop(unsigned& r) {\n"
                                     "    for (unsigned i = 0u; i < 2u; ++i) { write(r); }\n"
                                     "    return r;\n"
                                     "}\n"
                                     "void zeroed(int* p) {\n"
                                     "    unsigned i = 0u;\n"
                                     "    while (i < 3u) { *p = 0; i = i + 1u; }\n"
                                     "}\n"
                                     "int peeked(int* p) {\n"
                                     "    int t = 0;\n"
                                     "    for (unsigned i = 0u; i < 2u; ++i) { t = *p; }\n"
                                     "    return t;\n"
                                     "}\n"
                                     "void ends_in_loop(Life& l) {\n"
                                     "    for (unsigned i = 0u; i < 2u; ++i) { l.~Life(); }\n"
                                     "}\n"
                                     "void releases_in_loop(int* p) {\n"
                                     "    for (unsigned i = 0u; i < 2u; ++i) { delete p; }\n"
                                     "}\n";

} // namespace

// A loop over the object a reference parameter, a contracted pointer or
// `this` designates keeps the precondition that it lies within its bounds,
// and a reference relayed to a callee is read at the version the lowering
// planned (MEM-020, MEM-059, MEM-061, MEM-065, MEM-069).
CPPL_TEST(loop_heads_keep_what_a_contract_grants) {
    // As a compile derives them: a capability is stated of the call, so of its
    // end as well (MEM-059).
    const std::vector<Contract> contracts{
        Contract{"zeroed", 1, {clause(Kind::Writable, 0)}, {clause(Kind::Writable, 0)}},
        Contract{"peeked", 1, {clause(Kind::Readable, 0)}, {clause(Kind::Readable, 0)}},
    };
    for (const std::string_view standard : kStandards) {
        const Unit unit(kSource, standard);
        const auto check = [&](const std::vector<std::string_view>& names, const std::vector<Contract>& stated,
                               int line) {
            expect_checked(decide_document(lower_in_order(unit, names, stated)), names.back(), standard, line);
        };
        check({"summed"}, {}, __LINE__);
        check({"looped"}, {}, __LINE__);
        check({"counted"}, {}, __LINE__);
        check({"write", "relay_then_read"}, {}, __LINE__);
        check({"write", "relayed_in_loop"}, {}, __LINE__);
        check({"zeroed"}, {contracts[0]}, __LINE__);
        check({"peeked"}, {contracts[1]}, __LINE__);
        check({"Cell::spin"}, {}, __LINE__);
        check({"Cell::twice"}, {}, __LINE__);
    }
}

// The twins: a body that ends the object the head needs on its next iteration
// brings the head other chunks than it holds (MEM-018), and one that releases
// an object the contract only lends has no authority to (MEM-012).
CPPL_TEST(loops_that_end_what_their_head_needs_are_refused) {
    const std::vector<Contract> contracts{
        Contract{"releases_in_loop", 1, {clause(Kind::Writable, 0)}, {clause(Kind::Writable, 0)}}};
    for (const std::string_view standard : kStandards) {
        const Unit unit(kSource, standard);
        expect_refused(decide_document(lower_in_order(unit, {"Life::~Life", "ends_in_loop"})), "ends_in_loop",
                       "MEM-018", standard, __LINE__);
        expect_refused(decide_document(lower_in_order(unit, {"releases_in_loop"}, contracts)), "releases_in_loop",
                       "MEM-012", standard, __LINE__);
    }
}
