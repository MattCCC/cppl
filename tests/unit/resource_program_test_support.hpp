#pragma once

// How the resource lowering tests (unit_resource_program_test) lower a unit
// and read the program it gives: the unit is lexed, recognized and analyzed as
// the driver analyzes it, with the memory safety profile selected or not, in
// one C++ standard; a program is read back as a listing of its nodes.

#include "cppl/analysis/analyze.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/source/profile.hpp"
#include "cppl/testing/test.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace resource_program_test {

// Every case runs in each of these (AGENTS.md; lane rule 9).
inline constexpr std::array<std::string_view, 4> kStandards{"c++17", "c++20", "c++23", "c++26"};

// A unit lowered, kept together and in place because the tokens refer into
// the text.
struct Lowered {
    std::string text;
    std::unique_ptr<cppl::frontend::TokenStream> stream;
    cppl::frontend::Syntax syntax;
    cppl::clangbridge::TranslationUnit unit;
};

inline std::vector<std::string> parse_arguments(std::string_view standard) {
    std::vector<std::string> arguments{"-std=" + std::string(standard), "-x", "c++"};
#ifdef CPPL_TEST_SYSROOT
    arguments.insert(arguments.end(), {"-isysroot", CPPL_TEST_SYSROOT, "-resource-dir", CPPL_TEST_RESOURCE_DIR});
#endif
    return arguments;
}

inline std::unique_ptr<Lowered> lower(std::string_view source, std::string_view standard, bool profile = true) {
    auto lowered = std::make_unique<Lowered>();
    lowered->text = "# 1 \"main.cpp\"\n" + std::string(source);
    lowered->stream = std::make_unique<cppl::frontend::TokenStream>(cppl::frontend::lex(lowered->text, "main.cpp"));
    cppl::diagnostics::Engine engine;
    lowered->syntax = cppl::frontend::recognize(*lowered->stream, engine);
    if (engine.has_errors()) {
        cppl::testing::fail(__FILE__, __LINE__, "the unit was not recognized: " + std::string(source));
    }
    cppl::clangbridge::ParseRequest request;
    request.path = "main.cpp";
    request.arguments = parse_arguments(standard);
    request.profile = profile ? cppl::source::MemoryProfile::MemorySafe : cppl::source::MemoryProfile::Ordinary;
    auto analyzed = cppl::analysis::analyze(*lowered->stream, lowered->syntax, {}, request);
    if (!analyzed.has_value()) {
        cppl::testing::fail(__FILE__, __LINE__, "the unit was not analyzed: " + analyzed.error());
    }
    if (analyzed->unit.has_errors) {
        std::string reported;
        for (const auto& diagnostic : analyzed->unit.diagnostics) {
            reported += diagnostic.message + "\n";
        }
        cppl::testing::fail(__FILE__, __LINE__,
                            "Clang rejected the unit in " + std::string(standard) + ":\n" + reported + "in:\n" +
                                std::string(source));
    }
    lowered->unit = std::move(analyzed->unit);
    return lowered;
}

inline const cppl::clangbridge::Function& function_named(const Lowered& lowered, std::string_view name) {
    for (const auto& function : lowered.unit.functions) {
        if (function.name == name && (function.resource_program || function.resource_refusal)) {
            return function;
        }
    }
    const auto* found = lowered.unit.find_by_name(name);
    if (found == nullptr) {
        cppl::testing::fail(__FILE__, __LINE__, "no function '" + std::string(name) + "'");
    }
    return *found;
}

inline const cppl::clangbridge::ResourceProgram& program_of(const Lowered& lowered, std::string_view name) {
    const auto& function = function_named(lowered, name);
    if (!function.resource_program.has_value()) {
        cppl::testing::fail(__FILE__, __LINE__,
                            "'" + std::string(name) + "' has no program: " +
                                (function.resource_refusal ? function.resource_refusal->message : "nothing"));
    }
    return *function.resource_program;
}

inline const cppl::clangbridge::ResourceRefusal& refusal_of(const Lowered& lowered, std::string_view name) {
    const auto& function = function_named(lowered, name);
    if (!function.resource_refusal.has_value()) {
        cppl::testing::fail(__FILE__, __LINE__, "'" + std::string(name) + "' was not refused");
    }
    return *function.resource_refusal;
}

inline std::string edge_name(cppl::resource::EdgeKind kind) {
    switch (kind) {
        case cppl::resource::EdgeKind::Normal:
            return "N";
        case cppl::resource::EdgeKind::Exceptional:
            return "E";
        case cppl::resource::EdgeKind::True:
            return "T";
        case cppl::resource::EdgeKind::False:
            return "F";
        case cppl::resource::EdgeKind::NotNull:
            return "NN";
        case cppl::resource::EdgeKind::Null:
            return "NL";
    }
    return "?";
}

inline std::string state_name(cppl::resource::ObjectState state) {
    switch (state) {
        case cppl::resource::ObjectState::Absent:
            return "absent";
        case cppl::resource::ObjectState::Indeterminate:
            return "indet";
        case cppl::resource::ObjectState::Initialized:
            return "init";
    }
    return "?";
}

// One line per node: its index, its operation and what the listing needs of
// it, then each edge as its kind and target.
inline std::string listing(const cppl::resource::Function& program) {
    using namespace cppl::resource;
    std::string text;
    for (std::size_t index = 0; index < program.nodes.size(); ++index) {
        const Node& node = program.nodes[index];
        text += std::to_string(index) + " ";
        text += std::visit(
            [](const auto& operation) -> std::string {
                using Op = std::decay_t<decltype(operation)>;
                const auto p = [](PointerVar pointer) {
                    return "p" + std::to_string(pointer.value);
                };
                const auto v = [](Version version) {
                    return "v" + std::to_string(version.value);
                };
                if constexpr (std::is_same_v<Op, Acquire>) {
                    return "acquire " + p(operation.result) + " r" + std::to_string(operation.region.value);
                } else if constexpr (std::is_same_v<Op, Begin>) {
                    return "begin " + p(operation.result) + " " + p(operation.storage) + " " +
                           state_name(operation.established) + " " + v(operation.version);
                } else if constexpr (std::is_same_v<Op, Read>) {
                    return "read l" + std::to_string(operation.target.value) + " " + p(operation.pointer) + " " +
                           v(operation.version);
                } else if constexpr (std::is_same_v<Op, Write>) {
                    return "write " + p(operation.pointer) + " " + v(operation.version);
                } else if constexpr (std::is_same_v<Op, End>) {
                    return "end " + p(operation.pointer) + " " + v(operation.version);
                } else if constexpr (std::is_same_v<Op, Release>) {
                    return "release " + p(operation.pointer);
                } else if constexpr (std::is_same_v<Op, Branch>) {
                    return "branch";
                } else if constexpr (std::is_same_v<Op, Require>) {
                    return "require";
                } else if constexpr (std::is_same_v<Op, Return>) {
                    return operation.logical_results.empty() ? "return" : "return value";
                } else {
                    return "other";
                }
            },
            node.operation);
        for (const Edge& edge : node.edges) {
            text += " " + edge_name(edge.kind) + std::to_string(edge.target);
        }
        text += "\n";
    }
    return text;
}

// What holds of every program the lowering gives, whatever its body: every
// edge leads to a node; a branch has its true and its false edge, a return
// none, and every other operation one normal edge; every node is reached from
// the entry; and nothing automatic is live where the function returns.
inline void check_well_formed(const cppl::clangbridge::ResourceProgram& lowered) {
    using namespace cppl::resource;
    const Function& program = lowered.program;
    CPPL_CHECK(!program.nodes.empty());
    CPPL_CHECK_EQ(lowered.locations.size(), program.nodes.size());
    CPPL_CHECK_EQ(lowered.live.size(), program.nodes.size());
    std::vector<bool> reached(program.nodes.size(), false);
    std::vector<std::size_t> pending{0};
    reached[0] = true;
    while (!pending.empty()) {
        const std::size_t at = pending.back();
        pending.pop_back();
        for (const Edge& edge : program.nodes[at].edges) {
            CPPL_CHECK(edge.target < program.nodes.size());
            if (!reached[edge.target]) {
                reached[edge.target] = true;
                pending.push_back(edge.target);
            }
        }
    }
    for (std::size_t index = 0; index < program.nodes.size(); ++index) {
        CPPL_CHECK(reached[index]);
        const Node& node = program.nodes[index];
        if (std::holds_alternative<Branch>(node.operation)) {
            CPPL_CHECK_EQ(node.edges.size(), std::size_t{2});
            CPPL_CHECK(node.edges[0].kind == EdgeKind::True);
            CPPL_CHECK(node.edges[1].kind == EdgeKind::False);
        } else if (std::holds_alternative<Return>(node.operation)) {
            CPPL_CHECK(node.edges.empty());
            CPPL_CHECK(lowered.live[index].empty());
        } else {
            CPPL_CHECK_EQ(node.edges.size(), std::size_t{1});
            CPPL_CHECK(node.edges[0].kind == EdgeKind::Normal);
        }
    }
    CPPL_CHECK(program.contract.pre == ResourceState{});
    CPPL_CHECK(program.contract.normal.state == ResourceState{});
}

// The nodes that lead to `target`, by the edges that lead there.
inline std::vector<std::pair<std::size_t, cppl::resource::EdgeKind>> predecessors(
    const cppl::resource::Function& program, std::size_t target) {
    std::vector<std::pair<std::size_t, cppl::resource::EdgeKind>> found;
    for (std::size_t index = 0; index < program.nodes.size(); ++index) {
        for (const cppl::resource::Edge& edge : program.nodes[index].edges) {
            if (edge.target == target) {
                found.emplace_back(index, edge.kind);
            }
        }
    }
    return found;
}

} // namespace resource_program_test
