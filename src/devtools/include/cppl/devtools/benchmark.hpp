#pragma once

// A small comparison of coding agents with and without the C++L skills
// (ai/benchmark/README.md). A model is behind an adapter, a program that reads
// one request and writes one answer.

#include "cppl/devtools/compiler.hpp"
#include "cppl/json/json.hpp"

#include <filesystem>
#include <string>
#include <string_view>

namespace cppl::devtools {

struct BenchmarkOptions {
    std::filesystem::path adapter;
    std::string model;
    std::filesystem::path output;      // a directory that does not exist yet
    std::filesystem::path source_tree; // the C++L source tree, for its tasks, guide and skills
    int trials = 1;
};

// Whether an answer is a body of the few words, numbers and operators the tasks
// need. It keeps an answer from changing the contract it is judged by, or from
// calling anything. It is no sandbox.
[[nodiscard]] bool is_allowed_body(std::string_view body);

// Judges the tasks' own right and wrong answers first, and throws Failure unless
// both are judged so. Then asks the adapter, and returns the summary.
json::Value run_benchmark(const Compiler& compiler, const BenchmarkOptions& options);

} // namespace cppl::devtools
