#include "cppl/devtools/benchmark.hpp"

#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/files.hpp"
#include "cppl/devtools/process.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/devtools/temporary_directory.hpp"
#include "cppl/json/json.hpp"
#include "cppl/source/digest.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::devtools {

namespace {

namespace fs = std::filesystem;
using json::Value;

constexpr std::string_view kStandard = "c++20";
constexpr std::size_t kMaxBodyBytes = 4096;
constexpr int kMaxBraces = 8;
constexpr std::chrono::minutes kAdapterTimeout{2};
constexpr std::chrono::seconds kProgramTimeout{5};

constexpr std::array<const char*, 2> kTreatments = {"control", "skills"};

struct Task {
    std::string id;
    std::string subject;
    std::string prompt;
    std::string prefix;
    std::string harness;
    std::string wrong;
    std::string right;
};

std::string field(const Value& task, const char* name) {
    std::string text = task.find_string(name).value_or("");
    if (text.empty()) {
        throw Failure(std::string("a task lacks '") + name + "'");
    }
    return text;
}

std::vector<Task> read_tasks(std::string_view text) {
    const Value document = parse_document(text);
    if (!document.is_array() || document.as_array().empty()) {
        throw Failure("the tasks are not a list");
    }
    std::vector<Task> tasks;
    for (const Value& one : document.as_array()) {
        tasks.push_back({.id = field(one, "id"),
                         .subject = field(one, "subject"),
                         .prompt = field(one, "prompt"),
                         .prefix = field(one, "prefix"),
                         .harness = field(one, "harness"),
                         .wrong = field(one, "badBody"),
                         .right = field(one, "referenceBody")});
    }
    return tasks;
}

std::string program(const Task& task, const std::string& body) {
    return task.prefix + body + "\n}\n" + task.harness;
}

// Every claim is proven, rests on nothing and is not vacuous, and one is the task's.
bool is_clean(const Value& report, const std::string& subject) {
    const auto empty = [](const Value& record, const char* name) {
        return record.find(name)->as_array().empty();
    };
    const auto is = [](const Value& claim, const char* name) {
        const Value* value = claim.find(name);
        return value->is_boolean() && value->as_boolean();
    };
    const json::Array& claims = report.find("claims")->as_array();
    return report.find("counts")->find_number("unresolved_obligations") == 0.0 &&
           std::ranges::any_of(claims, [&](const Value& one) { return one.find_string("subject") == subject; }) &&
           std::ranges::all_of(claims,
                               [&](const Value& one) {
                                   const Value* floating = one.find("floating_environment");
                                   return one.find_string("status") == "PROVEN" && is(one, "assumption_free") &&
                                          !is(one, "vacuous") && (floating == nullptr || floating->is_null()) &&
                                          empty(one, "trusted_laws") && empty(one, "unsafe_blocks") &&
                                          empty(one, "library_models") && empty(one, "runtime_checks") &&
                                          empty(one, "imported_contracts");
                               }) &&
           empty(report, "trusted_laws") && empty(report, "imported_contracts") && empty(report, "unsafe_regions") &&
           empty(report, "runtime_validation_sites") && empty(report, "trusted_solvers") &&
           empty(report, "directly_trusted_automation");
}

struct Judgement {
    bool passed = false;
    std::string reason;
    Value evidence = Value::object();
};

// Proves the answer, builds it, reads what the proof rests on and runs the
// task's own checks of its results, in `directory`.
Judgement judge(const Compiler& compiler, const Task& task, const std::string& body, const fs::path& directory) {
    Judgement out;
    if (!is_allowed_body(body)) {
        out.reason = "the answer is not a body the benchmark allows";
        return out;
    }
    const fs::path source = directory / "candidate.cpp";
    const fs::path executable = directory / "candidate";
    const fs::path report = directory / "trust.json";
    write_new(source, program(task, body));

    const ProcessResult proof = compiler.run("prove", kStandard, source);
    out.evidence.set("proof", proof.to_json());
    if (!proves(proof, task.subject)) {
        out.reason = "the contract was not proven";
        return out;
    }
    const ProcessResult build = compiler.run(
        "build", kStandard, source, {"-o", executable.string(), "--cppl-emit-trust-report=" + report.string()});
    out.evidence.set("build", build.to_json());
    if (!build.succeeded()) {
        out.reason = "the program was not built";
        return out;
    }
    if (!is_clean(load_report(report), task.subject)) {
        out.reason = "the proof rests on an assumption, is vacuous or is of another claim";
        return out;
    }
    ProcessOptions options;
    options.timeout = kProgramTimeout;
    const ProcessResult run = run_process(fs::absolute(executable).string(), {}, options);
    out.evidence.set("run", run.to_json());
    out.passed = run.succeeded();
    out.reason = out.passed ? "proven, and right on every input tried" : "wrong on an input tried";
    return out;
}

// The judge's own control: it must refuse each task's wrong answer for the
// task's claim, and pass the right one.
void check_judge(const Compiler& compiler, const std::vector<Task>& tasks) {
    for (const Task& task : tasks) {
        const TemporaryDirectory work;
        const fs::path wrong = work.path() / "wrong.cpp";
        write_new(wrong, program(task, task.wrong));
        if (!refuses(compiler.run("prove", kStandard, wrong), task.subject)) {
            throw Failure("the compiler does not refuse the wrong answer to '" + task.id + "'");
        }
        const Judgement right = judge(compiler, task, task.right, work.path());
        if (!right.passed) {
            throw Failure("the right answer to '" + task.id + "' does not pass: " + right.reason);
        }
    }
}

struct Answer {
    std::string body;
    Value tokens; // as the adapter reports them, null when it does not
};

std::optional<Answer> read_answer(const ProcessResult& adapter) {
    if (!adapter.succeeded()) {
        return std::nullopt;
    }
    try {
        const Value document = parse_document(adapter.out);
        const std::optional<std::string> body = document.find_string("body");
        if (!body) {
            return std::nullopt;
        }
        const Value* tokens = document.find("tokens");
        const bool counted = tokens != nullptr && tokens->is_number() && tokens->as_number() >= 0;
        return Answer{.body = *body, .tokens = counted ? *tokens : Value()};
    } catch (const Failure&) {
        return std::nullopt;
    }
}

} // namespace

bool is_allowed_body(std::string_view body) {
    constexpr std::array<std::string_view, 8> kWords = {"return", "if", "else", "x", "balance", "amount", "u", "U"};
    constexpr std::array<std::string_view, 8> kRefused = {"//", "/*", "*/", "??", "..", "++", "--", "<:"};
    constexpr std::string_view kLetters = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_";
    constexpr std::string_view kDigits = "0123456789";
    const std::string word = std::string(kLetters) + std::string(kDigits);
    const std::string allowed = word + " \t\r\n{}();+-*/%<>=!&|?:.";
    if (body.empty() || body.size() > kMaxBodyBytes || body.find_first_not_of(allowed) != std::string_view::npos ||
        std::ranges::any_of(kRefused, [&](std::string_view one) { return body.contains(one); })) {
        return false;
    }
    int depth = 0;
    for (const char character : body) {
        depth += character == '{' ? 1 : (character == '}' ? -1 : 0);
        if (depth < 0 || depth > kMaxBraces) {
            return false;
        }
    }
    bool returns = false;
    for (std::size_t at = body.find_first_of(kLetters); at != std::string_view::npos;) {
        const std::size_t end = std::min(body.find_first_not_of(word, at), body.size());
        const std::string_view name = body.substr(at, end - at);
        if (std::ranges::find(kWords, name) == kWords.end()) {
            return false;
        }
        returns = returns || name == "return";
        at = body.find_first_of(kLetters, end);
    }
    return depth == 0 && returns;
}

Value run_benchmark(const Compiler& compiler, const BenchmarkOptions& options) {
    const std::string version = compiler.version();
    const std::string tasks_text = read_text(options.source_tree / "ai" / "benchmark" / "tasks" / "cases.json");
    const std::string guide = read_text(options.source_tree / "docs" / "DEVELOPER_GUIDE.md");
    const fs::path skills_directory = options.source_tree / "skills";
    const std::string skills = read_text(skills_directory / "cppl-write-code" / "SKILL.md") + "\n" +
                               read_text(skills_directory / "cppl-prove-code" / "SKILL.md") + "\n" +
                               read_text(skills_directory / "cppl-write-code" / "references" / "patterns.md");
    const std::vector<Task> tasks = read_tasks(tasks_text);
    check_judge(compiler, tasks);
    create_private_directory(options.output);

    Value records = Value::array();
    std::array<int, kTreatments.size()> passed{};
    for (int trial = 1; trial <= options.trials; ++trial) {
        for (const Task& task : tasks) {
            for (std::size_t turn = 0; turn < kTreatments.size(); ++turn) {
                // Each goes first in half of the trials.
                const std::size_t treatment = (turn + static_cast<std::size_t>(trial) + 1) % kTreatments.size();
                const std::string name = kTreatments.at(treatment);
                const fs::path directory = options.output / (task.id + "-" + std::to_string(trial) + "-" + name);
                create_private_directory(directory);

                Value request = Value::object();
                request.set("task", task.id);
                request.set("model", options.model);
                request.set("trial", trial);
                request.set("prompt", task.prompt);
                request.set("immutablePrefix", task.prefix);
                request.set("guide", guide);
                request.set("skills", name == "skills" ? Value(skills) : Value());
                ProcessOptions limits;
                limits.input = request.dump();
                limits.timeout = kAdapterTimeout;
                write_new(directory / "request.json", limits.input);

                const auto begun = std::chrono::steady_clock::now();
                const ProcessResult adapter = run_process(fs::absolute(options.adapter).string(), {}, limits);
                const auto took =
                    std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - begun);

                const std::optional<Answer> answer = read_answer(adapter);
                Judgement judgement;
                judgement.reason = "the adapter gave no answer";
                if (answer) {
                    judgement = judge(compiler, task, answer->body, directory);
                }
                passed.at(treatment) += judgement.passed ? 1 : 0;

                Value record = Value::object();
                record.set("task", task.id);
                record.set("trial", trial);
                record.set("treatment", name);
                record.set("passed", judgement.passed);
                record.set("reason", judgement.reason);
                record.set("milliseconds", static_cast<double>(took.count()));
                record.set("tokens", answer ? answer->tokens : Value());
                Value kept = record;
                kept.set("adapter", adapter.to_json());
                kept.set("evidence", std::move(judgement.evidence));
                write_new(directory / "result.json", indented(kept) + "\n");
                records.push_back(std::move(record));
            }
        }
    }

    Value totals = Value::object();
    for (std::size_t treatment = 0; treatment < kTreatments.size(); ++treatment) {
        Value group = Value::object();
        group.set("attempts", options.trials * static_cast<int>(tasks.size()));
        group.set("passed", passed.at(treatment));
        totals.set(kTreatments.at(treatment), std::move(group));
    }
    Value digests = Value::object();
    digests.set("tasks", source::hash_bytes(tasks_text).to_hex());
    digests.set("guide", source::hash_bytes(guide).to_hex());
    digests.set("skills", source::hash_bytes(skills).to_hex());
    Value summary = Value::object();
    summary.set("compiler", version);
    summary.set("model", options.model);
    summary.set("trials", options.trials);
    summary.set("inputs_sha256", std::move(digests));
    summary.set("totals", std::move(totals));
    summary.set("records", std::move(records));
    write_new(options.output / "summary.json", indented(summary) + "\n");
    return summary;
}

} // namespace cppl::devtools
