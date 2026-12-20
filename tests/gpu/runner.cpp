#include "cppl/testing/parallel.hpp"
#include "gpu.hpp"

#include <algorithm>
#include <array>
#include <cfenv>
#include <charconv>
#include <chrono>
#include <cstddef>
#include <exception>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <optional>
#include <ratio>
#include <span>
#include <stdexcept>
#include <string_view>
#include <system_error>
#include <vector>

namespace gpu {
namespace {
using Clock = std::chrono::steady_clock;
double elapsed(Clock::time_point from) {
    return std::chrono::duration<double, std::milli>(Clock::now() - from).count();
}
constexpr Index max_cases = 1u << 26;
struct Options {
    std::string_view action;
    std::optional<Index> device, workload, count, id;
    Index batch = 65536;
    Word seed = 0xb7e151628aed2a6bULL;
    Word memory = 128u << 20;
    bool stress{};
};

template <class T> T number(std::string_view s, T lower, T upper) {
    T value{};
    auto [end, error] = std::from_chars(s.data(), s.data() + s.size(), value);
    if (error != std::errc{} || end != s.data() + s.size() || value < lower || value > upper)
        throw std::invalid_argument("invalid numeric option");
    return value;
}

Options parse(std::span<char*> args) {
    Options opts{};
    if (args.empty())
        throw std::invalid_argument("expected devices, check, validate, stress, bench, replay or self-test");
    opts.action = args.front();
    const auto action = opts.action;
    if (action == "devices" || action == "self-test") {
        if (args.size() != 1)
            throw std::invalid_argument("unexpected argument");
        return opts;
    }
    opts.stress = action == "stress";
    if (action != "check" && action != "bench" && action != "stress" && action != "replay" && action != "validate")
        throw std::invalid_argument("unknown command");
    for (std::size_t i = 1; i < args.size(); i += 2) {
        if (i + 1 == args.size())
            throw std::invalid_argument("missing value");
        const std::string_view key = args[i], value = args[i + 1];
        if (key == "--workload") {
            const auto it = std::ranges::find(names, value);
            if (it == names.end())
                throw std::invalid_argument("unknown workload");
            opts.workload = static_cast<Index>(it - names.begin());
        } else if (key == "--seed")
            opts.seed = number<Word>(value, 0, std::numeric_limits<Word>::max());
        else if (key == "--id" && action == "replay")
            opts.id = number<Index>(value, 0, max_cases - 1);
        else if (action == "replay")
            throw std::invalid_argument("unknown replay option");
        else if (key == "--profile" && value == "stress")
            opts.stress = true;
        else if (key == "--device")
            opts.device = number<Index>(value, 0, 255);
        else if (key == "--batch")
            opts.batch = number<Index>(value, 1, 1u << 20);
        else if (key == "--memory-mib")
            opts.memory = number<Word>(value, 1, 1024) << 20;
        else if (key == "--cases")
            opts.count = number<Index>(value, 1, max_cases);
        else
            throw std::invalid_argument("unknown option");
    }
    if (opts.stress && opts.count)
        throw std::invalid_argument("stress and --cases are mutually exclusive");
    return opts;
}

struct Counts {
    Word planned{}, generated{}, dispatched{}, completed{}, failed{}, unsupported{};
    bool good() const {
        return planned && generated == planned && dispatched == planned && completed == planned && !failed &&
               !unsupported;
    }
    void report() const {
        std::cout << " planned=" << planned << " generated=" << generated << " dispatched=" << dispatched
                  << " completed=" << completed << " failed=" << failed << " unsupported=" << unsupported
                  << " incomplete=" << planned - completed - unsupported;
    }
};

void print_case(Kind kind, Index id, Word seed, const Result* result = nullptr) {
    const Input input = generate(kind, id, seed);
    std::cerr << "cppl_gpu_tests replay --workload " << names.at(static_cast<Index>(kind)) << " --id " << id
              << " --seed " << seed << "\ninput";
    for (auto v : input)
        std::cerr << ' ' << std::hex << v;
    std::cerr << "\noracle";
    for (auto v : oracle(kind, input))
        std::cerr << ' ' << v;
    std::cerr << "\ncpu-kernel";
    for (auto v : kernel_reference(kind, input))
        std::cerr << ' ' << v;
    std::cerr << "\ncpu-model";
    for (auto v : model(kind, input))
        std::cerr << ' ' << v;
    if (result) {
        std::cerr << "\nobserved";
        for (auto v : *result)
            std::cerr << ' ' << v;
    }
    std::cerr << std::dec << '\n';
}

// No value returned by the device is ever used as an index, a width or an
// operand to the oracle. The schedule determines every expected slot.
bool account(Counts& counts, const Record& row, Index id, const Input& input, const Result& expected) {
    const bool present = row.visits == 1 && row.id == id + 1;
    if (present)
        ++counts.completed;
    if (present && row.input == input && row.result == expected)
        return true;
    ++counts.failed;
    return false;
}

void interrupted_run();

void self_test() {
    interrupted_run();
    const Record clean{{1, 2, 3, 4}, {5}, 1, 1};
    for (unsigned defect = 0; defect < 7; ++defect) {
        Counts counts{1, 1, 1};
        auto row = clean;
        if (defect == 1)
            ++row.result[8];
        if (defect == 2)
            row.visits = 0;
        if (defect == 3)
            row.visits = 2;
        if (defect == 4)
            row.id = 2;
        if (defect == 5)
            row.id = 0;
        if (defect == 6)
            ++row.input[2];
        if (account(counts, row, 0, clean.input, clean.result) != (defect == 0) || counts.good() != (defect == 0))
            throw std::logic_error("corruption accepted");
    }
    if (Counts{2, 2, 2, 1}.good() || Counts{2, 2, 1, 2}.good() || Counts{1, 1, 1, 1, 0, 1}.good())
        throw std::logic_error("interrupted or unsupported run accepted");
    for (Index k = 0; k < names.size(); ++k) {
        const auto kind = static_cast<Kind>(k);
        for (Index id = 0; id < 4096; ++id) {
            const auto index = id < 512 ? id : sizes.at(k) - id;
            const auto input = generate(kind, index, 0);
            if (model(kind, input) != oracle(kind, input)) {
                print_case(kind, index, 0);
                throw std::logic_error("CPU model mismatch");
            }
        }
    }
}

template <class F> void parallel(std::size_t n, F work) {
    constexpr std::size_t chunk = 256;
    cppl::testing::for_each_index((n + chunk - 1) / chunk, [n, work](std::size_t block) {
        for (std::size_t i = block * chunk; i < std::min(n, (block + 1) * chunk); ++i)
            work(i);
    });
}

struct Reference {
    Input input;
    Result result;
};
struct Window {
    Params p{};
    std::vector<Record> staging;
    std::span<Record> rows;
    std::vector<Reference> expected;
};
struct Timing {
    double wall{}, execution{}, transfer{}, fill{}, compare{};
};

Timing run(Kind kind, const Options& opts, Index n, Counts& counts, Device* gpu) {
    const auto start = Clock::now();
    const double before = gpu ? gpu->copy_ms : 0;
    double execution = 0, fill = 0, compare = 0;
    std::array<Window, slots> windows;
    const auto collect = [&](Index slot) {
        auto& w = windows.at(slot);
        if (!w.p.count)
            return;
        if (gpu)
            execution += gpu->finish(slot, w.rows);
        const auto read = Clock::now();
        for (Index i = 0; i < w.p.count; ++i) {
            const Index id = w.p.first + i;
            if (!account(counts, w.rows[i], id, w.expected[i].input, w.expected[i].result) && counts.failed == 1) {
                std::cerr << "visits=" << w.rows[i].visits << " tag=" << w.rows[i].id << '\n';
                print_case(kind, id, opts.seed, &w.rows[i].result);
            }
        }
        w.p.count = 0;
        compare += elapsed(read);
    };
    Index slot = 0;
    for (Index first = 0; first < n;) {
        collect(slot);
        auto& w = windows.at(slot);
        const Index count = std::min(opts.batch, n - first);
        w.p = {static_cast<Index>(kind), first, count};
        const auto write = Clock::now();
        auto mapping = gpu ? gpu->mapped(slot) : std::span<Record>{};
        if (mapping.empty()) {
            w.staging.resize(count);
            w.rows = w.staging;
        } else {
            if (mapping.size() < count)
                throw std::logic_error("short device mapping");
            w.rows = mapping.first(count);
        }
        w.expected.resize(count);
        parallel(count, [&w, first, kind, seed = opts.seed](std::size_t i) {
            Record& row = w.rows[i];
            row.input = generate(kind, first + static_cast<Index>(i), seed);
            w.expected[i].input = row.input;
            row.id = row.visits = 0;
            row.result.fill(0xdeadbeefcafef00dULL);
        });
        fill += elapsed(write);
        counts.generated += count;
        if (gpu) {
            gpu->submit(slot, w.p, w.rows);
        } else {
            const auto t = Clock::now();
            parallel(count, [&w, kind, first, actual = opts.action == "validate"](std::size_t i) {
                auto& row = w.rows[i];
                row.result = actual ? kernel_reference(kind, row.input) : model(kind, row.input);
                row.visits = 1;
                row.id = first + static_cast<Index>(i) + 1;
            });
            execution += elapsed(t);
        }
        counts.dispatched += count;
        parallel(count, [&w, kind](std::size_t i) { w.expected[i].result = oracle(kind, w.expected[i].input); });
        first += count;
        slot = (slot + 1) % slots;
    }
    for (Index i = 0; i < slots; ++i)
        collect((slot + i) % slots);
    for (auto& window : windows)
        window = {};
    return {elapsed(start), execution, gpu ? gpu->copy_ms - before : 0, fill, compare};
}

// Exercise the real submission loop with a lost device after both slots
// have been queued. No third batch may be submitted or counted as done.
void interrupted_run() {
    struct Lost {};
    struct Interrupted final : Device {
        Index pending{};
        Word allocated() const override {
            return 0;
        }
        void submit(Index slot, Params, std::span<const Record>) override {
            if (slot != pending++)
                throw std::logic_error("unexpected slot");
        }
        double finish(Index, std::span<Record>) override {
            throw Lost{};
        }
    } device;
    Options opts{};
    opts.batch = 8;
    Counts counts{17};
    try {
        run(Kind::wide, opts, 17, counts, &device);
    } catch (const Lost&) {
        if (device.pending == slots && counts.dispatched == 16 && counts.generated == 16 && !counts.completed &&
            !counts.good())
            return;
    }
    throw std::logic_error("lost device did not interrupt the batch");
}

Index requested(const Options& opts, Index k) {
    if (opts.workload && *opts.workload != k)
        return 0;
    if (opts.count)
        return *opts.count;
    return sizes.at(k) * (opts.stress && k != static_cast<Index>(Kind::ring) ? 32u : 1u);
}

int execute(const Options& opts) {
    if (opts.action == "devices") {
        devices();
        return 0;
    }
    if (std::fegetround() != FE_TONEAREST)
        throw Unsupported("host needs round-to-nearest");
    if (opts.action == "self-test") {
        self_test();
        return 0;
    }
    if (opts.action == "replay") {
        if (!opts.workload || !opts.id)
            throw std::invalid_argument("replay needs --workload and --id");
        const Kind kind = static_cast<Kind>(*opts.workload);
        print_case(kind, *opts.id, opts.seed);
        const auto input = generate(kind, *opts.id, opts.seed);
        return model(kind, input) == oracle(kind, input) && kernel_reference(kind, input) == oracle(kind, input) ? 0
                                                                                                                 : 1;
    }
    const auto start = Clock::now();
    Counts counts;
    for (Index k = 0; k < names.size(); ++k)
        counts.planned += requested(opts, k);
    try {
        const Word host = Word{slots} * opts.batch * (sizeof(Record) + sizeof(Reference));
        if (host + Word{slots} * opts.batch * sizeof(Record) > opts.memory)
            throw Unsupported("batch exceeds memory limit");
        auto gpu = open(opts.device, opts.batch, opts.memory - host);
        const double setup = elapsed(start);
        std::cout << std::fixed << std::setprecision(3) << "supplementary model seed=" << opts.seed
                  << " batch=" << opts.batch << " setup_ms=" << setup << " host_buffer_limit=" << host
                  << " device_bytes=" << gpu->allocated() << '\n';
        double cpu_total = 0, gpu_total = 0;
        for (Index k = 0; k < names.size(); ++k) {
            const Index n = requested(opts, k);
            if (!n)
                continue;
            const Kind kind = static_cast<Kind>(k);
            Timing cpu;
            if (opts.action == "bench" || opts.action == "validate") {
                Counts reference{n};
                cpu = run(kind, opts, n, reference, nullptr);
                if (!reference.good())
                    throw std::runtime_error("parallel CPU comparison failed");
                cpu_total += cpu.wall;
            }
            const Timing timing = run(kind, opts, n, counts, gpu.get());
            gpu_total += timing.wall;
            std::cout << names[k] << " cases=" << n << " gpu_wall_ms=" << timing.wall
                      << " device_ms=" << timing.execution << " mapped_copy_ms=" << timing.transfer
                      << " fill_ms=" << timing.fill << " compare_ms=" << timing.compare
                      << " cases_per_s=" << n * 1000.0 / timing.wall;
            if (opts.action == "validate")
                std::cout << " kernel_check_wall_ms=" << cpu.wall;
            if (opts.action == "bench") {
                std::cout << " cpu_wall_ms=" << cpu.wall << " cpu_model_ms=" << cpu.execution
                          << " wall_speedup=" << cpu.wall / timing.wall;
            }
            std::cout << '\n';
        }
        if (!counts.good())
            throw std::runtime_error("incomplete or incorrect differential results");
        const auto teardown = Clock::now();
        gpu.reset();
        const double cold = setup + gpu_total + elapsed(teardown);
        std::cout << "coverage=matched";
        counts.report();
        std::cout << " gpu_warm_ms=" << gpu_total << " gpu_cold_ms=" << cold << " end_to_end_ms=" << elapsed(start);
        if (opts.action == "bench")
            std::cout << " cpu_ms=" << cpu_total << " warm_speedup=" << cpu_total / gpu_total
                      << " cold_speedup=" << cpu_total / cold;
        std::cout << '\n';
        return 0;
    } catch (const Unsupported&) {
        counts.unsupported = counts.planned - counts.dispatched;
        counts.report();
        std::cout << '\n';
        throw;
    } catch (...) {
        counts.report();
        std::cout << '\n';
        throw;
    }
}
} // namespace
} // namespace gpu

int main(int argc, char** argv) {
    try {
        return gpu::execute(gpu::parse(std::span(argv, static_cast<std::size_t>(argc)).subspan(1)));
    } catch (const std::exception& error) {
        std::cerr << "GPU tests failed: " << error.what() << '\n';
    } catch (...) {
        std::cerr << "GPU tests failed with an unknown exception\n";
    }
    return 1;
}
