// semantic_driver JOBS < keys > trace
//
// Runs the compiled probes on the states the reference enumerates and records
// what each did. It reads the key of a state only, tier, probe and arguments:
// a line carrying an expectation is refused, so no result can be the
// reference's own. A run that has undefined behaviour the sanitizers see, or
// that terminates, ends its process; the next state starts a new one.
//
// A trace line is the key and the outcomes, in order: the run as it is and,
// for a sweep, the runs with its first, second, ... allocation refused.
#include "driver.hpp"

#include "allocation.hpp"

#include <algorithm>
#include <array>
#include <cerrno>
#include <charconv>
#include <climits>
#include <csetjmp>
#include <csignal>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <fcntl.h>
#include <iostream>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <system_error>
#include <unistd.h>
#include <unordered_map>
#include <vector>

namespace semantics::native {

namespace {

static_assert(CHAR_MIN == -128 && CHAR_MAX == 127, "The native semantics profile requires signed 8-bit char");

constexpr int undefined_exit = 86;
constexpr int terminated_exit = 87;
constexpr unsigned hang_seconds = 60;
constexpr std::size_t alarm_period = 4096;

struct Key {
    std::string text;
    char tier = 0;
    const Probe* probe = nullptr;
    std::array<Wide, 3> arguments{};
};

struct Run {
    std::uint32_t key = 0;
    std::uint32_t refused = 0;
};

struct Result {
    Wide value = 0;
    std::uint32_t allocations = 0;
    Outcome outcome = Outcome::None;
};

// Memory the workers write and the parent reads.
template <class T> class Shared {
  public:
    explicit Shared(std::size_t count) : bytes_(std::max<std::size_t>(count, 1) * sizeof(T)), count_(count) {
        void* const memory = mmap(nullptr, bytes_, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
        if (memory == MAP_FAILED)
            throw std::system_error(errno, std::generic_category(), "mmap");
        data_ = static_cast<T*>(memory);
    }
    Shared(const Shared&) = delete;
    Shared& operator=(const Shared&) = delete;
    ~Shared() {
        munmap(data_, bytes_);
    }
    [[nodiscard]] std::span<T> items() const {
        return {data_, count_};
    }

  private:
    std::size_t bytes_;
    std::size_t count_;
    T* data_ = nullptr;
};

Wide parse_wide(std::string_view text) {
    const bool negative = text.starts_with('-');
    if (negative)
        text.remove_prefix(1);
    if (text.empty())
        throw std::runtime_error("empty number");
    WideUnsigned value = 0;
    for (const char character : text) {
        if (character < '0' || character > '9')
            throw std::runtime_error("malformed number");
        value = value * 10U + static_cast<WideUnsigned>(character - '0');
    }
    return static_cast<Wide>(negative ? ~value + 1U : value);
}

std::string print_wide(Wide value) {
    auto rest = static_cast<WideUnsigned>(value);
    if (value < 0)
        rest = ~rest + 1U;
    std::string digits;
    do {
        digits.push_back(static_cast<char>('0' + static_cast<int>(rest % 10U)));
        rest /= 10U;
    } while (rest != 0);
    if (value < 0)
        digits.push_back('-');
    std::reverse(digits.begin(), digits.end());
    return digits;
}

std::vector<Key> read_keys(std::istream& in) {
    std::unordered_map<std::string_view, const Probe*> named;
    for (const Probe& probe : probes())
        named.emplace(probe.name, &probe);
    std::vector<Key> keys;
    for (std::string line; std::getline(in, line);) {
        std::array<std::string_view, 5> fields;
        std::string_view rest = line;
        for (std::size_t i = 0; i < fields.size(); ++i) {
            const std::size_t tab = rest.find('\t');
            if ((tab == std::string_view::npos) != (i + 1 == fields.size()))
                throw std::runtime_error("a key has five fields: " + line);
            fields[i] = rest.substr(0, tab);
            rest.remove_prefix(tab == std::string_view::npos ? rest.size() : tab + 1);
        }
        const auto probe = named.find(fields[1]);
        if (probe == named.end())
            throw std::runtime_error("no such probe: " + line);
        if (fields[0].size() != 1 || std::string_view("FHS").find(fields[0][0]) == std::string_view::npos)
            throw std::runtime_error("no such tier: " + line);
        keys.push_back(Key{
            line, fields[0][0], probe->second, {parse_wide(fields[2]), parse_wide(fields[3]), parse_wide(fields[4])}});
    }
    return keys;
}

// NOLINTNEXTLINE(cppcoreguidelines-avoid-non-const-global-variables): reached from a signal handler
sigjmp_buf interrupted;

extern "C" void on_trap(int) {
    siglongjmp(interrupted, 1);
}

extern "C" void on_abort(int) {
    _exit(undefined_exit);
}

// The sanitizer of the arithmetic probes traps instead of ending the process.
void catch_traps() {
    struct sigaction action{};
    action.sa_handler = on_trap;
    action.sa_flags = SA_NODEFER;
    for (const int signal : {SIGILL, SIGTRAP, SIGFPE})
        sigaction(signal, &action, nullptr);
    // A failed library assertion aborts; leave without a core dump.
    action.sa_handler = on_abort;
    sigaction(SIGABRT, &action, nullptr);
}

void run_one(const Key& key, std::uint32_t refused, Result& result) {
    Allocations& state = allocations();
    state = Allocations{true, refused, 0, 0};
    if (sigsetjmp(interrupted, 0) != 0) {
        state.active = false;
        result.outcome = Outcome::Undefined;
        return;
    }
    Outcome outcome = Outcome::Value;
    Wide value = 0;
    try {
        value = key.probe->run(key.arguments[0], key.arguments[1], key.arguments[2]);
    } catch (...) {
        outcome = raised_kind();
    }
    state.active = false;
    result.value = value;
    result.allocations = state.made;
    result.outcome = state.live == 0 ? outcome : Outcome::Leaked;
}

[[noreturn]] void work(const std::vector<Key>& keys, std::span<const Run> runs, std::span<Result> results,
                       std::size_t& position) {
    const int sink = open("/dev/null", O_WRONLY | O_CLOEXEC);
    if (sink >= 0)
        dup2(sink, STDERR_FILENO);
    const rlimit no_core{0, 0};
    setrlimit(RLIMIT_CORE, &no_core);
    std::set_terminate([] { _exit(terminated_exit); });
    catch_traps();
    for (std::size_t done = 0; position < runs.size(); ++position, ++done) {
        if (done % alarm_period == 0)
            alarm(hang_seconds);
        run_one(keys[runs[position].key], runs[position].refused, results[position]);
    }
    _exit(EXIT_SUCCESS);
}

// How a worker that ended before its last state ended.
Outcome ending(int status) {
    if (WIFEXITED(status) && WEXITSTATUS(status) == undefined_exit)
        return Outcome::Undefined;
    if (WIFEXITED(status) && WEXITSTATUS(status) == terminated_exit)
        return Outcome::Terminated;
    if (WIFSIGNALED(status) && WTERMSIG(status) == SIGALRM)
        return Outcome::Hung;
    if (WIFSIGNALED(status) && (WTERMSIG(status) == SIGSEGV || WTERMSIG(status) == SIGBUS))
        return Outcome::Undefined;
    return Outcome::None;
}

std::vector<Result> run_all(const std::vector<Key>& keys, const std::vector<Run>& runs, std::size_t jobs) {
    const Shared<Result> results(runs.size());
    const Shared<std::size_t> positions(jobs);
    struct Shard {
        std::size_t first = 0;
        std::size_t size = 0;
        pid_t worker = 0;
    };
    std::vector<Shard> shards(jobs);
    const auto start = [&](std::size_t index) {
        Shard& shard = shards[index];
        shard.worker = 0;
        if (positions.items()[index] == shard.size)
            return;
        const pid_t child = fork();
        if (child < 0)
            throw std::system_error(errno, std::generic_category(), "fork");
        if (child == 0)
            work(keys, std::span(runs).subspan(shard.first, shard.size),
                 results.items().subspan(shard.first, shard.size), positions.items()[index]);
        shard.worker = child;
    };
    for (std::size_t i = 0; i < jobs; ++i) {
        shards[i].first = runs.size() * i / jobs;
        shards[i].size = runs.size() * (i + 1) / jobs - shards[i].first;
        start(i);
    }
    const auto running = [](const Shard& shard) {
        return shard.worker != 0;
    };
    while (std::any_of(shards.begin(), shards.end(), running)) {
        int status = 0;
        const pid_t child = wait(&status);
        const auto shard = std::find_if(shards.begin(), shards.end(),
                                        [child](const Shard& candidate) { return candidate.worker == child; });
        if (child < 0 || shard == shards.end())
            throw std::runtime_error("lost a worker");
        const auto index = static_cast<std::size_t>(shard - shards.begin());
        std::size_t& position = positions.items()[index];
        if (position < shard->size) {
            const Outcome outcome = ending(status);
            if (outcome == Outcome::None)
                throw std::runtime_error("a worker failed at: " + keys[runs[shard->first + position].key].text);
            results.items()[shard->first + position].outcome = outcome;
            ++position;
        }
        start(index);
    }
    const auto items = results.items();
    return {items.begin(), items.end()};
}

std::string print(const Result& result) {
    switch (result.outcome) {
        case Outcome::Value:
            return "value:" + print_wide(result.value);
        case Outcome::Substitution:
            return "raise:substitution";
        case Outcome::Box:
            return "raise:box";
        case Outcome::Variant:
            return "raise:variant";
        case Outcome::Allocation:
            return "raise:allocation";
        case Outcome::Other:
            return "raise:other";
        case Outcome::Undefined:
            return "undefined";
        case Outcome::Terminated:
            return "terminate";
        case Outcome::Leaked:
            return "leak";
        case Outcome::Hung:
            return "hang";
        case Outcome::None:
            break;
    }
    throw std::runtime_error("a state was not run");
}

int run(std::size_t jobs) {
    const std::vector<Key> keys = read_keys(std::cin);
    std::vector<Run> runs;
    for (std::uint32_t i = 0; i < keys.size(); ++i)
        runs.push_back(Run{i, 0});
    const std::vector<Result> whole = run_all(keys, runs, jobs);
    std::vector<Run> sweeps;
    for (std::uint32_t i = 0; i < keys.size(); ++i)
        for (std::uint32_t k = 1; keys[i].tier == 'S' && k <= whole[i].allocations; ++k)
            sweeps.push_back(Run{i, k});
    const std::vector<Result> refused = run_all(keys, sweeps, jobs);
    std::cout << "# semantic-trace 1\n";
    std::size_t sweep = 0;
    for (std::uint32_t i = 0; i < keys.size(); ++i) {
        std::cout << keys[i].text << '\t' << print(whole[i]);
        for (; sweep < sweeps.size() && sweeps[sweep].key == i; ++sweep)
            std::cout << ';' << print(refused[sweep]);
        std::cout << '\n';
    }
    std::cout.flush();
    return std::cout ? EXIT_SUCCESS : EXIT_FAILURE;
}

} // namespace

} // namespace semantics::native

// NOLINTBEGIN(bugprone-reserved-identifier): the names the sanitizers look up
extern "C" const char* __asan_default_options() {
    return "exitcode=86:symbolize=0:detect_leaks=0:detect_stack_use_after_return=1:handle_abort=0:abort_on_error=0:"
           "print_summary=0";
}
extern "C" const char* __ubsan_default_options() {
    return "exitcode=86:symbolize=0:print_summary=0";
}
// NOLINTEND(bugprone-reserved-identifier)

int main(int argc, char** argv) {
    std::size_t jobs = 0;
    const std::string_view text = argc == 2 ? argv[1] : "";
    const auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), jobs);
    if (error != std::errc{} || end != text.data() + text.size() || jobs == 0 || jobs > 256) {
        std::cerr << "usage: semantic_driver JOBS < keys > trace\n";
        return EXIT_FAILURE;
    }
    try {
        return semantics::native::run(jobs);
    } catch (const std::exception& error_thrown) {
        std::cerr << "semantic_driver: " << error_thrown.what() << '\n';
        return EXIT_FAILURE;
    }
}
