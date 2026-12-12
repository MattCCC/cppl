// A unit whose every declaration runs nothing when the program runs: the
// standard headers it includes, declarations, templates no one instantiates,
// constants, and variables initialized in the program image. Under either
// memory safety profile its domain holds no runtime-bearing definition, so its
// claim is Checked memory safety, modular and open (RFC 0031 MSP-041).
#include <algorithm>
#include <array>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

int scale(int value);
extern int shared_total;

struct Reading {
    int value;
    Reading() = default;
    Reading(const Reading&) = delete;
};

struct Window {
    int low;
    int high;
};

enum class Mode { Idle, Busy };

template <class T> T twice(T value) {
    return value + value;
}

template <class T> struct Holder {
    T held;
    T get() const {
        return held;
    }
};

namespace config {
constexpr int limit = 4;
constexpr Window wide{0, 100};
constexpr std::array<int, 3> steps{1, 2, 3};
} // namespace config

int zeroed;
static int counted = 7;
const char* const greeting = "hello";
constexpr const int* no_cell = nullptr;
thread_local long per_thread;
Window narrow;

static_assert(config::limit == 4, "a constant");
using Readings = std::vector<Reading>;

#if __cplusplus >= 202002L
consteval int squared(int value) {
    return value * value;
}
constinit int nine = squared(3);
#endif
