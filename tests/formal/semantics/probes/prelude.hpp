#pragma once

#include <cstdint>

// As substitution.hpp declares it, without the terms that header brings.
namespace cppl::kernel {
struct SubstitutionOverflow {};
} // namespace cppl::kernel

// What every semantic probe shares. A probe is one C++ text with two readers:
// the host compiler and the parser of formal/rocq/NativeCxxParser.v. It takes
// and returns one integer type, so neither side needs an encoder of its own.
namespace cppl::kernel::probe {

__extension__ using Wide = __int128;
__extension__ using WideUnsigned = unsigned __int128;

// The events of one run, in order, as the hexadecimal digits after a leading 1.
struct Log {
    Wide events = 1;
};

inline void note(Log& log, std::uint32_t event) {
    log.events = log.events * 16 + static_cast<Wide>(event);
}

inline std::uint32_t tap(Log& log, std::uint32_t event, std::uint32_t value) {
    note(log, event);
    return value;
}

inline std::uint32_t& place(Log& log, std::uint32_t event, std::uint32_t& object) {
    note(log, event);
    return object;
}

// Notes its own destruction.
class Guard {
  public:
    explicit Guard(Log& log, std::uint32_t event) : log_(log), event_(event) {}
    Guard(const Guard&) = delete;
    Guard& operator=(const Guard&) = delete;
    ~Guard() noexcept {
        note(log_, event_);
    }

  private:
    Log& log_;
    std::uint32_t event_;
};

} // namespace cppl::kernel::probe
