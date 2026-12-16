// What the language runs that no local declaration names: temporaries,
// members, elements, and user-provided copies and moves.
#include "prelude.hpp"

#include <cstdint>
#include <utility>
#include <vector>

namespace cppl::kernel::probe {

namespace {

// Event value * 4 + kind: copied 0, moved 1, destroyed 2.
class Tracked {
  public:
    Tracked(Log& log, std::uint32_t value) : log_(log), value_(value) {}
    Tracked(const Tracked& other) : log_(other.log_), value_(other.value_) {
        note(log_, value_ * 4U);
    }
    Tracked(Tracked&& other) noexcept : log_(other.log_), value_(other.value_) {
        note(log_, value_ * 4U + 1U);
        other.value_ = 0;
    }
    Tracked& operator=(const Tracked&) = delete;
    Tracked& operator=(Tracked&&) = delete;
    ~Tracked() noexcept {
        note(log_, value_ * 4U + 2U);
    }
    [[nodiscard]] std::uint32_t value() const {
        return value_;
    }

  private:
    Log& log_;
    std::uint32_t value_;
};

struct Holder {
    Tracked first;
    Tracked second;
};

std::uint32_t consume(Tracked tracked) {
    return tracked.value();
}

} // namespace

Wide temporary_lifetime(Wide, Wide, Wide) {
    Log log;
    const std::uint32_t value = Tracked(log, 1).value();
    note(log, 15);
    return log.events * 16 + static_cast<Wide>(value);
}

Wide member_destruction(Wide, Wide, Wide) {
    Log log;
    {
        const Holder holder{Tracked(log, 1), Tracked(log, 2)};
        note(log, 15);
    }
    return log.events;
}

Wide copied_and_moved(Wide a, Wide, Wide) {
    Log log;
    {
        Tracked original(log, 1);
        const std::uint32_t value = a == 0 ? consume(original) : consume(std::move(original));
        note(log, value);
        note(log, original.value());
    }
    return log.events;
}

Wide elided_return(Wide, Wide, Wide) {
    Log log;
    {
        const auto make = [&]() -> Tracked {
            return Tracked(log, 1);
        };
        const Tracked made = make();
        note(log, 15);
    }
    return log.events;
}

Wide element_destruction(Wide a, Wide, Wide) {
    Log log;
    {
        std::vector<Tracked> items;
        items.reserve(2);
        items.emplace_back(log, 1U);
        items.emplace_back(log, 2U);
        if (a != 0)
            items.pop_back();
        note(log, 15);
    }
    return log.events;
}

} // namespace cppl::kernel::probe
