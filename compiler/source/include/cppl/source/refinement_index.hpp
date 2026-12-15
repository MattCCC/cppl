#pragma once

#include <cstdint>
#include <string>

namespace cppl::source {

// A resolved non-type template argument in the machine integer fragment.
// This representation covers [-2^63, 2^64-1], without signed overflow or
// target-dependent narrowing. Its equality is equality of integer values;
// the index parameter's declared type is separately checked by the kernel.
class RefinementIndex {
  public:
    constexpr RefinementIndex() noexcept = default;
    // NOLINTNEXTLINE(google-explicit-constructor): an ordinary signed index is a value.
    constexpr RefinementIndex(std::int64_t value) noexcept
        : negative_(value < 0),
          magnitude_(value < 0 ? std::uint64_t{0} - static_cast<std::uint64_t>(value)
                               : static_cast<std::uint64_t>(value)) {}

    static constexpr RefinementIndex from_unsigned(std::uint64_t value) noexcept {
        RefinementIndex result;
        result.magnitude_ = value;
        return result;
    }

    [[nodiscard]] constexpr bool negative() const noexcept {
        return negative_;
    }
    [[nodiscard]] constexpr std::uint64_t magnitude() const noexcept {
        return magnitude_;
    }

    [[nodiscard]] std::string text() const {
        return (negative_ ? "-" : "") + std::to_string(magnitude_);
    }

    friend bool operator==(const RefinementIndex&, const RefinementIndex&) = default;

  private:
    bool negative_ = false;
    std::uint64_t magnitude_ = 0;
};

} // namespace cppl::source
