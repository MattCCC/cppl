#pragma once

#include <cstdint>

namespace cppl::kernel::detail {

// Keep this fixed public-builder budget in sync with Linear.max_linear_depth.
// This bounds active recursive calls, not the total number of sibling calls.
class BuilderFuel {
  public:
    static constexpr std::uint32_t max_depth = 4096;
    explicit BuilderFuel(std::uint32_t limit = max_depth) noexcept : remaining_(limit) {}
    BuilderFuel(const BuilderFuel&) = delete;
    BuilderFuel& operator=(const BuilderFuel&) = delete;
    [[nodiscard]] std::uint32_t remaining() const noexcept {
        return remaining_;
    }

    class Scope {
      public:
        explicit Scope(BuilderFuel& fuel) noexcept : fuel_(fuel), entered_(fuel.remaining_ != 0) {
            if (entered_)
                --fuel_.remaining_;
        }
        ~Scope() noexcept {
            if (entered_)
                ++fuel_.remaining_;
        }
        Scope(const Scope&) = delete;
        Scope& operator=(const Scope&) = delete;
        [[nodiscard]] explicit operator bool() const noexcept {
            return entered_;
        }

      private:
        BuilderFuel& fuel_;
        bool entered_;
    };

  private:
    std::uint32_t remaining_;
};

} // namespace cppl::kernel::detail
