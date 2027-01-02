#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <expected>
#include <memory>
#include <span>
#include <vector>

namespace cppl::kernel {

namespace detail {
struct ArithmeticNormals;
}

// Producer-only workspace for a sequence of arithmetic questions with fixed
// limits. A checkpoint owns its inputs and stops before negating the goal.
// Changing context or binders starts a new sequence. The checker always
// calls arithmetic_system directly and never consumes this workspace.
class ArithmeticPrefix {
  public:
    explicit ArithmeticPrefix(CoreLimits limits = {});
    ~ArithmeticPrefix();
    ArithmeticPrefix(ArithmeticPrefix&&) noexcept;
    ArithmeticPrefix& operator=(ArithmeticPrefix&&) noexcept;
    ArithmeticPrefix(const ArithmeticPrefix&) = delete;
    ArithmeticPrefix& operator=(const ArithmeticPrefix&) = delete;

    [[nodiscard]] std::expected<ArithmeticSystem, CoreError> system(const Context& context,
                                                                    std::span<const Proposition> facts,
                                                                    const Proposition& goal,
                                                                    std::span<const Type> locals = {});

    void clear() noexcept;

  private:
    struct State;
    CoreLimits limits_;
    std::unique_ptr<State> state_;
    // The sequences left most recently, for a search that returns to them.
    static constexpr std::size_t shelf = 3;
    std::vector<std::unique_ptr<State>> shelved_;
    // The normal forms its translations have asked for.
    std::unique_ptr<detail::ArithmeticNormals> normals_;
};

} // namespace cppl::kernel
