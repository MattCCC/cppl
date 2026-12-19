#pragma once

#include <cstdint>
#include <string>
#include <vector>

namespace cppl::source {

// DEP-006. Keep the typed operations Clang resolved in a proof-only
// collection component. Every leaf retains its absolute source binder
// position or its literal. The slot names the enclosing index argument.
// Operation numbers are also checked in CompilationTypedCodec.v.
enum class IndexOperation : std::uint8_t {
    Parameter,
    Literal,
    Convert,
    Cast,
    Minus,
    Negate,
    Select,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor
};

struct BoundIndex {
    std::uint32_t slot;
    std::uint32_t parameter;
    std::uint16_t width;
    bool is_signed;
    bool boolean;
    IndexOperation operation = IndexOperation::Parameter;
    std::int64_t literal = 0;
    std::vector<BoundIndex> operands = {};

    friend bool operator==(const BoundIndex&, const BoundIndex&) = default;
};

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
