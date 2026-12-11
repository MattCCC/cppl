#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <limits>
#include <optional>
#include <string_view>
#include <type_traits>
#include <variant>

namespace cppl::artifact::detail {

// A former the kernel gains is a former this format cannot yet write or read.
// Each count below fails the build until it is serialized in
// evidence_write.cpp, read in evidence_read_formers.cpp and given a corpus seed in
// tests/fuzz/corpus/evidence.
static_assert(std::variant_size_v<decltype(kernel::Type::node)> == 4, "serialize the new type former as evidence");
static_assert(std::variant_size_v<decltype(kernel::Term::node)> == 8, "serialize the new term former as evidence");
static_assert(std::variant_size_v<decltype(kernel::Proposition::node)> == 7,
              "serialize the new proposition former as evidence");
static_assert(std::variant_size_v<decltype(kernel::ProofTerm::node)> == 18,
              "serialize the new proof former as evidence");
static_assert(std::variant_size_v<decltype(kernel::ArithmeticCertificate::node)> == 3,
              "serialize the new certificate former as evidence");

template <typename... Visitors> struct Overloaded : Visitors... {
    using Visitors::operator()...;
};

// The symbol for each primitive. A switch with no default, so a primitive the
// kernel gains has no name until it is given one here.
inline std::string_view primitive_name(kernel::PrimOp op) {
    switch (op) {
        case kernel::PrimOp::AddWrap:
            return "add_wrap";
        case kernel::PrimOp::Equal:
            return "equal";
        case kernel::PrimOp::NotEqual:
            return "not_equal";
        case kernel::PrimOp::Less:
            return "less";
        case kernel::PrimOp::LessEqual:
            return "less_equal";
        case kernel::PrimOp::Greater:
            return "greater";
        case kernel::PrimOp::GreaterEqual:
            return "greater_equal";
        case kernel::PrimOp::Not:
            return "not";
        case kernel::PrimOp::Select:
            return "select";
        case kernel::PrimOp::SubWrap:
            return "sub_wrap";
        case kernel::PrimOp::MulWrap:
            return "mul_wrap";
        case kernel::PrimOp::AddFits:
            return "add_fits";
        case kernel::PrimOp::SubFits:
            return "sub_fits";
        case kernel::PrimOp::MulFits:
            return "mul_fits";
        case kernel::PrimOp::Quotient:
            return "quotient";
        case kernel::PrimOp::Remainder:
            return "remainder";
        case kernel::PrimOp::Convert:
            return "convert";
    }
    return {};
}

// The primitive `name` names, found among every value the enumeration's
// underlying type can hold, so no table can fall out of step with the switch.
inline std::optional<kernel::PrimOp> primitive_named(std::string_view name) {
    using Underlying = std::underlying_type_t<kernel::PrimOp>;
    for (unsigned value = 0; value <= std::numeric_limits<Underlying>::max(); ++value) {
        const auto op = static_cast<kernel::PrimOp>(static_cast<Underlying>(value));
        const std::string_view candidate = primitive_name(op);
        if (!candidate.empty() && candidate == name) {
            return op;
        }
    }
    return std::nullopt;
}

// The symbol for each float primitive (RFC 0030), as for the integer ones.
inline std::string_view float_primitive_name(kernel::FloatOp op) {
    switch (op) {
        case kernel::FloatOp::FAdd:
            return "fadd";
        case kernel::FloatOp::FSub:
            return "fsub";
        case kernel::FloatOp::FMul:
            return "fmul";
        case kernel::FloatOp::FDiv:
            return "fdiv";
        case kernel::FloatOp::FNeg:
            return "fneg";
        case kernel::FloatOp::FEq:
            return "feq";
        case kernel::FloatOp::FLt:
            return "flt";
        case kernel::FloatOp::FLe:
            return "fle";
        case kernel::FloatOp::FUnord:
            return "funord";
        case kernel::FloatOp::IsNan:
            return "is_nan";
        case kernel::FloatOp::IsInf:
            return "is_inf";
        case kernel::FloatOp::IsFinite:
            return "is_finite";
        case kernel::FloatOp::Signbit:
            return "signbit";
        case kernel::FloatOp::FOfInt:
            return "fof_int";
        case kernel::FloatOp::FTrunc:
            return "ftrunc";
        case kernel::FloatOp::FConvert:
            return "fconvert";
    }
    return {};
}

inline std::optional<kernel::FloatOp> float_primitive_named(std::string_view name) {
    using Underlying = std::underlying_type_t<kernel::FloatOp>;
    for (unsigned value = 0; value <= std::numeric_limits<Underlying>::max(); ++value) {
        const auto op = static_cast<kernel::FloatOp>(static_cast<Underlying>(value));
        const std::string_view candidate = float_primitive_name(op);
        if (!candidate.empty() && candidate == name) {
            return op;
        }
    }
    return std::nullopt;
}

inline std::string_view float_format_name(kernel::FloatFormat format) {
    switch (format) {
        case kernel::FloatFormat::Binary32:
            return "binary32";
        case kernel::FloatFormat::Binary64:
            return "binary64";
    }
    return {};
}

inline std::optional<kernel::FloatFormat> float_format_named(std::string_view name) {
    for (const kernel::FloatFormat format : {kernel::FloatFormat::Binary32, kernel::FloatFormat::Binary64}) {
        if (float_format_name(format) == name) {
            return format;
        }
    }
    return std::nullopt;
}

inline std::string_view signedness_name(kernel::Signedness signedness) {
    switch (signedness) {
        case kernel::Signedness::Signed:
            return "s";
        case kernel::Signedness::Unsigned:
            return "u";
    }
    return {};
}

} // namespace cppl::artifact::detail
