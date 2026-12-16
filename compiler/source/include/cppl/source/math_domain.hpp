#pragma once

#include <cstdint>
#include <string_view>

namespace cppl::source {

enum class MathDomain : std::uint8_t { None, Sequence, Set, Map, Lookup };
inline constexpr std::string_view kMathSequence = "cppl:math:seq:";
inline constexpr std::string_view kMathSet = "cppl:math:set:";
inline constexpr std::string_view kMathMap = "cppl:math:map:";
inline constexpr std::string_view kMathLookup = "cppl:math:lookup";
// The witness that a set or a map is finite: a sequence of its keys.
inline constexpr std::string_view kMathFiniteSupport = "cppl:math:finite-support";

[[nodiscard]] constexpr MathDomain math_domain(std::string_view identity) noexcept {
    if (identity.starts_with(kMathSequence))
        return MathDomain::Sequence;
    if (identity.starts_with(kMathSet))
        return MathDomain::Set;
    if (identity.starts_with(kMathMap))
        return MathDomain::Map;
    if (identity == kMathLookup)
        return MathDomain::Lookup;
    return MathDomain::None;
}

[[nodiscard]] constexpr bool is_math_collection(std::string_view identity) noexcept {
    const auto kind = math_domain(identity);
    return kind == MathDomain::Sequence || kind == MathDomain::Set || kind == MathDomain::Map;
}

} // namespace cppl::source
