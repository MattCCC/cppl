// The kernel's integer operations, called as C++. A type is a width and a
// signedness digit: 2 * width + (1 when unsigned).
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <string>

namespace cppl::kernel::probe {

namespace {

IntType integer_type(Wide code) {
    return IntType{static_cast<std::uint16_t>(code / 2), code % 2 == 0 ? Signedness::Signed : Signedness::Unsigned};
}

} // namespace

Wide kernel_divide(Wide numerator, Wide denominator, Wide) {
    return divide(numerator, denominator);
}

Wide kernel_remainder(Wide numerator, Wide denominator, Wide) {
    return remainder(numerator, denominator);
}

Wide kernel_type_classes(Wide code, Wide, Wide) {
    const IntType type = integer_type(code);
    return static_cast<Wide>(is_machine(type)) * 4 + static_cast<Wide>(is_unbounded(type)) * 2 +
           static_cast<Wide>(is_supported(type));
}

Wide kernel_minimum(Wide code, Wide, Wide) {
    return minimum_value(integer_type(code));
}

Wide kernel_maximum(Wide code, Wide, Wide) {
    return maximum_value(integer_type(code));
}

Wide kernel_representable(Wide code, Wide value, Wide) {
    return static_cast<Wide>(is_representable(integer_type(code), value));
}

Wide kernel_wrap(Wide code, Wide value, Wide) {
    return wrap_into(integer_type(code), value);
}

// The characters of the decimal form, folded so that any difference shows.
Wide kernel_decimal(Wide value, Wide, Wide) {
    const std::string text = describe(value);
    std::uint64_t folded = 14695981039346656037ULL;
    for (std::uint32_t i = 0; i < text.size(); ++i)
        folded = (folded ^ static_cast<std::uint64_t>(text[i])) * 1099511628211ULL;
    return static_cast<Wide>(text.size()) * 4294967296LL * 4294967296LL + static_cast<Wide>(folded);
}

} // namespace cppl::kernel::probe
