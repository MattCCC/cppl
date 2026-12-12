// A function template named `clamp` in a namespace `std` nested in another
// namespace, inside a linkage block: not the standard library's, so not its
// model, and a call to it from a verified body is a call to an unverified
// function; driven by negative/clamped_values.sh.
#include <algorithm>

namespace shadow {
extern "C++" {
namespace std {
template <typename T> const T& clamp(const T& value, const T&, const T&) {
    return value;
}
} // namespace std
}
} // namespace shadow

verified int lookalike(int value)
    ensures (result >= 0 && result <= 9)
{
    return shadow::std::clamp(value, 0, 9);
}

int main() {
    return lookalike(3);
}
