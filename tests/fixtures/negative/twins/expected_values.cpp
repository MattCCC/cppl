// The refused twin of fixtures/expected_values.cpp: a negative value is claimed
// to be halved as any other is.
#include <expected>

enum class Fault { none, range };

verified std::expected<long, Fault> halved(int value)
    ensures (result.has_value())
{
    if (value < 0) {
        return std::unexpected(Fault::range);
    }
    return value / 2;
}

int main() {
    return halved(8).has_value() ? 0 : 1;
}
