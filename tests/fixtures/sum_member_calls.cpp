// SPEC: STDMODEL-003. The caller observes the new state of the member.
#include <cstdio>
#include <optional>

struct Meter {
    std::optional<int> value;
    verified void clear()
        ensures (!value.has_value())
    {
        value.reset();
    }
};

verified bool after_clear(int n)
    ensures (!result)
{
    Meter meter{n};
    meter.clear();
    return meter.value.has_value();
}

int main() {
    std::printf("%d\n", after_clear(2));
}
