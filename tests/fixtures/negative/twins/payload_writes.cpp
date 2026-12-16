// The refused twin of fixtures/payload_writes.cpp: a loop that writes a payload
// is claimed to leave it as it was.
#include <optional>

verified int summed(int n)
    expects (0 <= n && n < 100)
    ensures (result == 0)
{
    std::optional<int> total = 0;
    int i = 0;
    while (i < n)
        invariant (i >= 0 && i <= n && total.has_value() && *total >= 0 && *total <= i)
    {
        ++*total;
        i = i + 1;
    }
    return *total;
}

int main() {
    return summed(0);
}
