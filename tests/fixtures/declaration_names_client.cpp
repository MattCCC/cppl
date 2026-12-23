// SPEC: TEMPLATE-003, DECLCOVER-016, BIND-001, BIND-003
// The unit that calls the two overloads `declaration_names_provider.cpp`
// defines. Each call is proven by the contract recorded for the overload it
// is linked to. `negative/declaration_names_client.cpp` declares one of them
// with the contract of the other.

#include <cstdio>

verified int sign(int x) __attribute__((enable_if(x > 0, "positive")))
    ensures (result == 1);

verified int sign(int x) __attribute__((enable_if(x <= 0, "other")))
    ensures (result == 2);

verified int both()
    ensures (result == 3)
{
    int positive = sign(3);
    return positive + sign(-3);
}

int main() {
    std::printf("%d\n", both());
}
