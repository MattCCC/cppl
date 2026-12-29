// SPEC: ERASE-019. No type is written: the library's function object deduces S
// from its arguments and keeps the operator it found then.
#include <functional>

struct Base {};
struct S : Base {};
long operator==(const Base&, const Base&);

verified void early(const S& s)
    ensures (sizeof(std::equal_to<>()(s, s)) == sizeof(long))
{}

bool operator==(const S&, const S&);

verified bool f(const S& s)
    ensures (result)
{
    return sizeof(std::equal_to<>()(s, s)) == sizeof(long);
}

int main() {
    return f(S{}) ? 0 : 1;
}
