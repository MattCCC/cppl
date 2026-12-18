// SPEC: CONTRACT-011, CONTRACT-012, CONTRACT-016
struct Lifetime {
    unsigned x;
    verified Lifetime()
        invariant (x == 0u) : x(0u) {}
    verified ~Lifetime()
        invariant (x == 0u)
    {}
};

verified unsigned missing_result(unsigned x)
    invariant (x == 0u)
{
    return x;
}

verified void permission(unsigned* p)
    invariant (readable(p))
{}

int main() {}
