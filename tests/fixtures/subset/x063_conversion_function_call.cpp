// SPEC: CONSTRUCT-063, COVERAGE-027
// RFC 0022, the V1 verified subset: a verified body may use this construct, conversion function call,
// and it is modeled. Its refused twin is negative/subset/x063_conversion_function_call.cpp.

struct Wrapped {
    unsigned value;

    verified operator unsigned() const
        expects (value < 100u)
        ensures (result == value)
    {
        return value;
    }
};

verified unsigned probe(Wrapped wrapped)
    expects (wrapped.value < 50u)
    ensures (result == wrapped.value)
{
    return wrapped;
}

int main() {
    return probe(Wrapped{2u}) == 2u ? 0 : 1;
}
