// SPEC: CONSTRUCT-063, COVERAGE-027
// RFC 0022: the refused twin of subset/x063_conversion_function_call.cpp (conversion function call), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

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
    expects (wrapped.value < 200u)
    ensures (result == wrapped.value)
{
    return wrapped;
}

int main() {
    return probe(Wrapped{2u}) == 2u ? 0 : 1;
}
