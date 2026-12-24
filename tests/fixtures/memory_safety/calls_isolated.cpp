// One function of the unit the resource checker refuses, a chain of callers
// of it, and functions that call nothing it does. The checker's refusal
// uncovers that function, with the checker's rule, and its callers, each
// naming the one it calls; the rest of the unit is checked again without them
// and is covered (SPEC.md MEM-058).
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

void twice(unsigned x) noexcept {
    unsigned* p = new unsigned(x);
    delete p;
    delete p;
}

void caller(unsigned x) noexcept {
    twice(x);
}

void top(unsigned x) noexcept {
    caller(x);
}

unsigned unrelated(unsigned x) {
    unsigned y = x;
    return y;
}

unsigned alone(unsigned x) {
    return unrelated(x);
}
