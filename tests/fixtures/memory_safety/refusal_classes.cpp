// RFC 0031 section 10. A function whose body the profile does not model, and
// one it models whose check does not establish its memory safety, are refused
// with different notes, the second naming the rule of the resource calculus;
// neither note says the function is unsafe (SPEC.md MEM-037). A caller of the
// second is refused as the function it calls is. The verdicts are those of
// any refusal: no object is written.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned unmodeled(unsigned x)
{
    double scaled = x;
    return x;
}

void deleted_twice(unsigned x) noexcept
{
    unsigned* p = new unsigned(x);
    delete p;
    delete p;
}

void calls_deleted(unsigned x) noexcept
{
    deleted_twice(x);
}
