// Refused twin of fixtures/member_specifiers.cpp (tests/negative/refused_twins.sh):
// the same program, except that through_objects calls twice through the member
// of its holder where the fixture calls thrice.
//
// Ordinary declaration specifiers written after `verified` (SPEC.md WORD-015,
// GRAMMAR.md 6, 7, CLASS-012).
//
// `verified` and `pure` are C++L's modifiers; `static`, `inline`, `constexpr`
// and the other decl-specifiers C++ has are the declaration's own, wherever
// among the return type they are written, and do not decide whether `verified`
// is a specifier. Each is kept on the declaration as written and is no part of
// the type of `result`. A static member function is a function: it is verified
// against its contract and called with its own arguments, whether its class
// names it or an object does, and an object C++ evaluates and discards here is
// one whose evaluation does nothing. Nothing here changes the program: the
// functions erase to themselves, specifier for specifier.
//
// The refusals, each with its exact diagnostic, are in
// negative/member_forms.sh.
#include <cstdio>

// SPEC: WORD-015, CLASS-012
struct Scale {
    unsigned factor;

    // `static` after `verified`, before the return type, after it and after
    // a cv-qualifier of it.
    verified static unsigned twice(unsigned x)
        expects (x < 1000u)
        ensures (result == x + x)
    {
        return x + x;
    }

    verified unsigned static thrice(unsigned x)
        expects (x < 1000u)
        ensures (result == x + x + x)
    {
        return x + x + x;
    }

    verified const static unsigned same(unsigned x)
        ensures (result == x)
    {
        return x;
    }

    // `pure` follows `verified` directly; `static` may follow both.
    verified pure static unsigned sum(unsigned a, unsigned b)
        expects (a < 1000u && b < 1000u)
        ensures (result == a + b)
    {
        return a + b;
    }

    // A trailing return type states the type of `result`, after the
    // qualifiers where there are some, and after `static` as well.
    verified auto get() const -> unsigned
        ensures (result == factor)
    {
        return factor;
    }

    verified static auto plus_two(unsigned x) -> unsigned
        expects (x < 1000u)
        ensures (result == x + 2u)
    {
        return x + 2u;
    }

    // A static member named through the implicit object and through `this`.
    verified unsigned doubled() const
        expects (factor < 1000u)
        ensures (result == factor + factor + factor + factor + factor)
    {
        return this->twice(factor) + thrice(factor);
    }
};

struct Holder {
    unsigned tag;
    Scale scale;
};

// SPEC: WORD-015
verified inline unsigned quadruple(unsigned x)
    expects (x < 100u)
    ensures (result == 4u * x)
{
    return Scale::twice(Scale::twice(x));
}

verified constexpr unsigned plus_one(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return x + 1u;
}

verified static void clear(unsigned& out)
    ensures (out == 0u)
{
    out = 0u;
}

// SPEC: CLASS-012
// A static member named through a parameter and through a member of one: the
// object is read by nothing, and the call is the call its class names.
verified unsigned through_objects(Scale s, const Holder& h, unsigned x)
    expects (x < 100u)
    ensures (result == x + x + x + x + x + x)
{
    return s.twice(x) + h.scale.twice(x) + s.same(x) + s.same(x) - s.same(x);
}

verified unsigned summed(unsigned a)
    expects (a < 100u)
    ensures (result == a + a)
{
    return Scale::sum(a, a);
}

int main() {
    unsigned cleared = 9u;
    clear(cleared);
    const Scale scale{4u};
    const Holder holder{1u, {7u}};
    std::printf("%u %u %u %u %u %u %u %u\n", quadruple(3u), plus_one(4u), Scale::same(5u), scale.doubled(),
                through_objects(scale, holder, 2u), summed(6u), cleared, Scale::thrice(1u));
    std::printf("%u %u\n", scale.get(), Scale::plus_two(5u));
    return 0;
}
