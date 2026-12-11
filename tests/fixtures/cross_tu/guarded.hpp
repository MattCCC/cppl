// Contracts another unit compares by meaning (SPEC.md TUBOUND-004, PURE-008),
// proven in `guarded.cpp`. `tripled` states its postcondition through a
// verified pure function whose contract states a precondition, which the
// postcondition owes; `relayed` through one that applies it in its body, so
// its identity must follow the precondition there too.
// `tests/negative/cross_tu.sh` pairs them with a consumer that states the same
// contracts and two that state another.
#pragma once

inline verified pure unsigned scaled(unsigned x)
    expects (x < 1000u)
    ensures (result == 3u * x)
{
    return 3u * x;
}

inline verified pure unsigned wrapped(unsigned x)
    ensures (result == 3u * (x & 63u))
{
    return scaled(x & 63u);
}

verified unsigned tripled(unsigned x)
    expects (x < 100u)
    ensures (result == scaled(x));

verified unsigned relayed(unsigned x)
    ensures (result == wrapped(x));
