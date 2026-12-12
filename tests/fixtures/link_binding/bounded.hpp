// The contracts `bounded.cpp` proves. Its verification interface binds each
// record to the object the unit compiles to, by digest, and to the native
// symbol defining the function there; a link cppl drives relies on a record
// only where it links that object and the object defines that symbol (SPEC.md
// BIND-001, BIND-004, BIND-005). `tests/e2e/link_binding.sh` links them, and
// `tests/negative/link_binding.sh` links every nearest wrong thing.
#pragma once

verified unsigned bounded_add(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result < 200u);

verified unsigned halve(unsigned x)
    ensures (result <= x);

// Inline: every unit that uses it defines a copy, and verifies it there, and
// the link keeps any one, so no record of it is written (SPEC.md BIND-001).
inline verified unsigned capped(unsigned x)
    ensures (result <= 100u)
{
    if (x > 100u) {
        return 100u;
    }
    return x;
}

// Proven through capped, which bounded.cpp defines as every user of it does.
verified unsigned capped_sum(unsigned x, unsigned y)
    ensures (result <= 200u);
