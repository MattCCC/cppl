// Twin of memory_safety/trusted_laws.cpp: the same laws, and a trusted law
// admitting a memory proposition, which memory-safe-strict refuses wherever it
// is declared, used or not (SPEC.md MEM-039).

// An ordinary proposition, assumed rather than proven.
trusted law adding_zero(unsigned x)
    proves (x + 0u == x);

// Proven relative to the trusted law it applies.
law adding_zero_holds(unsigned x)
    proves (x + 0u == x)
{
    exact adding_zero(x);
}

// A memory proposition, admitted as an explicit assumption (SPEC.md
// TRUSTED-003).
trusted law device_window(unsigned* registers, unsigned count)
    expects (count <= 64u)
    proves (readable(registers, count));
