// Trusted laws in a unit whose declarations run nothing (RFC 0031 MSP-027,
// MSP-044; SPEC.md MEM-039). A law is erased, so nothing here is in the
// runtime domain: each trusted law is a declared dependency that no
// runtime-bearing definition rests on, and the claim stays Checked under
// either policy. Its twin, negative/twins/memory_safety_trusted_laws.cpp,
// also admits a memory proposition, which memory-safe-strict refuses wherever
// it is declared.

// An ordinary proposition, assumed rather than proven.
trusted law adding_zero(unsigned x)
    proves (x + 0u == x);

// Proven relative to the trusted law it applies.
law adding_zero_holds(unsigned x)
    proves (x + 0u == x)
{
    exact adding_zero(x);
}
