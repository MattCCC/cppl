// Definitions no record is bound to (SPEC.md BIND-001, BIND-005). fallback is
// proven, and defined weakly: another definition may replace it, so it has no
// record. fallback_calls is data, not code, and a record bound to its symbol
// is refused. `tests/negative/link_binding_formats.sh` compiles it for each
// object format.

verified unsigned fallback(unsigned x)
    ensures (result == x);

__attribute__((weak)) unsigned fallback(unsigned x)
{
    return x;
}

unsigned fallback_calls = 0u;
