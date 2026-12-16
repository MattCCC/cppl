// SPEC: TERMINATION-006, TERMINATION-007, TEMPLATE-001
// A template's measure is owed by every specialization at its own arguments:
// `walk<1u>` descends, and `walk<0u>` calls itself at the measure it was
// entered with.
template <unsigned Step>
verified unsigned walk(unsigned n)
    ensures (result == 0u)
    decreases (n)
{
    if (n <= Step) {
        return 0u;
    }
    return walk<Step>(n - Step);
}

int main() {
    return static_cast<int>(walk<1u>(3u) + walk<0u>(0u));
}
