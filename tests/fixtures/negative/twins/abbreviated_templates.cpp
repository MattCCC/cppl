// SPEC: TEMPLATE-001, TEMPLATE-003
// The contract of a function whose parameter is declared `auto` holds at one
// type the unit calls it with and not at another, so the unit is refused: what
// is proven of one specialization says nothing of the other.

verified bool counts_up(auto x)
    ensures (result)
{
    return x >= 0;
}

int main() {
    return counts_up(3u) && !counts_up(-3) ? 0 : 1;
}
