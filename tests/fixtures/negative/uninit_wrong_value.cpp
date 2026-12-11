// Both branches assign, but not the values the contract states: the read
// sees what the path wrote, so the claim is checked against it.

verified unsigned both_branches(unsigned y)
    ensures (result == (y > 10u ? 1u : 2u))
{
    unsigned x;
    if (y > 10u) {
        x = 1u;
    } else {
        x = 3u;
    }
    return x;
}

int main() {
    return static_cast<int>(both_branches(11u)) - 1;
}
