// `y < 5u` does not exclude `y == 0`, where nothing assigned the local.

verified unsigned guarded(unsigned y)
    ensures (result <= 1u)
{
    unsigned x;
    if (y > 0u) {
        x = 1u;
    }
    return (y < 5u && x == 1u) ? 1u : 0u;
}

int main() {
    return static_cast<int>(guarded(1u)) - 1;
}
