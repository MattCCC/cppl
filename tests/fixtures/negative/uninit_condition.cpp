// A branch condition reads the local.

verified unsigned chosen(unsigned y)
    ensures (result <= 1u)
{
    bool b;
    if (y > 3u) {
        b = true;
    }
    if (b) {
        return 1u;
    }
    return 0u;
}

int main() {
    return static_cast<int>(chosen(4u)) - 1;
}
