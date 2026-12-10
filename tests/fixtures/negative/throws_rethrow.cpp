// `throw;` outside a handler terminates the program, and handlers are not
// modeled (SPEC.md 33).

verified int rethrown(int x)
    ensures (result == x)
{
    if (x < 0)
        throw;
    return x;
}

int main() {
    return 0;
}
