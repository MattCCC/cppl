// `throw;` outside a handler rethrows what a caller's handler is handling, or
// terminates the program, which is not modeled (SPEC.md 33, Annex K.3).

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
