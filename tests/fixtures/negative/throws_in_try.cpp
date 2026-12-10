// Handlers are not modeled, so a try block in a verified body is refused
// (SPEC.md Annex K.3).

verified int checked(int x)
    ensures (result >= 0)
{
    try {
        if (x < 0)
            throw 1;
    } catch (int) {
        return 0;
    }
    return x;
}

int main() {
    return 0;
}
