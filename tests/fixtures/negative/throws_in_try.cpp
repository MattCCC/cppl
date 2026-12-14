// The handler runs where the exception its `try` block throws is caught, so
// what it returns owes the postcondition (SPEC.md Annex K.3).

verified int checked(int x)
    ensures (result >= 0)
{
    try {
        if (x < 0)
            throw 1;
    } catch (int) {
        return -1;
    }
    return x;
}

int main() {
    return 0;
}
