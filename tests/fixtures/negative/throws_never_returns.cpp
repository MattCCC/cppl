// A body none of whose paths returns normally claims its contract with nothing
// proven of it, even when the thrown value owes an obligation of its own.

verified int failing(int x)
    expects (x < 1000)
    ensures (result == 0)
{
    throw x + 1;
}

int main() {
    return 0;
}
