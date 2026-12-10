// A body none of whose paths returns normally, and that evaluates nothing
// owing an obligation of its own, claims its contract with nothing proven.

verified int failing(int x)
    ensures (result == 0)
{
    throw x;
}

int main() {
    return 0;
}
