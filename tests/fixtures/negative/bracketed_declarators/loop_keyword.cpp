// `invariant (false) {} ;` is a clause, a body and an empty statement: no
// declaration names a keyword. The invariant fails at the first iteration.
verified unsigned waits(unsigned n)
    ensures (result == 0u)
{
    while (n > 0u)
        invariant (false) {}
    ;
    return n;
}

int main() {
    return static_cast<int>(waits(0u));
}
