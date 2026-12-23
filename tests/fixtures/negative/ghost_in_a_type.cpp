// SPEC: GHOST-002
// Runtime code cannot name ghost state in a type either: the declaration it
// refers to leaves the program, and the type could not be formed without it.
verified unsigned one(unsigned x)
    ensures (result == 1u)
{
    ghost unsigned g = x;
    decltype(g) n = 1u;
    return n;
}

int main() {
    return static_cast<int>(one(2u));
}
