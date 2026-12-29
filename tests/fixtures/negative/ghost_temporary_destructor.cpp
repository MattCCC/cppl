// SPEC: GHOST-001
// A ghost initializer never runs, so neither would the destructor of a
// temporary it makes: one the program provides is an effect it may not have.
struct Guard {
    unsigned value;
    ~Guard() {}
};

verified unsigned observes(unsigned x)
    ensures (result == x)
{
    ghost unsigned g = Guard{x}.value;
    return x;
}

int main() {
    return static_cast<int>(observes(2u));
}
