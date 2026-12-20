// SPEC: MEM-004, MEM-006, CONTRACT-012
struct Lock {
    unsigned held;
    verified ~Lock()
        expects (held == 0u)
    {}
};

verified unsigned leave_held(bool take)
    ensures (result == 0u)
{
    Lock lock{0u};
    Lock& alias = static_cast<Lock&>(lock);
    if (take) {
        alias.held = 1u;
        return 0u;
    }
    return 0u;
}

int main() {
    return 0;
}
