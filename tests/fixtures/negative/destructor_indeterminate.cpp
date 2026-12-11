// SPEC: CLASS-005, DEFINEDBEHAVIOR-010, STORAGE-004
// A destructor is handed each member of its object where the object's lifetime
// ends, a read each, so a member left indeterminate until then is read
// undefined even though the destructor states no precondition.
struct Lock {
    unsigned held;

    verified ~Lock()
        ensures (old(held) == old(held))
    {
    }
};

verified unsigned unassigned(unsigned value)
    ensures (result == value)
{
    Lock lock;
    return value;
}

int main() {
    return static_cast<int>(unassigned(0u));
}
