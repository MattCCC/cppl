// SPEC: TEMPLATE-003, DECLCOVER-016, BIND-001, BIND-003
// Two overloads Clang gives one USR, defined in a unit of their own. Each is
// recorded in the unit's verification interface under its own name, bound to
// the symbol it is linked as. `declaration_names_client.cpp` calls both.

verified int sign(int x) __attribute__((enable_if(x > 0, "positive")))
    ensures (result == 1)
{
    return 1;
}

verified int sign(int x) __attribute__((enable_if(x <= 0, "other")))
    ensures (result == 2)
{
    return 2;
}
