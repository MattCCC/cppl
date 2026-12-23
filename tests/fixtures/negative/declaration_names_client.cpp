// SPEC: TEMPLATE-003, DECLCOVER-016, BIND-001, BIND-003
// A unit that declares one of the two overloads
// `fixtures/declaration_names_provider.cpp` defines, with the contract of the
// other. Clang gives both one USR, and this unit sees one declaration under
// it, so the record it finds by that USR is the other overload's. The call is
// linked to the overload that returns 2, and `negative/declaration_names.sh`
// refuses it by the symbol the record is bound to.

verified int sign(int x) __attribute__((enable_if(x <= 0, "other")))
    ensures (result == 1);

verified int other()
    ensures (result == 1)
{
    return sign(-3);
}

int main() {
    return other();
}
