// SPEC: CONTRACTCOMP-001, CONTRACT-012
// IMPORTS: provider.unit.cpp
// This unit states a stronger contract for `small` than the one that was
// proven.

verified unsigned small(unsigned n)
    ensures (result < 5u);

verified unsigned false_relies_on_a_contract_nobody_proved(unsigned n)
    ensures (result < 5u)
{
    return small(n);
}
