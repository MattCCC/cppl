// SPEC: ARITH-006, EDGECASE-043
// The twin of constant_indices.cpp: a subscript whose constant overflows, which
// Clang folds to 0, read by a function whose claim would hold of the element that
// selects.

const int kSlot = 2147483647 + 2 + 2147483647;

verified int slot()
    ensures (result == 1)
{
    int cells[2] = {1, 2};
    return cells[kSlot];
}

int main() {
    return slot() == 1 ? 0 : 1;
}
