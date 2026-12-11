// SPEC: CONTRACT-009, VERIFIED-031, STDMODEL-016
// The storage a pointer designates has no entry value this implementation
// models. A postcondition holds no capability to read it, so `old(...)` reading
// it is refused, through a dereference, an arrow and a subscript alike, though
// the precondition grants the body both (SPEC.md 11.4, Annex F.4).
struct Cell {
    int value;
};

verified void through_dereference(int* p)
    expects (readable(p) && writable(p))
    ensures (old(*p) >= 0)
{
    *p = 1;
}

verified void through_arrow(Cell* cell)
    expects (readable(cell) && writable(cell))
    ensures (old(cell->value) >= 0)
{
    cell->value = 1;
}

verified void through_subscript(int* p)
    expects (readable(p, 2) && writable(p, 2))
    ensures (old(p[1]) >= 0)
{
    p[1] = 1;
}

int main() {
    int value = 0;
    Cell cell{0};
    int pair[2] = {0, 0};
    through_dereference(&value);
    through_arrow(&cell);
    through_subscript(pair);
    return value + cell.value + pair[1];
}
