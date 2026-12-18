// SPEC: CLASS-004, EDGECASE-033
// An object of a class template's specialization holds its members as any other
// object does: value-initialized, each starts at zero, because the template
// declares no constructor of its own.

template <class T> struct Cell {
    T value;
    T spare;
};

struct Tray {
    Cell<unsigned> cell;
    unsigned count;
};

verified unsigned fresh_value()
    ensures (result == 0u)
{
    Tray tray{};
    return tray.cell.value;
}

verified unsigned fresh_spare()
    ensures (result == 5u)
{
    Tray tray{};
    tray.cell.spare = 5u;
    return tray.cell.spare;
}

int main() {
    return fresh_value() == 0u && fresh_spare() == 5u ? 0 : 1;
}
