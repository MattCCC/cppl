// SPEC: CLASS-004, TEMPLATE-001
// An explicit instantiation holds its members as any other specialization does.
// The template declares no constructor, so value-initialized they are zero; a
// specialization written out is a class of its own, whatever its template
// declares.

template <class T>
struct Cell {
    T value;
    T spare;
};
template struct Cell<unsigned>;

template <class T>
struct Started {
    T value;
    Started() : value(7) {}
};

template <>
struct Started<unsigned> {
    unsigned value;
};

struct Tray {
    Cell<unsigned> cell;
    Started<unsigned> start;
};

verified unsigned fresh_value()
    ensures (result == 0u)
{
    Tray tray{};
    return tray.cell.value;
}

verified unsigned fresh_start()
    ensures (result == 0u)
{
    Tray tray{};
    return tray.start.value;
}

int main() {
    return fresh_value() == 0u && fresh_start() == 0u ? 0 : 1;
}
