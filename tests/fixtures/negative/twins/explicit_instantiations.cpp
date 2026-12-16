// SPEC: CLASS-004, CLASS-015, TEMPLATE-001
// The template provides a constructor, which value-initializing an object of an
// explicitly instantiated specialization runs: the value is 7, and is never
// read as the zero of its type.

template <class T>
struct Cell {
    T value;
    Cell() : value(7) {}
};
template struct Cell<unsigned>;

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

int main() {
    return fresh_value() == 0u ? 0 : 1;
}
