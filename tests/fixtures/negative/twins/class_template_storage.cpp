// SPEC: CLASS-004, CLASS-015, EDGECASE-033
// The template provides a constructor, which value-initializing the tray runs
// for its member: the value is 7, and is never read as the zero of its type.

template <class T>
struct Cell {
    T value;
    T spare;
    Cell() : value(7), spare(0) {}
};

struct Tray {
    Cell<unsigned> cell;
    unsigned count;
};

verified unsigned fresh_value()
    ensures(result == 0u)
{
    Tray tray{};
    return tray.cell.value;
}

int main() {
    return fresh_value() == 0u ? 0 : 1;
}
