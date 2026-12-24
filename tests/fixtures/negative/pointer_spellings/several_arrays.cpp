// `p[0][2]` and `(*p)[2]` are one element, so every contract is false. A pointer
// to arrays is told from a pointer to elements however its type is spelled:
// by an alias, an alias template, a template parameter or `decltype`.
struct Cell {
    unsigned value;
};

using Rows = Cell (*)[4];
using Row = Cell[4];

template <class T>
using Pointer = T*;

verified unsigned written_out(Cell (*p)[4])
    expects (readable(p) && writable(p))
    ensures (result == 1u)
{
    p[0][2].value = 1u;
    (*p)[2].value = 5u;
    return p[0][2].value;
}

verified unsigned by_alias(Rows p)
    expects (readable(p) && writable(p))
    ensures (result == 1u)
{
    p[0][2].value = 1u;
    (*p)[2].value = 5u;
    return p[0][2].value;
}

verified unsigned by_alias_template(Pointer<Row> p)
    expects (readable(p) && writable(p))
    ensures (result == 1u)
{
    p[0][2].value = 1u;
    (*p)[2].value = 5u;
    return p[0][2].value;
}

template <class P>
verified unsigned by_parameter(P p)
    expects (readable(p) && writable(p))
    ensures (result == 1u)
{
    p[0][2].value = 1u;
    (*p)[2].value = 5u;
    return p[0][2].value;
}

template unsigned by_parameter<Cell (*)[4]>(Cell (*)[4]);

verified unsigned by_decltype(decltype(static_cast<Cell (*)[4]>(nullptr)) p)
    expects (readable(p) && writable(p))
    ensures (result == 1u)
{
    p[0][2].value = 1u;
    (*p)[2].value = 5u;
    return p[0][2].value;
}

int main() {
    Row rows[2]{};
    return by_alias(rows) == 1u ? 0 : 1;
}
