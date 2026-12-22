// The accepted halves of claims under premises about every object of a class,
// and about a set that holds objects: each is one step from a program
// tests/negative/counterexamples.sh refuses (SPEC.md CEX-001).

struct Limits {
    unsigned int low;
    unsigned int high;
};

struct Cell {
    int row;
    int column;
};

law every_low_is_below(Limits one, unsigned int bound)
    proves ((forall (Limits l) { l.low < 10u ==> l.low < bound }) ==> (one.low < 10u ==> one.low < bound))
{
    assume every : forall (Limits l) { l.low < 10u ==> l.low < bound };
    assume low : one.low < 10u;
    apply every(one);
    exact low;
}

law held_row_is_positive(@Set<Cell> cells, Cell cell)
    proves ((forall (Cell each) { contains(cells, each) ==> each.row >= 1 }) ==> (contains(cells, cell) ==> cell.row >= 1))
{
    assume every : forall (Cell each) { contains(cells, each) ==> each.row >= 1 };
    assume held : contains(cells, cell);
    apply every(cell);
    exact held;
}

int main() {
    return 0;
}
