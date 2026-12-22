// A set that holds objects is refuted by the members of those it holds
// (SPEC.md CEX-001, CXXTYPE-016): each has a positive row, and one is enough.
struct Cell {
    int row;
    int column;
};

law held_row_is_past_one(@Set<Cell> cells, Cell cell)
    expects ((forall (Cell each) { contains(cells, each) ==> each.row >= 1 }) && contains(cells, cell))
    proves (cell.row >= 2);

int main() {
    return 0;
}
