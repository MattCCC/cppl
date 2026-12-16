// SPEC: ABI-001, ABI-003, DEP-006, ERASE-003
namespace ledger {
unsigned select_index(unsigned n, unsigned i);
}

type Position(unsigned n) = unsigned where (self < n);
type Span(unsigned lo, unsigned hi) = unsigned where (lo <= self && self < hi);

verified auto select_lower(unsigned const n, Position<n> const i, Span<i, n> const j) -> Position<n> {
    return j;
}

int main() {
    const auto select = &select_lower;
    return ledger::select_index(8u, select(8u, 0u, 7u)) == 7u ? 0 : 1;
}
