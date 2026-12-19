// SPEC: EXISTS-001, EXISTS-004. A whole Item can supply the right
// projections but still fail the predicate on the required witness.
type Below(unsigned limit) = unsigned where (self < limit);
struct Item {
    Below<10u> number;
};
type First = Item where (self.number == 1u);

law fabricated(Item i)
    proves (exists (First e) { e.number == i.number });

int main() {
    return 0;
}
