// SPEC: FORALL-001, EXISTS-001, EXISTS-003, REFINE-015, DEP-007.
type Below(unsigned limit) = unsigned where (self < limit);
type Digit = Below<10u> where (self > 0u);
struct Item {
    Digit number;
};
struct Envelope {
    Item item;
    unsigned tag;
};
type First = Item where (self.number == 1u);

law bounds()
    proves (forall (Envelope e) { e.item.number > 0u && e.item.number < 10u });
law divide()
    proves (forall (Envelope e) { e.item.number / e.item.number == 1u });
law first()
    proves (forall (First x) { x.number == 1u });
law project()
    proves (forall (Envelope e) { exists (Item x) { x.number == e.item.number } });
law preserve(First first)
    proves (exists (First x) { x.number == first.number });
law keep_tag()
    proves (forall (Envelope e) { exists (Envelope f) { f.tag == e.tag && f.item.number == e.item.number } });

verified unsigned unwrap()
    ensures (result == 11u)
{
    Envelope e{{4u}, 7u};
    return e.item.number + e.tag;
}

int main() {
    return unwrap() == 11u ? 0 : 1;
}
