// SPEC: REFINE-003, REFINE-015, DEP-007. A true postcondition never
// discharges the separate membership of the returned record.
struct Item {
    unsigned value;
};
type Within(unsigned n) = Item where (self.value < n);
verified Within<4u> bad() ensures (true) {
    Item i{99u};
    return i;
}
int main() {
    return 0;
}
