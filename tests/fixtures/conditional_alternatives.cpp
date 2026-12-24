// SPEC: EQ-001, EQ-002, EQ-005, EQ-007, PROOF-002, FORALL-001,
// ARITH-003, VERIFIED-014, ERASE-003.
pure unsigned choose(unsigned a, unsigned b, unsigned c) {
    if (a < b)
        return a;
    return c;
}
pure unsigned when_zero(unsigned x, unsigned y) {
    if (x == 0u)
        return x;
    return y;
}
law right_hidden(unsigned x, unsigned y)
    proves (x == 0u || (when_zero(x, y) == y && x != 0u));
law selected(unsigned x, unsigned y, unsigned z)
    proves (choose(x, y, z) == x || choose(x, y, z) == z);
law selection(unsigned x, unsigned y, unsigned z)
    proves (choose(x, y, z) == x || x >= y);
law pair(unsigned x, unsigned y, unsigned z, unsigned w)
    proves ((choose(x, y, z) == x && choose(x, y, w) == x) || (choose(x, y, z) == z && choose(x, y, w) == w));
law chained(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (choose(x, y, 0u) == a && b == choose(a, y, 0u) && choose(b, y, 0u) == c)
    proves (c < y || c == 0u);
law scoped(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (choose(x, y, 0u) == a && b == choose(a, y, 0u) && choose(b, y, 0u) == c)
    proves (forall (unsigned h) { (c < y && c + h == h + c) || c == 0u });
law both(unsigned x, unsigned y, unsigned z, unsigned w)
    proves ((choose(x, y, z) == x && choose(y, x, w) == w) || (choose(x, y, z) == z && choose(y, x, w) == y) || x == y);
law nested(unsigned x, unsigned y, unsigned z, unsigned w)
    proves (choose(x, y, choose(y, z, w)) == x || choose(x, y, choose(y, z, w)) == y ||
            choose(x, y, choose(y, z, w)) == w);

law rhs(unsigned x, unsigned y, unsigned z)
    proves (x == choose(x, y, z) || z == choose(x, y, z));

law transported(unsigned x, unsigned y, unsigned z)
    proves (forall (unsigned h) { (choose(x,y,z) + h == h + x && x < y) ||
            (choose(x,y,z) + h == h + z && x >= y) });

law opposite_sides(unsigned x, unsigned y, unsigned z)
    proves (forall (unsigned h) { (h == choose(x,y,z) && h != x) || choose(x,y,z) == z || x < y });

law late(unsigned x, unsigned y, unsigned z)
    proves (x == y || ((x < y && choose(x, y, z) == x) || (x >= y && choose(x, y, z) == z)));

law arithmetic(unsigned x, unsigned y, unsigned z, unsigned h)
    proves ((choose(x, y, z) * h + 1u) % 17u == (h * x + 1u) % 17u ||
            (choose(x, y, z) * h + 1u) % 17u == (h * z + 1u) % 17u);

verified unsigned selected_plus(unsigned x, unsigned y, unsigned z, unsigned h)
    ensures ((result == x + h && x < y) || (result == h + z && x >= y))
{
    return choose(x, y, z) + h;
}
int main() {
    return selected_plus(1u, 2u, 3u, 4u) == 5u && selected_plus(2u, 2u, 3u, 4u) == 7u &&
                   selected_plus(3u, 2u, ~0u, 1u) == 0u
               ? 0
               : 1;
}
