// Presence of a valid mapped value does not imply a stronger predicate.
type Small = unsigned where (self < 10u);
law bad(@Map<unsigned, Small> m, unsigned k)
    expects (contains(m, k))
    proves (at(m, k) < 4u);
int main() { return 0; }
