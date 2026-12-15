// A raw key must inhabit the declared refinement, even for contains.
type Small = unsigned where (self < 10u);
law bad(@Set<Small> s) proves (contains(s, 20u) == contains(s, 20u));
int main() { return 0; }
