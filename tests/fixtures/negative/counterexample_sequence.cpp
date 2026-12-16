// A sequence is refuted by its size and what it holds (SPEC.md CEX-001,
// CXXTYPE-016): nothing makes its first element positive.
law first_is_positive(@Seq<int> s)
    expects (size(s) > 0)
    proves (at(s, 0) > 0);

int main() {
    return 0;
}
