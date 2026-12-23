// GRAMMAR.md 3.1, `concrete-unit`: a unit is made of Laws, and a block declares none
// (GRAMMAR.md 36). Accepted with the Law before `main`.
int main() {
    law local(@Z a) proves (a == a);
    return 0;
}
