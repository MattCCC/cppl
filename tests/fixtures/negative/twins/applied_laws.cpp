// SPEC: LAW-003, PROOF-009
// A Law applied inside a proposition states an implication, its precondition
// included: what it concludes of `y` does not follow from applying it to `x`.
pure unsigned identity(unsigned x) {
    return x;
}

law kept(unsigned x)
    expects (x == 0u)
    proves (identity(x) == 0u);

law pair(unsigned x, unsigned y)
    proves (kept(x) && identity(y) == 0u);

int main() {
    return 0;
}
