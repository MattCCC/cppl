// SPEC: WORD-001, WORD-007
// A Law has no entry state: `old(...)` in it is an ordinary C++ name (SPEC.md
// 11.4), and nothing here declares one.
law unchanged(unsigned x)
    proves (old(x) == x);

int main() {
    return 0;
}
