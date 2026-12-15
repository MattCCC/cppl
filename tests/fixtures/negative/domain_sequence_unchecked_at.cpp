// A reflexive observation still owes its source-level bounds.
law unchecked(@Seq<int> s)
    proves (at(s, 0) == at(s, 0));
int main() { return 0; }
