// Twin of named_laws.cpp: the law the proof names is false and has no proof, so
// stating it is all there is, and that is evidence of nothing (SPEC.md LAW-002).
inline pure unsigned reading(unsigned x) {
    return x;
}

law reads_seven(unsigned x)
    proves (reading(x) == 7u);

proof seven_here(unsigned y)
    proves (reading(y) == 7u)
{
    exact reads_seven(y);
}

int main() {
    return 0;
}
