// SPEC: EXPR-022, CONSTRUCT-058, CONTRACTCOMP-012
struct Step {
    unsigned value;

    verified unsigned operator++(int n)
        expects (n == 0)
        ensures (result == old(value) && value == old(value) + 1u)
    {
        unsigned before = value;
        ++value;
        return before;
    }

    verified unsigned operator--(int n)
        expects (n != 0)
        ensures (true)
    {
        return value;
    }
};

verified unsigned wrong_result() ensures (result == 5u) {
    Step s{4u};
    return s++;
}

verified unsigned stale_result() ensures (result == 4u) {
    Step s{4u};
    s++;
    return s.value;
}

verified unsigned missing_zero() ensures (true) {
    Step s{4u};
    return s.operator++(1);
}

verified unsigned missing_nonzero() ensures (true) {
    Step s{4u};
    return s--;
}

int main() { return 0; }
