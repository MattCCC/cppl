// SPEC: CONTRACTCOMP-012, EXPR-022, EDGECASE-005
struct Foreign {
    unsigned value;

    Foreign& unverified(unsigned n) {
        value += n;
        return *this;
    }

    verified Foreign& redirect(Foreign& other) ensures (true) {
        return other;
    }

    verified Foreign& sometimes(bool early) ensures (true) {
        if (early)
            return spare;
        return *this;
    }

    static Foreign spare;
};

Foreign Foreign::spare{99u};

verified unsigned unknown() ensures (result == 3u) {
    Foreign f{2u};
    return f.unverified(1u).value;
}

verified unsigned different() ensures (result == 3u) {
    Foreign f{3u};
    Foreign g{2u};
    return f.redirect(g).value;
}

verified unsigned early() ensures (result == 0u) {
    Foreign f{0u};
    return f.sometimes(1).value;
}

int main() { return 0; }
