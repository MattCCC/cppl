// A record returned from inside an unsafe block is unknown member by member,
// and nothing would owe a refinement of the record type it claims to satisfy
// (SPEC.md UNSAFE-005, REFINEOBL-002): it is refused rather than formed.
unsafe unsigned sample();

struct Pair {
    unsigned a;
    unsigned b;
};

type Ordered = Pair where (self.a <= self.b);

verified Ordered paired(unsigned x)
    ensures (result.a <= result.b)
{
    unsafe {
        if (sample() == 0u) {
            return Pair{x, x};
        }
    }
    return Pair{x, x};
}

int main() {
    return 0;
}
