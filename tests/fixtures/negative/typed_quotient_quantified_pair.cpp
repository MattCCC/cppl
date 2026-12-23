// A quantifier binds ordinary values, and the carrier of `Difference` is a pair (SPEC.md SCHEMA-031,
// SCHEMA-086). Accepted twin: the unit `pointwise` of e2e/typed_quotients.sh, whose quotient has the
// integers as its carrier.

@quotient Difference(@Sigma(@Z n){@Z} x, @Sigma(@Z n){@Z} y) = fst(x) + snd(y) == fst(y) + snd(x);

law among(Difference a) proves (exists(Difference b){a == b});

int main() {
    return 0;
}
