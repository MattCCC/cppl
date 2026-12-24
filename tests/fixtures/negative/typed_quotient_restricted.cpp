// An equality at a quotient is its relation, which no type states: the subtype would hold where the
// representatives are equal, and the Law would say more than it proves (SPEC.md SCHEMA-086). Accepted twin:
// `restricted` over the carrier in `tests/fixtures/typed_quotient_observations.cpp`.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);

law restricted(Length a, Length b, @Subtype(@N n){a == b} x)
    proves (a == b);

int main() {
    return 0;
}
