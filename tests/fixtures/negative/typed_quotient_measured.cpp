// The type that a quantifier binds names no value of a quotient, here by a call of one (SPEC.md SCHEMA-086).
// Accepted twin: `measured` over the carrier in `tests/fixtures/typed_quotient_observations.cpp`.

@quotient Start(@Fn<@N, @N> f, @Fn<@N, @N> g) = f(@N(0)) == g(@N(0));

law measured(Start f, @Fn<@N, @Prop> P)
    expects (h : forall(@Fin<f(@N(1))> i){P(value(i))})
    proves (forall(@Fin<f(@N(1))> i){P(value(i))});

int main() {
    return 0;
}
