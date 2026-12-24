// Functions are equal in `Start` when they agree at zero, so the value at another argument tells equal ones
// apart, and a Law does not call a value of the quotient (SPEC.md SCHEMA-086). Accepted twins: `called` over
// the carrier and the lift `first` of `tests/fixtures/typed_quotient_observations.cpp`.

@quotient Start(@Fn<@N, @Z> f, @Fn<@N, @Z> g) = f(@N(0)) == g(@N(0));

law called(Start f, @N n, @Z z)
    expects (h : f(n) == z)
    proves (z == f(n));

int main() {
    return 0;
}
