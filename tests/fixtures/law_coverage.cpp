// Law coverage (`cppl check --cppl-coverage`, docs/DEVELOPER_GUIDE.md "Law
// coverage"): which claims reference, exercise and constrain each enumerator,
// field and verified function. Driven by `e2e/law_coverage.sh`, which holds the
// report this unit must produce. Every claim below is proven except `wrong`,
// whose contract is false, and `mid_assumed`, which is trusted: neither
// constrains what it names.

enum class Level : unsigned { low = 0u, mid = 1u, high = 2u, top = 2u, spare = 3u };

struct Range {
    unsigned lo;
    unsigned hi;
};

pure unsigned rank(Level l) {
    return static_cast<unsigned>(l);
}

pure unsigned width(Range r) {
    return r.hi;
}

proof same(unsigned x)
    proves (x == x)
{
    refl;
}

// Names `Level::low` in its premise: constrains it by name, and since the
// premise restricts `l`, no other case.
law low_is_zero(Level l)
    expects (l == Level::low)
    proves (rank(l) == 0u);

// Holds for every `Level`, so it constrains every case without naming one.
law ranked(Level l)
    proves (rank(l) == static_cast<unsigned>(l));

// Trusted: references `Level::mid`, constrains nothing.
trusted law mid_assumed(unsigned x)
    proves (rank(Level::mid) == 1u);

// False of every case but `low`: references them all through `l`, and
// constrains none.
law all_low(Level l)
    proves (rank(l) == 0u);

// Names `Level::mid` only in a step of its proof, which is no statement:
// references it, and constrains nothing about it.
proof mid_in_a_step(unsigned x)
    proves (x == x)
{
    let known : rank(Level::mid) == 1u = mid_assumed(0u);
    refl;
}

// Reads `Range::hi`; nothing reads `Range::lo`.
law wide(Range r)
    proves (width(r) == r.hi);

// The proof of `ranked`, whose arms are the law's: one for each named case, and
// the residual one, which is no enumerator.
proof by_cases(Level l)
    proves (ranked(l))
{
    cases l {
        Level::low => {
            refl;
        }

        Level::mid => {
            refl;
        }

        Level::high => {
            refl;
        }

        Level::spare => {
            refl;
        }

        unnamed(v) => {
            refl;
        }
    }
}

// Here for its proof, which rules out in the proof itself the cases its
// premise excludes. Its premise restricts `l`, so it is no claim about every
// case, and its conclusion names nothing.
law below_high(Level l)
    expects (static_cast<unsigned>(l) <= 1u)
    proves (0u == 0u);

proof below_high_cases(Level l)
    proves (below_high(l))
{
    assume h : static_cast<unsigned>(l) <= 1u;
    cases l {
        Level::low => {
            refl;
        }

        Level::mid => {
            refl;
        }

        omit Level::high by contradiction same(0u);

        omit Level::spare by contradiction same(0u);

        omit unnamed by contradiction same(0u);
    }
}

// One instance of `ranked`, named at `Level::spare`.
proof spare_ranked()
    proves (ranked(Level::spare))
{
    exact ranked(Level::spare);
}

// A split on a runtime path: two arms, and two cases ruled out.
verified unsigned settle(Level l)
    expects (static_cast<unsigned>(l) <= 1u)
    ensures (result <= 1u)
{
    cases l {
        Level::low => {
        }

        Level::mid => {
        }

        omit Level::high by contradiction same(0u);

        omit Level::spare by contradiction same(0u);

        omit unnamed by contradiction same(0u);
    }
    return static_cast<unsigned>(l);
}

// False: its premise names `Level::high` and its conclusion holds of every
// `Level`, yet it constrains nothing, `rank` included.
verified unsigned wrong(Level l)
    expects (l == Level::high)
    ensures (result == rank(l))
{
    return 1u;
}
