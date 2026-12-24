// SPEC: CLASS-014
// REFUSED: requires more than
// An override that asks for more than the base does is wrong for a caller that
// only knows the base.

struct Scale {
    virtual ~Scale() = default;

    virtual verified unsigned scale(unsigned x) const
        expects (x <= 100u)
        ensures (result <= 100u)
    {
        return x;
    }
};

struct Narrow : Scale {
    verified unsigned scale(unsigned x) const override
        expects (x <= 10u)
        ensures (result <= 100u)
    {
        return x * 10u;
    }
};
