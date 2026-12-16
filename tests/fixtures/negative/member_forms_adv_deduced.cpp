// SPEC: CLASS-003, CONSTRUCT-056
// Explicit object parameters of a deduced type, attacked (SPEC.md CLASS-003,
// CONSTRUCT-056). `this auto self` written inside and `this auto& self`
// incremented each make the member a template, checked at every
// specialization a call makes. None is called here, so each is refused as
// never instantiated rather than described as proven. The ones called are in
// `abbreviated_templates.cpp`.

struct Counter {
    unsigned count;

    verified unsigned drain_auto(this auto self)
        ensures (result == 0u)
    {
        self.count = 0u;
        return self.count;
    }

    verified void bump_auto(this auto& self)
        expects (self.count < 100u)
        ensures (self.count == old(self.count) + 1u)
    {
        self.count = self.count + 1u;
    }
};
