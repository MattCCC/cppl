// SPEC: CLASS-003, CONSTRUCT-056
// Explicit object parameters of a deduced type, attacked (SPEC.md CLASS-003,
// CONSTRUCT-056). `this auto self` written inside and `this auto& self`
// incremented are each refused by name where the parameter is declared,
// before any claim is weighed: what the deduced object is, and whether the
// caller's object is the one written, is not followed. The explicit objects
// the language does verify are in `member_forms_adversarial.cpp`.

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
