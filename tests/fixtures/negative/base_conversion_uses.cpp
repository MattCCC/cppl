// SPEC: CLASS-015, CONSTRUCT-148
// A derived object converts to a reference to its base, implicitly or by a
// cast, and its base members are read and written through it, by a member
// function of the derived class too. A pointer to the base, a copy of the
// base, a base initialized without braces of its own, a call of a base's
// member function on an object a pointer designates, a base its callee may
// write, through a mutable reference or by unsafe code, and a base a write of
// the same call may reach are not modeled: the callee's contract describes the
// base at the value it leaves. A base's member function called on a named
// object is, and `base_call` claims the wrong member of it.
struct Plain {
    unsigned tag;

    verified unsigned get() const
        ensures (result == tag)
    {
        return tag;
    }
};

struct Extended : Plain {
    unsigned extra;

    verified unsigned total() const
        expects (tag < 100u && extra < 100u)
        ensures (result == tag + extra)
    {
        return tag + extra;
    }
};

verified void set_tag(Plain& plain, unsigned value)
    ensures (plain.tag == value)
{
    plain.tag = value;
}

verified unsigned through_pointer(const Extended& extended)
    ensures (result == 0u)
{
    const Plain* pointer = &extended;
    static_cast<void>(pointer);
    return 0u;
}

verified unsigned pointer_cast(const Extended& extended)
    ensures (result == 0u)
{
    return (const Plain*)&extended == nullptr ? 1u : 0u;
}

verified unsigned value_cast(const Extended& extended)
    ensures (result == extended.tag)
{
    return ((Plain)extended).tag;
}

verified unsigned elided(unsigned value)
    ensures (result == value)
{
    Extended extended{value, 1u};
    return extended.tag;
}

verified unsigned base_call(const Extended& extended)
    ensures (result == extended.extra)
{
    return extended.get();
}

verified unsigned written(Extended& extended)
    ensures (result == 5u)
{
    set_tag(extended, 5u);
    return extended.tag;
}

verified unsigned read_after(const Plain& plain, Extended& extended)
    ensures (result == plain.tag)
{
    extended.tag = 5u;
    return plain.tag;
}

verified unsigned aliased(unsigned value)
    ensures (result == value)
{
    Extended extended{{value}, 1u};
    return read_after(extended, extended);
}

verified unsigned overwritten(const Plain& plain)
    ensures (result == plain.tag)
{
    unsafe {
        const_cast<Plain&>(plain).tag = 9u;
    }
    return plain.tag;
}

verified unsigned unsafe_read(unsigned value)
    ensures (result == value)
{
    Extended extended{{value}, 1u};
    return overwritten(extended);
}

verified unsigned pointer_call(const Extended* extended)
    expects (readable(extended))
    ensures (result == (*extended).tag)
{
    return (*extended).get();
}

int main() {
    return 0;
}
