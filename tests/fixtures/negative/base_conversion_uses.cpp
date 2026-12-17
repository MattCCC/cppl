// SPEC: CLASS-015, CLASS-021, CONSTRUCT-148
// A derived object converts to its base, by reference or by value, and a callee
// handed the base writes its members alone. `base_call`, `value_cast`,
// `written` and `aliased` each claim the wrong value of one.
//
// A pointer to the base, a base initialized without braces of its own, a call
// of a base's member function on an object a pointer designates, a base handed
// to unsafe code, which may write the rest of the object, and an aliased
// write that may break a derived member's refinement are refused.
// Writing the base alone cannot set the derived member (CLASS-021).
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
    ensures (result == extended.extra)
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
    ensures (result == 4u)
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

struct Range {
    unsigned low;
    unsigned high;
};

type Ordered = Range where (self.low <= self.high);

struct Marked : Plain {
    Ordered range;
};

verified void copy_tag(const Plain& plain, unsigned& out)
    ensures (out == old(plain.tag))
{
    out = plain.tag;
}

verified void beside(const Marked& marked, unsigned& out)
    ensures (out == old(marked.tag))
{
    copy_tag(marked, out);
}

verified void marked_whole(Marked& marked)
    ensures (marked.tag == 5u && marked.range.low == 5u)
{
    set_tag(marked, 5u);
}

int main() {
    return 0;
}
