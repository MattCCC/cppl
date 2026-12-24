// SPEC: UNSAFE-003, VERIFIED-042, VERIFIED-043
// TRUST.md TCB-UNSAFE-004
//
// The memory capability a contract states ends where an unsafe block runs, one
// of a callee too: that block may have ended the storage. Reading through the
// pointer after the call is refused, and so is a call that owes the capability.
namespace {
unsigned* owned = nullptr;
} // namespace

verified void release()
    ensures (true)
{
    unsafe {
        delete owned;
        owned = nullptr;
    }
}

verified unsigned drop()
    ensures (true)
{
    release();
    return 1u;
}

verified unsigned first_of(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    return *p;
}

template <typename T>
verified T value_of(const T* p)
    expects (readable(p))
    ensures (true)
{
    return *p;
}

verified unsigned value_or_zero(const unsigned* p)
    expects (p == nullptr || readable(p))
    ensures (true)
{
    if (p == nullptr) {
        return 0u;
    }
    return *p;
}

struct Offset {
    unsigned by;
    verified unsigned from(unsigned x, const unsigned* p) const
        expects (readable(p))
        ensures (true)
    {
        return *p ^ x ^ by;
    }
};

verified unsigned read_afterwards(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    release();
    return *p;
}

verified void written_afterwards(unsigned* p)
    expects (writable(p))
    ensures (true)
{
    release();
    *p = 1u;
}

verified unsigned owed_afterwards(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    release();
    return first_of(p);
}

verified unsigned owed_to_a_template(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    release();
    return value_of(p);
}

// C++ may run `drop` first.
verified unsigned owed_beside(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    return first_of(p) ^ drop();
}

verified unsigned owed_in_a_later_round(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    unsigned x = 0u;
    for (unsigned i = 0u; i < 2u; ++i)
        invariant (i <= 2u)
        decreases (2u - i)
    {
        x = first_of(p);
        release();
    }
    return x;
}

verified unsigned owed_to_a_member_function(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    const Offset offset{1u};
    release();
    return offset.from(2u, p);
}

verified unsigned owed_unless_null(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    release();
    return value_or_zero(p);
}

verified unsigned owed_in_a_handler(const unsigned* p, bool b)
    expects (readable(p))
    ensures (true)
{
    try {
        release();
        if (b) {
            throw 1;
        }
    } catch (int) {
        return first_of(p);
    }
    return 0u;
}

verified void release_or_throw(bool b)
    ensures (!b)
{
    release();
    if (b) {
        throw 1;
    }
}

verified unsigned owed_where_the_call_threw(const unsigned* p, bool b)
    expects (readable(p))
    ensures (true)
{
    try {
        release_or_throw(b);
    } catch (int) {
        return first_of(p);
    }
    return 0u;
}

int main() {
    return 0;
}
