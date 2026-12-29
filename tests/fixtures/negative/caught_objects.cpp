// SPEC: EXCEPTCONCUR-001, EXCEPTCONCUR-008, EXCEPTCONCUR-009
// What a handler that follows the exception object does not get to say. The
// object holds what its `throw` gave it and what a handler wrote to it, and
// nothing else: a claim of another value, of a handler behind the one that
// takes the object, of a base that is no public unambiguous base, or of an
// object whose `throw` this body does not see is refused by proof. Where two
// handlers could follow one object at once, and where the object is not one
// followed member by member, the handler is refused by name.
type Small = unsigned where (self < 4u);

struct Error {
    unsigned code;
};

struct Severe : Error {
    unsigned level;
};

struct Bounded {
    Small code;
};

struct Linked {
    const unsigned* where;
};

struct Plain {};

struct Hidden : private Plain {};

struct Left : Plain {};

struct Right : Plain {};

struct Both : Left, Right {};

verified void refuse(unsigned n)
    ensures (n <= 3u)
{
    if (n > 3u) {
        throw Error{n};
    }
}

verified unsigned read_wrong(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    try {
        throw Error{n};
    } catch (const Error& error) {
        return error.code + 1u;
    }
    return 0u;
}

verified unsigned derived_behind(unsigned n)
    ensures (result == 2u)
{
    try {
        throw Severe{{n}, 3u};
    } catch (const Error&) {
        return 1u;
    } catch (...) {
        return 2u;
    }
    return 0u;
}

verified unsigned base_member_wrong(unsigned n)
    ensures (result == 3u)
{
    try {
        throw Severe{{n}, 3u};
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned write_forgotten()
    ensures (result == 1u)
{
    try {
        try {
            throw Error{1u};
        } catch (Error& error) {
            error.code = 8u;
            throw;
        }
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned base_write_forgotten()
    ensures (result == 1u)
{
    try {
        try {
            throw Severe{{1u}, 3u};
        } catch (Error& error) {
            error.code = 8u;
            throw;
        }
    } catch (const Severe& severe) {
        return severe.code;
    }
    return 0u;
}

verified unsigned again_inside()
    ensures (result == 1u)
{
    try {
        throw Error{1u};
    } catch (Error& error) {
        try {
            throw;
        } catch (Error& again) {
            again.code = 9u;
        }
        return error.code;
    }
    return 0u;
}

verified unsigned unstated_inside(unsigned n)
    ensures (result == 1u)
{
    try {
        throw Error{1u};
    } catch (Error& error) {
        try {
            refuse(n);
        } catch (Error& inner) {
            inner.code = 9u;
        }
        return error.code;
    }
    return 0u;
}

verified unsigned unstated_claimed(unsigned n)
    ensures (result == n)
{
    try {
        refuse(n);
    } catch (const Error& error) {
        return error.code;
    }
    return n;
}

verified unsigned private_base()
    ensures (result == 1u)
{
    try {
        throw Hidden{};
    } catch (const Plain&) {
        return 1u;
    } catch (...) {
        return 2u;
    }
    return 0u;
}

verified unsigned ambiguous_base()
    ensures (result == 1u)
{
    try {
        throw Both{};
    } catch (const Plain&) {
        return 1u;
    } catch (...) {
        return 2u;
    }
    return 0u;
}

verified unsigned copy_changed()
    ensures (result == 8u)
{
    try {
        try {
            throw Error{1u};
        } catch (Error error) {
            error.code = 8u;
            throw;
        }
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned refined_member()
    ensures (result == 1u)
{
    try {
        throw Bounded{1u};
    } catch (const Bounded& bounded) {
        return bounded.code;
    }
    return 0u;
}

verified unsigned unfollowed(unsigned n)
    ensures (result == n)
{
    try {
        refuse(n);
    } catch (const Linked& linked) {
        return linked.where == nullptr ? n : 0u;
    }
    return n;
}

struct Guarded {
    unsigned held;

    verified ~Guarded()
        ensures (true)
    {}
};

verified unsigned destroyed(unsigned n)
    ensures (result == n)
{
    try {
        refuse(n);
    } catch (const Guarded& guarded) {
        return guarded.held;
    }
    return n;
}
