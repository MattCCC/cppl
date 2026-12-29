// SPEC: EXCEPTCONCUR-001, EXCEPTCONCUR-008, EXCEPTCONCUR-009
// A class object thrown from a braced list holds what the list gives each of
// its members. A handler that takes one by reference follows the exception
// object member by member: it reads what was thrown, a handler of a public
// base takes an object of a derived class and reads the base's members of it,
// and what a handler writes through its reference is what a rethrow throws
// again. An object whose `throw` this body does not see holds values no fact
// describes.
#include <cstdio>

struct Error {
    unsigned code;
};

struct Severe : Error {
    unsigned level;
};

struct Marked {
    unsigned mark;
};

struct Wide : Marked, Error {};

struct Report {
    Error first;
    bool final;
};

verified unsigned read(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    try {
        throw Error{n};
    } catch (const Error& error) {
        return error.code + 1u;
    }
    return 0u;
}

verified unsigned by_base(unsigned n)
    expects (n < 100u)
    ensures (result == n + 3u)
{
    try {
        throw Severe{{n}, 3u};
    } catch (const Error& error) {
        return error.code + 3u;
    } catch (...) {
        return 0u;
    }
    return 0u;
}

verified unsigned second_base(unsigned n)
    ensures (result == n)
{
    try {
        throw Wide{{7u}, {n}};
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned derived_first(unsigned n)
    ensures (result == 3u)
{
    try {
        throw Severe{{n}, 3u};
    } catch (const Severe& severe) {
        return severe.level;
    } catch (const Error&) {
        return 0u;
    }
    return 1u;
}

verified unsigned passed(unsigned n)
    ensures (result == 2u)
{
    try {
        throw Error{n};
    } catch (const Severe&) {
        return 1u;
    } catch (const Error&) {
        return 2u;
    }
    return 0u;
}

verified unsigned changed()
    ensures (result == 8u)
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

verified unsigned nested(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    try {
        throw Report{{n}, true};
    } catch (const Report& report) {
        return report.final ? report.first.code + 1u : 0u;
    }
    return 0u;
}

verified unsigned conditional(bool fail, unsigned n)
    ensures (result == (fail ? n : 0u))
{
    unsigned value = 0u;
    try {
        if (fail) {
            throw Error{n};
        }
    } catch (const Error& error) {
        value = error.code;
    }
    return value;
}

verified void refuse(unsigned n)
    ensures (n <= 3u)
{
    if (n > 3u) {
        throw Error{n};
    }
}

verified unsigned unstated(unsigned n)
    ensures (result <= 7u)
{
    try {
        refuse(n);
    } catch (const Error& error) {
        return error.code % 8u;
    }
    return 0u;
}

verified unsigned code_of(const Error& error)
    ensures (result == error.code)
{
    return error.code;
}

verified void raise(Error& error)
    expects (error.code < 100u)
    ensures (error.code == old(error.code) + 1u)
{
    error.code += 1u;
}

verified unsigned handed(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    try {
        try {
            throw Error{n};
        } catch (Error& error) {
            raise(error);
            throw;
        }
    } catch (const Error& error) {
        return code_of(error);
    }
    return 0u;
}

verified unsigned base_changed()
    ensures (result == 11u)
{
    try {
        try {
            throw Severe{{1u}, 3u};
        } catch (Error& error) {
            error.code = 8u;
            throw;
        }
    } catch (const Severe& severe) {
        return severe.code + severe.level;
    }
    return 0u;
}

verified unsigned twice_changed(unsigned n)
    ensures (result == 5u)
{
    try {
        try {
            try {
                throw Severe{{n}, 1u};
            } catch (Severe& severe) {
                severe.level = 2u;
                throw;
            }
        } catch (Severe& severe) {
            severe.level += 3u;
            throw;
        }
    } catch (const Severe& severe) {
        return severe.level;
    }
    return 0u;
}

verified unsigned fresh_inside(unsigned n)
    expects (n < 100u)
    ensures (result == n + 9u)
{
    try {
        throw Error{n};
    } catch (Error& error) {
        try {
            throw Error{5u};
        } catch (Error& inner) {
            inner.code = 9u;
            return error.code + inner.code;
        }
    }
    return 0u;
}

verified unsigned counted(unsigned n)
    expects (n < 10u)
    ensures (result == n)
{
    unsigned count = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && count == i)
        decreases (n - i)
    {
        try {
            throw Error{1u};
        } catch (const Error& error) {
            count += error.code;
        }
    }
    return count;
}

int main() {
    std::printf("%u %u %u %u %u %u %u %u %u\n", read(4u), by_base(4u), derived_first(4u), passed(4u), changed(),
                nested(4u), conditional(true, 6u), conditional(false, 6u), unstated(13u));
    std::printf("%u %u %u %u %u %u\n", handed(4u), base_changed(), twice_changed(4u), fresh_inside(4u), counted(3u),
                second_base(4u));
    return 0;
}
