#!/usr/bin/env bash
# SPEC: CONTRACT-011, CLASS-004, CLASS-015, DEFINEDBEHAVIOR-010, REFINEOBL-007
#
# Verified constructors, attacked (SPEC.md CONTRACT-011, CLASS-004, CLASS-015).
# Each program claims of a construction what holds only if C++ initialized
# members in the order the mem-initializers are written, ran a default member
# initializer a mem-initializer replaces, bound an out-of-line definition's
# parameters by name, converted nothing, or left the caller a member the
# construction never initialized; or it reads such a member, or constructs an
# object that is not a local. Each is refused with its exact diagnostics in
# C++17 and C++20, writes no program and is never described as proven. The
# true claims of the same constructions are proven, hold when the program
# runs, and hold again when its erased program is built by Clang alone.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/constructor-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

# refuse <name> <diagnostic>...: the program on standard input, refused in
# C++17 and C++20 with every diagnostic.
refuse() {
    local name="$1"
    shift
    {
        cat
        printf '\nint main() {\n    return 0;\n}\n'
    } > "$run/$name.cpp"
    local standard status diagnostic log
    for standard in c++17 c++20; do
        log="$run/$name.$standard.log"
        status=0
        "$CPPL" "-std=$standard" --cppl-trust-report "$run/$name.cpp" -o "$run/$name.$standard" > "$log" 2>&1 ||
            status=$?
        [ "$status" -ne 0 ] || fail "$name was accepted in $standard" "$log"
        [ ! -e "$run/$name.$standard" ] || fail "a program was produced for $name in $standard"
        if grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
            fail "$name was described as proven in $standard" "$log"
        fi
        for diagnostic in "$@"; do
            grep -qF -- "$diagnostic" "$log" || fail "$name was not refused in $standard with: $diagnostic" "$log"
        done
    done
}

# SPEC: CONTRACT-011, CLASS-004, DEFINEDBEHAVIOR-010
# Members are initialized in declaration order: a mem-initializer runs in its
# member's turn, a default member initializer only where none names the
# member, and the body after them all.

# A mem-initializer reads a member whose default member initializer runs after
# it.
refuse later_default \
    "an operation in verified function 'S::S' is not shown to have defined behavior: read of a member before it is initialized: 'this->b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct S {
    unsigned a;
    unsigned b = 5u;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == 5u + v) : a(b + v)
    {
    }
};
CPP

# A mem-initializer replaces the member's default member initializer, which
# never runs.
refuse initializer_over_default \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a = 5u;
    unsigned b;

    verified S(unsigned v)
        ensures (a == 5u) : a(v), b(a)
    {
    }
};
CPP

# In the body, `a` is the parameter that shadows the member, so the member
# keeps the value passed.
refuse shadowed_parameter \
    "return path 'probe path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a;

    verified S(unsigned a)
        expects (a < 100u)
        ensures (true) : a(a)
    {
        a = a + 1u;
    }
};

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    S s(x);
    return s.a;
}
CPP

# A parameter in the postcondition is the value passed, not the one the body
# leaves.
refuse entry_parameter \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v + 5u) : a(v), b(v)
    {
        v = v + 5u;
    }
};
CPP

# SPEC: CONTRACT-011, DEFINEDBEHAVIOR-010
# A member the body writes is one the construction initializes, owed on every
# path by which the constructor returns; and nothing the body or a member
# function it calls reads may precede the member's initialization.

# The body writes `b` on one path only.
refuse one_path \
    "an operation in verified function 'S::S' is not shown to have defined behavior: member 'this->b', which this constructor initializes, is not shown to have been assigned on every path by which it returns" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v) : a(v)
    {
        if (v > 2u) {
            b = v;
        }
    }
};
CPP

# The body returns before writing `b`.
refuse early_return \
    "an operation in verified function 'S::S' is not shown to have defined behavior: member 'this->b', which this constructor initializes, is not shown to have been assigned on every path by which it returns" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v) : a(v)
    {
        if (v > 2u) {
            return;
        }
        b = v;
    }
};
CPP

# A forward `goto` jumps past the write of `b`.
refuse goto_past_write \
    "an operation in verified function 'S::S' is not shown to have defined behavior: member 'this->b', which this constructor initializes, is not shown to have been assigned on every path by which it returns" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v) : a(v)
    {
        if (v > 2u) {
            goto done;
        }
        b = v;
    done:;
    }
};
CPP

# A loop that may not run writes `b`. The disjoint `a` retains its value.
refuse loop_write \
    "an operation in verified function 'S::S' is not shown to have defined behavior: member 'this->b', which this constructor initializes, is not shown to have been assigned on every path by which it returns" \
    "to prove: whether 'this->b' has been assigned" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v) : a(v)
    {
        for (unsigned i = 0u; i < v; ++i)
            invariant (i <= v)
            decreases (v - i)
        {
            b = i;
        }
    }
};
CPP

# A write to the very member named by the contract cannot be ignored.
refuse loop_overwrites \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v) : a(v)
    {
        for (unsigned i = 0u; i < v; ++i)
            invariant (i <= v)
            decreases (v - i)
        {
            a = i;
        }
    }
};
CPP

# A member function the body calls reads `b` before anything initialized it.
refuse helper_reads \
    "an operation in verified function 'S::S' is not shown to have defined behavior: read of a member before it is initialized: 'this->b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v) : a(v)
    {
        b = get_b() * 0u + v;
    }

    verified unsigned get_a() const
        ensures (result == a)
    {
        return a;
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};
CPP

# A side effect inside a mem-initializer writes a member whose own initializer
# has yet to run: no object lives there.
refuse initializer_writes_later \
    "writes 'this->b' before the construction gives it a value: no object lives there yet, so the write is undefined (C++ [basic.life], SPEC.md CLASS-004, DEFINEDBEHAVIOR-010)" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        ensures (a == 4u && b == v) : a((b = 4u) + 0u), b(v)
    {
    }
};
CPP

# A side effect in a default member initializer, which no scan of the
# constructor's definition reads.
refuse default_initializer_effect \
    "stands in a default member initializer, which is not modeled; write it as a mem-initializer or in the constructor's body (SPEC.md CLASS-004, EXPR-002)" <<'CPP'
struct S {
    unsigned a;
    unsigned b = a++;

    verified S(unsigned v)
        ensures (a == v && b == v) : a(v)
    {
    }
};
CPP

# One operand of a mem-initializer reads what the other writes, which C++ does
# not sequence.
refuse initializer_unsequenced \
    "a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two" <<'CPP'
struct S {
    unsigned a;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v + v) : a(v + v++)
    {
    }
};
CPP

# A call that is all of a mem-initializer runs a member function writing `a`,
# which is constructed only after `b`.
refuse initializer_call_writes_later \
    "may write 'this->b' before the construction gives it a value: no object lives there yet, so the write is undefined (C++ [basic.life], SPEC.md CLASS-004, DEFINEDBEHAVIOR-010)" <<'CPP'
struct S {
    unsigned b;
    unsigned a;

    verified explicit S(unsigned v)
        ensures (a == v && b == 2u) : b(set_a()), a(v)
    {
    }

    verified unsigned set_a()
        ensures (a == 4u && result == 2u)
    {
        a = 4u;
        return 2u;
    }
};
CPP

# An object of an empty class has no place a read of it would owe assigned, but
# a member function may not be called on it before it is constructed.
refuse initializer_calls_later_empty \
    "'this->scale' is used in the initializer at line" \
    "before it is constructed: no object lives there yet" <<'CPP'
struct Scale {
    verified unsigned factor() const
        ensures (result == 3u)
    {
        return 3u;
    }
};

struct S {
    unsigned a;
    Scale scale;

    verified S()
        ensures (a == 3u) : a(scale.factor())
    {
    }
};
CPP

# A member function of the base makes a virtual call, which runs the override
# of the class constructed: it reads `a`, constructed only after `b`.
refuse initializer_override_reads \
    "is handed the object under construction as its base" \
    "a virtual call made on that base runs the override of the class constructed, which may read it" <<'CPP'
namespace {

struct Base {
    unsigned base = 0u;

    virtual ~Base() = default;

    virtual verified unsigned reading() const
        ensures (result <= 100u)
    {
        return 0u;
    }

    verified unsigned read() const
        ensures (result <= 100u)
    {
        return reading();
    }
};

struct S final : Base {
    unsigned b;
    unsigned a;

    verified explicit S(unsigned v)
        ensures (b <= 100u) : b(read()), a(v)
    {
    }

    verified unsigned reading() const override
        ensures (result <= 100u)
    {
        return a > 100u ? 100u : a;
    }
};

} // namespace
CPP

# So does a function handed the object as its base: the virtual call it makes
# on its parameter runs the same override.
refuse initializer_override_reads_through_argument \
    "'read_of' is handed the object under construction as its base" \
    "a virtual call made on that base runs the override of the class constructed, which may read it" <<'CPP'
namespace {

struct Base {
    unsigned base = 0u;

    virtual ~Base() = default;

    virtual verified unsigned reading() const
        ensures (result <= 100u)
    {
        return 0u;
    }
};

verified unsigned read_of(const Base& object)
    ensures (result <= 100u)
{
    return object.reading();
}

struct S final : Base {
    unsigned b;
    unsigned a;

    verified explicit S(unsigned v)
        ensures (b <= 100u) : b(read_of(*this)), a(v)
    {
    }

    verified unsigned reading() const override
        ensures (result <= 100u)
    {
        return a > 100u ? 100u : a;
    }
};

} // namespace
CPP

# A mem-initializer calls a member function that reads `a` before its
# initialization.
refuse initializer_helper_reads \
    "an operation in verified function 'S::S' is not shown to have defined behavior: read of a member before it is initialized: 'this->a' is not shown to have been assigned on every path that reaches this read" \
    "an operation in verified function 'S::S' is not shown to have defined behavior: read of a member before it is initialized: 'this->b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (b == v) : b(get_a() * 0u + v)
    {
        a = v;
    }

    verified unsigned get_a() const
        ensures (result == a)
    {
        return a;
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};
CPP

# `b += 1u` reads `b` before anything initialized it.
refuse compound_before_write \
    "an operation in verified function 'S::S' is not shown to have defined behavior: read of a member before it is initialized: 'this->b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v) : a(v)
    {
        b += 1u;
    }
};
CPP

# `b++` reads `b` before anything initialized it.
refuse increment_before_write \
    "an operation in verified function 'S::S' is not shown to have defined behavior: read of a member before it is initialized: 'this->b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v) : a(v)
    {
        b++;
    }
};
CPP

# SPEC: CONTRACT-011, DEFINEDBEHAVIOR-010, STORAGE-004
# A member the construction leaves out stays indeterminate in the caller,
# however it is read: by a member function, through a reference, by a copy or
# an assignment.

# A member function reads the member the construction left indeterminate.
refuse caller_member_call \
    "an operation in verified function 'probe' is not shown to have defined behavior: read of a member its constructor left uninitialized: 'p.b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    P p(x);
    return p.get_b() * 0u + x;
}
CPP

# A function reads it through a `const` reference.
refuse caller_reference \
    "an operation in verified function 'probe' is not shown to have defined behavior: read of a member its constructor left uninitialized: 'p.b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    P p(x);
    return read_b(p) * 0u + x;
}
CPP

# Passing the object by value copies it.
refuse caller_by_value \
    "an operation in verified function 'probe' is not shown to have defined behavior: read of a member its constructor left uninitialized: 'p.b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    P p(x);
    return read_value_b(p) * 0u + x;
}
CPP

# A copy reads every member.
refuse caller_copy \
    "an operation in verified function 'probe' is not shown to have defined behavior: read of a member its constructor left uninitialized: 'p.b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    P p(x);
    P q = p;
    return q.a;
}
CPP

# A copy assignment reads every member.
refuse caller_assign \
    "an operation in verified function 'probe' is not shown to have defined behavior: read of a member its constructor left uninitialized: 'p.b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    P p(x);
    P q(1u);
    q = p;
    return q.a;
}
CPP

# A default constructor leaves `b` indeterminate.
refuse caller_default \
    "an operation in verified function 'probe' is not shown to have defined behavior: read of a member its constructor left uninitialized: 'p.b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    P p;
    return p.b * 0u + x;
}
CPP

# `P p{}` runs the user-provided default constructor and zeroes nothing.
refuse caller_value_initialized \
    "an operation in verified function 'probe' is not shown to have defined behavior: read of a member its constructor left uninitialized: 'p.b' is not shown to have been assigned on every path that reaches this read" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    P p{};
    return p.b * 0u + x;
}
CPP

# The body writes `b` through a reference, so the construction gives it a value;
# what value is for the contract to say, and this one does not.
refuse caller_reference_write \
    "return path 'probe path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v) : a(v)
    {
        unsigned& r = b;
        r = v;
    }
};

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    S s(x);
    return s.b;
}
CPP

# A write through the reference on one path only: each return owes the member
# assigned, whatever the contracts say of it.
refuse reference_write_on_one_path \
    "an operation in verified function 'S::S' is not shown to have defined behavior: member 'this->b', which this constructor initializes, is not shown to have been assigned on every path by which it returns" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (a == v) : a(v)
    {
        unsigned& r = b;
        if (v > 5u) {
            r = v;
        }
    }
};
CPP

# Naming the member by a reference gives it no value. The contract of `probe`
# holds of every value the read could give, and the read is refused all the
# same, through each name of the object.
for read in 'const S& t = s; return t.b * 0u + x;' 'S& t = s; unsigned& r = t.b; return r * 0u + x;' \
    'S& t = s; S& u = t; return read_b(u) * 0u + x;' 'const S& t = s; return read_value_b(t) * 0u + x;' \
    'const S& t = s; S copy = t; return copy.a * 0u + x;'; do
    refuse caller_object_reference \
        "an operation in verified function 'probe' is not shown to have defined behavior: read of a member its constructor left uninitialized: 's.b' is not shown to have been assigned on every path that reaches this read" <<CPP
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        ensures (a == v) : a(v)
    {
        unsigned& r = b;
    }
};

verified unsigned read_b(const S& s)
    ensures (result == s.b)
{
    return s.b;
}

verified unsigned read_value_b(S s)
    ensures (result == s.b)
{
    return s.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    S s(x);
    $read
}
CPP
done

# SPEC: EXPR-020, CONTRACT-011
# The C++17 assignment order and a comma operator inside the body.

# `b = a++` assigns the value `a` held before the increment.
refuse ordered_member \
    "return path 'probe path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (true) : a(v)
    {
        b = a++;
    }
};

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    S s(x);
    return s.b;
}
CPP

# `b = (a++, a)` assigns the incremented value.
refuse comma_member \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a;
    unsigned b;

    verified S(unsigned v)
        expects (v < 100u)
        ensures (b == v) : a(v)
    {
        b = (a++, a);
    }
};
CPP

# SPEC: CONTRACT-005, CONTRACT-011
# A definition outside its class binds the declaration's parameters by
# position, whatever it names them.

# The definition's first parameter is the declaration's `v`, whatever it is
# named.
refuse swapped_names \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a;

    verified S(unsigned v, unsigned w)
        ensures (a == w);
};

S::S(unsigned w, unsigned v) : a(w) {}
CPP

# The same, the member written in the body.
refuse swapped_names_body \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a;

    verified S(unsigned v, unsigned w)
        ensures (a == w);
};

S::S(unsigned w, unsigned v)
{
    a = w;
}
CPP

# The definition leaves the declaration's `w` unnamed.
refuse unnamed_parameter \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a;

    verified S(unsigned v, unsigned w)
        ensures (a == w);
};

S::S(unsigned v, unsigned) : a(v) {}
CPP

# SPEC: CONTRACT-011, REFINEOBL-007
# A default member initializer is converted to its member's type, and a
# refined member's owes its predicate.

# `unsigned char c = 300` holds 44.
refuse converted_default_char \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned char c = 300;
    unsigned b;

    verified S(unsigned v)
        ensures (c == 300u && b == v) : b(v)
    {
    }
};
CPP

# `unsigned c = -1` holds the largest unsigned value, so `c + 1u` wraps to 0.
refuse converted_default_unsigned \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned c = -1;
    unsigned b;

    verified S(unsigned v)
        ensures (c + 1u == 1u && b == v) : b(v)
    {
    }
};
CPP

# `bool f = 1` is true.
refuse converted_default_bool \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    bool f = 1;
    unsigned b;

    verified S(unsigned v)
        ensures (!f) : b(v)
    {
    }
};
CPP

# A refined member's default member initializer owes its predicate.
refuse refined_default \
    "this value is not shown to satisfy refinement type 'Small'" <<'CPP'
type Small = unsigned where (self <= 10u);

struct S {
    Small s = 200u;
    unsigned b;

    verified S(unsigned v)
        ensures (b == v) : b(v)
    {
    }
};
CPP

# SPEC: CLASS-015
# A bit-field holds fewer bits than its type.

# A bit-field holds fewer bits than its type: a mem-initializer owes that the
# value fits.
refuse bit_field \
    "an operation in verified function 'S::S' is not shown to have defined behavior: unrepresentable bit-field store" <<'CPP'
struct S {
    unsigned a : 3;
    unsigned b;

    verified S(unsigned v)
        ensures (a == v && b == v) : a(v), b(v)
    {
    }
};
CPP

# A value that fits is the bit-field's value, and no other.
refuse bit_field_claim \
    "return path 'S::S path 1' does not satisfy its contract" <<'CPP'
struct S {
    unsigned a : 3;
    unsigned b;

    verified S(unsigned v)
        expects (v < 8u)
        ensures (a == v + 1u && b == v) : a(v), b(v)
    {
    }
};
CPP

# SPEC: CONTRACT-011
# An argument is converted to its parameter's type before the constructor sees
# it.

# The argument is converted to the parameter's `unsigned char`.
refuse narrowed_argument \
    "return path 'probe path 1' does not satisfy its contract" <<'CPP'
struct N {
    unsigned a;

    verified N(unsigned char v)
        ensures (a == v) : a(v)
    {
    }
};

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x + 254u)
{
    N n(x + 254u);
    return n.a;
}
CPP

# The argument is converted to the parameter's `bool`.
refuse boolean_argument \
    "return path 'probe path 1' does not satisfy its contract" <<'CPP'
struct F {
    unsigned a;

    verified F(bool f)
        ensures (a == (f ? 1u : 0u)) : a(f ? 1u : 0u)
    {
    }
};

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    F f(x);
    return f.a;
}
CPP

# SPEC: CLASS-015
# Objects whose construction is not a local's, each refused by name.

# A static local is constructed once, on the first call.
refuse static_local \
    "verified function 'probe' has a body this implementation cannot state as a value: local 'p' has static storage and is not a constant: it keeps its value from one call to the next, and any code with access to it, another thread's included, may change it, so no value read from it is stable without a thread model, which is not modeled (SPEC.md E.19, CONCUR-002, CONSTRUCT-106)" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    static P p(x);
    return p.a;
}
CPP

# A thread-local is constructed once per thread.
refuse thread_local \
    "verified function 'probe' has a body this implementation cannot state as a value: thread-local 'p' has type 'P'; a thread-local variable is modeled for an integer, a floating value, 'bool' or an enumeration only" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    thread_local P p(x);
    return p.a;
}
CPP

# A temporary holds what its constructor left: a member it never initialized holds
# no value to read.
refuse temporary \
    "read of a member its constructor left uninitialized" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    return P(x).b;
}
CPP

# A braced temporary holds what its constructor states, and nothing else.
refuse braced_temporary \
    "does not satisfy its contract" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return P{x}.a;
}
CPP

# An array element a constructor makes holds what the constructor left: the
# member it never initialized has no value the element could take over.
refuse array_element \
    "read of a member its constructor left uninitialized" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    P ps[2] = {P(x), P(x)};
    return ps[0].a;
}
CPP

# A choice between two constructions is the one its condition selects, and what
# one states of the object it makes says nothing of the other's.
refuse conditional_construction \
    "return path 'probe path 2' does not satisfy its contract" <<'CPP'
struct P {
    unsigned a;
    unsigned b;

    verified P(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified P()
        ensures (a == 1u) : a(1u)
    {
    }

    verified unsigned get_b() const
        ensures (result == b)
    {
        return b;
    }
};

verified unsigned read_b(const P& p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned read_value_b(P p)
    ensures (result == p.b)
{
    return p.b;
}

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    P p = x > 2u ? P(x) : P(0u);
    return p.a;
}
CPP

# SPEC: CLASS-015, CONSTRUCT-112
# A base whose destructor the program provides holds its members as any other:
# an element of the list is the member C++ initializes with it, not the one
# after the base's.
refuse base_element_shifted \
    "return path 'first path 1' does not satisfy its contract" \
    "return path 'nested path 1' does not satisfy its contract" \
    "return path 'element path 1' does not satisfy its contract" \
    "return path 'left_out path 1' does not satisfy its contract" <<'CPP'
struct Held {
    unsigned held;

    verified ~Held()
        expects (held <= 9u)
    {
    }
};

struct Tagged : Held {
    unsigned tag;
};

struct Wrapped {
    Tagged inner;
    unsigned outer;
};

verified unsigned first()
    ensures (result == 0u)
{
    Tagged t{{5u}, 0u};
    return t.held;
}

verified unsigned nested()
    ensures (result == 3u)
{
    Wrapped w{{{5u}, 3u}, 4u};
    return w.inner.held;
}

verified unsigned element()
    ensures (result == 1u)
{
    Tagged t[2] = {{{5u}, 0u}, {{6u}, 1u}};
    return t[1].held;
}

verified unsigned left_out()
    ensures (result == 5u)
{
    Tagged t{{5u}};
    return t.tag;
}
CPP

# The destructor of such a base owes its precondition of the member it was
# given.
refuse base_element_destroyed \
    "call-site precondition for 'destroyed -> Held::~Held' is not proven" <<'CPP'
struct Held {
    unsigned held;

    verified ~Held()
        expects (held == 0u)
    {
    }
};

struct Tagged : Held {
    unsigned tag;
};

verified unsigned destroyed()
    ensures (result == 0u)
{
    Tagged t{{5u}, 0u};
    return 0u;
}
CPP

# SPEC: CONTRACT-011, CLASS-004, DEFINEDBEHAVIOR-010
# The true claims: members in declaration order, a mem-initializer over a
# default member initializer, entry values, converted defaults, `b = a++` and
# `b = (a++, a)`, an out-of-line definition binding by position, a default
# argument added on the definition, `T t;`, `T t{}`, `T t = x`, `T t = {x}`,
# a copy after the members are written, and a construction in an `if`
# statement's init-statement. Each holds when the program runs and when its
# erased program is built by Clang alone.
cat > "$run/accepted.cpp" <<'CPP'
#include <cstdio>

// A mem-initializer replaces a default member initializer, and a later member
// reads the one initialized before it.
struct Replaced {
    unsigned a = 5u;
    unsigned b;

    verified Replaced(unsigned v)
        ensures (a == v && b == v) : a(v), b(a)
    {
    }
};

// The body reads and rewrites members its mem-initializers gave values.
struct Rewritten {
    unsigned a;
    unsigned b;

    verified Rewritten(unsigned v)
        expects (v < 100u)
        ensures (a == v + 2u && b == v + 1u) : a(v)
    {
        b = a + 1u;
        a = b + 1u;
    }
};

// A parameter in the postcondition is the value passed, `old` of it too.
struct Entry {
    unsigned a;
    unsigned b;

    verified Entry(unsigned v)
        expects (v < 100u)
        ensures (a == v && b == old(v)) : a(v), b(v)
    {
        v = v + 5u;
    }
};

// `m()` and `m{}` give a member the zero of its type.
struct Zeroed {
    unsigned a;
    unsigned b;

    verified Zeroed(unsigned v)
        ensures (a == 0u && b == v) : a(), b{}
    {
        b = b + v;
    }
};

// Default member initializers are converted to their member's type.
struct Converted {
    unsigned char c = 300;
    unsigned d = -1;
    bool f = 1;
    int g = -1;
    unsigned b;

    verified Converted(unsigned v)
        ensures (c == 44u && d == 4294967295u && f && g == -1 && b == v) : b(v)
    {
    }
};

// From C++17 an assignment's right operand runs first, and a comma operator's
// left operand before its right.
struct Ordered {
    unsigned a;
    unsigned b;

    verified Ordered(unsigned v)
        expects (v < 100u)
        ensures (a == v + 1u && b == v) : a(v)
    {
        b = a++;
    }
};

struct Comma {
    unsigned a;
    unsigned b;

    verified Comma(unsigned v)
        expects (v < 100u)
        ensures (a == v + 1u && b == v + 1u) : a(v)
    {
        b = (a++, a);
    }
};

// A definition outside its class names its parameters as it likes: they are
// the declaration's by position.
struct Swapped {
    unsigned a;

    verified Swapped(unsigned v, unsigned w)
        expects (v < 10u)
        ensures (a == v + 1u);
};

Swapped::Swapped(unsigned w, unsigned v) : a(w + 1u) {}

// A default argument the definition adds.
struct Defaulted {
    unsigned a;
    unsigned b;

    verified Defaulted(unsigned v, unsigned w)
        ensures (a == v && b == w);
};

Defaulted::Defaulted(unsigned v, unsigned w = 7u) : a(v), b(w) {}

struct Pair {
    unsigned a;
    unsigned b;

    verified Pair(unsigned v)
        ensures (a == v) : a(v)
    {
    }

    verified Pair()
        ensures (a == 1u) : a(1u)
    {
    }
};

struct Converting {
    unsigned a;

    verified Converting(unsigned v)
        expects (v < 100u)
        ensures (a == v + 1u) : a(v + 1u)
    {
    }
};

struct Held {
    unsigned held;

    verified ~Held()
        expects (held <= 9u)
    {
    }
};

struct Tagged : Held {
    unsigned tag;
};

verified unsigned construct_base_element(unsigned x)
    expects (x < 10u)
    ensures (result == x * 10u + 4u)
{
    Tagged t{{x}, 4u};
    return t.held * 10u + t.tag;
}

verified unsigned construct_members(unsigned x)
    expects (x < 50u)
    ensures (result == x * 7u + 3u)
{
    const Replaced replaced(x);
    const Rewritten rewritten{x};
    const Entry entry = Entry(x);
    const Zeroed zeroed(x);
    return replaced.a + replaced.b + rewritten.a + rewritten.b + entry.a + entry.b + zeroed.a + zeroed.b;
}

verified unsigned construct_converted(unsigned x)
    ensures (result == 47u)
{
    const Converted converted(x);
    return converted.c + (converted.d + 2u) + (converted.f ? 1u : 0u) + static_cast<unsigned>(converted.g + 2) +
           (converted.b - x);
}

verified unsigned construct_ordered(unsigned x)
    expects (x < 50u)
    ensures (result == (x + 1u) * 1000u + x * 100u + (x + 1u) * 10u + x + 1u)
{
    const Ordered ordered(x);
    const Comma comma(x);
    return ordered.a * 1000u + ordered.b * 100u + comma.a * 10u + comma.b;
}

verified unsigned construct_out_of_line(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u) * 100u + x * 10u + 7u)
{
    const Swapped swapped(x, 70u);
    const Defaulted defaulted(x);
    return swapped.a * 100u + defaulted.a * 10u + defaulted.b;
}

verified unsigned construct_forms(unsigned x)
    expects (x < 50u)
    ensures (result == x * 4u + 5u)
{
    Pair defaulted;
    Pair valued{};
    Converting converted = x;
    Converting listed = {x};
    Pair copied(x);
    copied.b = 2u;
    const Pair copy = copied;
    return copied.a + x + defaulted.a + valued.a - 1u + converted.a + listed.a + copy.b;
}

verified unsigned construct_in_condition(unsigned x)
    expects (x < 50u)
    ensures (result == (x > 2u ? x + x + 1u : 0u))
{
    if (Pair p(x); p.a > 2u) {
        Pair first(x), second(first.a + 1u);
        return first.a + second.a;
    }
    return 0u;
}

int main() {
    std::printf("%u %u %u %u\n", construct_members(3u), construct_converted(4u), construct_ordered(5u),
                construct_out_of_line(6u));
    std::printf("%u %u %u\n", construct_forms(7u), construct_in_condition(8u), construct_in_condition(1u));
    std::printf("%u\n", construct_base_element(7u));
    return 0;
}
CPP
expected=$(printf '24 47 6566 767\n33 17 0\n74')
for standard in c++17 c++20; do
    log="$run/accepted.$standard.log"
    "$CPPL" "-std=$standard" --cppl-trust-report "--cppl-emit-projection=$run/accepted.$standard.runtime.cpp" \
        "$run/accepted.cpp" -o "$run/accepted.$standard" > "$log" 2>&1 ||
        fail "the true claims were refused in $standard" "$log"
    grep -Eq '^Function contracts proven: +20$' "$log" ||
        fail "the true claims were not all proven in $standard" "$log"
    grep -Eq '^Unresolved obligations: +0$' "$log" ||
        fail "the true claims left obligations unresolved in $standard" "$log"
    grep -Eq '^Contracts holding vacuously: 0$' "$log" || fail "a true claim held vacuously in $standard" "$log"
    [ "$("$run/accepted.$standard")" = "$expected" ] ||
        fail "the true claims did not print what they claim in $standard"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror=unsequenced \
        "$run/accepted.$standard.runtime.cpp" -o "$run/accepted.$standard.erased" \
        > "$run/accepted.$standard.erased.log" 2>&1 ||
        fail "the erased program did not build in $standard" "$run/accepted.$standard.erased.log"
    [ "$("$run/accepted.$standard.erased")" = "$expected" ] ||
        fail "the erased program printed otherwise in $standard"
done

echo 'constructions claimed past their order, summary, parameters or conversions are refused; true claims hold'
