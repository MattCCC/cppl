#!/usr/bin/env bash
# SPEC: CONTRACT-014, CONTRACTCOMP-002, CLASS-006, CLASS-016, CLASS-017, DEFINEDBEHAVIOR-017
#
# Verified virtual functions and dispatched calls (RFC 0025), attacked. Each
# program claims of a dispatched call what holds only if a default argument came
# from the override that runs rather than the static type of the call, an
# override bound the overridden function's parameters by name rather than by
# position, a parameter's top-level `const` made a different function, the
# argument reached the override unconverted, an override defined after the call
# were not one the call may run, a downcast checked the object's dynamic type, a
# qualified call dispatched, or a function hiding the base's overrode it. Each is
# refused with its exact diagnostics in C++17 and C++20, writes no program and is
# never described as proven. The true claims of the same calls are proven, hold
# when the program runs, and hold again when its erased program is built by Clang
# alone.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/virtual-dispatch-adversarial.XXXXXX")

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

# SPEC: CONTRACTCOMP-002, CLASS-006
# A default argument is the static type's, bound by C++ before the call
# dispatches.

# Through a base reference the default argument is the base's, 1, though the
# override runs.
refuse default_from_override \
    "return path 'through path 1' does not satisfy its contract" <<'CPP'
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f(unsigned x = 1u) const
        expects (x < 100u)
        ensures (result == x + 1u)
    {
        return x + 1u;
    }
};
struct Derived final : Base {
    verified unsigned f(unsigned x = 5u) const override
        expects (x < 100u)
        ensures (result == x + 1u)
    {
        return x + 1u;
    }
};
verified unsigned through(const Base& b)
    ensures (result == 6u)
{
    return b.f();
}
} // namespace
CPP

# Through the final class the default argument is the override's, 5.
refuse default_from_base \
    "return path 'direct path 1' does not satisfy its contract" <<'CPP'
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f(unsigned x = 1u) const
        expects (x < 100u)
        ensures (result == x + 1u)
    {
        return x + 1u;
    }
};
struct Derived final : Base {
    verified unsigned f(unsigned x = 5u) const override
        expects (x < 100u)
        ensures (result == x + 1u)
    {
        return x + 1u;
    }
};
verified unsigned direct(const Derived& d)
    ensures (result == 2u)
{
    return d.f();
}
} // namespace
CPP

# SPEC: CONTRACT-014, CLASS-017
# An override is substitutable by position: the base's parameter j is the
# override's j.

# The override names the base's parameters in the other order, so its
# postcondition, by position, is not the base's.
refuse swapped_postcondition \
    "override 'Derived::f' does not guarantee the postcondition of 'Base::f', which it overrides" <<'CPP'
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f(unsigned a, unsigned b) const
        expects (a < 100u && b < 100u)
        ensures (result == a * 2u + b) = 0;
};
struct Derived final : Base {
    verified unsigned f(unsigned b, unsigned a) const override
        expects (a < 100u && b < 100u)
        ensures (result == a * 2u + b)
    {
        return a * 2u + b;
    }
};
} // namespace
CPP

# Nor, by position, is its precondition implied by the base's.
refuse swapped_precondition \
    "override 'Derived::f' requires more than 'Base::f', which it overrides: its precondition is not shown to follow from the overridden function's" \
    "return path 'through path 1' does not satisfy its contract" <<'CPP'
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f(unsigned a, unsigned b) const
        expects (a < 10u && b < 100u)
        ensures (result <= 300u) = 0;
};
struct Derived final : Base {
    verified unsigned f(unsigned b, unsigned a) const override
        expects (a < 10u && b < 100u)
        ensures (result <= 300u)
    {
        return a * 20u + b;
    }
};
verified unsigned through(const Base& base)
    ensures (result <= 300u)
{
    return base.f(5u, 50u);
}
} // namespace
CPP

# A parameter's top-level `const` does not stop a function overriding.
refuse const_parameter \
    "override 'Derived::f' does not guarantee the postcondition of 'Base::f', which it overrides" <<'CPP'
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f(unsigned x) const
        expects (x < 100u)
        ensures (result == x)
    {
        return x;
    }
};
struct Derived final : Base {
    verified unsigned f(const unsigned x) const override
        expects (x < 100u)
        ensures (result == x + 1u)
    {
        return x + 1u;
    }
};
} // namespace
CPP

# SPEC: CONTRACTCOMP-002, CLASS-016
# What the call passes and which functions it may run are C++'s.

# The argument is converted to the parameter's `unsigned char` before any
# override sees it.
refuse converted_argument \
    "return path 'through path 1' does not satisfy its contract" <<'CPP'
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f(unsigned char c) const
        ensures (result == c)
    {
        return c;
    }
};
struct Derived final : Base {
    verified unsigned f(unsigned char c) const override
        ensures (result == c)
    {
        return c;
    }
};
verified unsigned through(const Base& b)
    ensures (result == 300u)
{
    return b.f(300u);
}
} // namespace
CPP

# An override the unit defines after the call is one the call may run.
refuse late_override \
    "verified function 'through' has a body this implementation cannot state as a value: its call to 'Base::f' is dispatched on the object's dynamic type and may run 'Late::f', which is not verified (SPEC.md CLASS-016)" \
    "'Late::f' overrides verified function 'Base::f' and is not verified" <<'CPP'
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f() const
        ensures (result >= 1u)
    {
        return 1u;
    }
};
verified unsigned through(const Base& b)
    ensures (result >= 1u)
{
    return b.f();
}
} // namespace

namespace {
struct Late final : Base {
    unsigned f() const override {
        return 0u;
    }
};
} // namespace
CPP

# SPEC: CLASS-006, DEFINEDBEHAVIOR-017
# Calls that name their target.

# A downcast to a final class would bind the call to its override, whatever
# the object is.
refuse downcast \
    "verified function 'through' has a body this implementation cannot state as a value: a cast from 'const Base' to 'const Derived' at line 27, a downcast of an object that may be a base subobject of an object of any class deriving from its own: its dynamic type, which the cast requires to be the target class or one deriving from it, is not known here (SPEC.md DEFINEDBEHAVIOR-017)" <<'CPP'
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f() const
        ensures (result >= 1u)
    {
        return 1u;
    }
};
struct Derived final : Base {
    verified unsigned f() const override
        ensures (result == 9u)
    {
        return 9u;
    }
};
struct Other final : Base {
    verified unsigned f() const override
        ensures (result == 5u)
    {
        return 5u;
    }
};
verified unsigned through(const Base& b)
    ensures (result == 9u)
{
    return static_cast<const Derived&>(b).f();
}
} // namespace
CPP

# A qualified call runs the function it names, never the override.
refuse qualified_call \
    "return path 'Derived::g path 1' does not satisfy its contract" <<'CPP'
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f() const
        ensures (result >= 1u)
    {
        return 1u;
    }
};
struct Derived final : Base {
    verified unsigned f() const override
        ensures (result == 9u)
    {
        return 9u;
    }
    verified unsigned g() const
        ensures (result == 9u)
    {
        return Base::f();
    }
};
} // namespace
CPP

# A function of another parameter type hides the base's and does not override
# it.
refuse hiding_function \
    "return path 'through path 1' does not satisfy its contract" <<'CPP'
namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f(unsigned x) const
        expects (x < 100u)
        ensures (result == x)
    {
        return x;
    }
};
struct Derived final : Base {
    verified unsigned f(int x) const
        expects (x >= 0 && x < 100)
        ensures (result == 50u)
    {
        return 50u;
    }
};
verified unsigned through(const Base& b)
    ensures (result == 50u)
{
    return b.f(3u);
}
} // namespace
CPP

# SPEC: CONTRACT-014, CONTRACTCOMP-002, CLASS-006, CLASS-016, CLASS-017
# The true claims: each default argument from the static type of the call, an
# override binding by position, a converted argument, a middle class's final
# override, a qualified call and a hiding function, each value printed as it
# runs and again by the erased program.
cat > "$run/accepted.cpp" <<'CPP'
#include <cstdio>

namespace {
struct Base {
    virtual ~Base() = default;
    virtual verified unsigned f(unsigned x = 1u) const
        expects (x < 100u)
        ensures (result == x + 1u)
    {
        return x + 1u;
    }
    virtual verified unsigned pair(unsigned a, unsigned b) const
        expects (a < 100u && b < 100u)
        ensures (result == a * 2u + b) = 0;
    virtual verified unsigned narrow(unsigned char c) const
        ensures (result == c)
    {
        return c;
    }
    virtual verified unsigned g(unsigned x) const
        expects (x < 100u)
        ensures (result == x)
    {
        return x;
    }
};
struct Derived final : Base {
    verified unsigned f(unsigned x = 5u) const override
        expects (x < 100u)
        ensures (result == x + 1u)
    {
        return x + 1u;
    }
    verified unsigned pair(unsigned b, unsigned a) const override
        expects (a < 100u && b < 100u)
        ensures (result == b * 2u + a)
    {
        return b * 2u + a;
    }
    verified unsigned narrow(const unsigned char c) const override
        ensures (result == c)
    {
        return c;
    }
    verified unsigned g(int x) const
        expects (x >= 0 && x < 100)
        ensures (result == 50u)
    {
        return 50u;
    }
    verified unsigned qualified() const
        ensures (result == 8u)
    {
        return Base::f(7u);
    }
};

struct Shape {
    virtual ~Shape() = default;
    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};
struct Square : Shape {
    verified unsigned sides() const final
        ensures (result == 4u)
    {
        return 4u;
    }
};
struct Tile final : Square {
};

verified unsigned through(const Base& b)
    ensures (result == 2u + 7u + 44u + 3u)
{
    return b.f() + b.pair(3u, 1u) + b.narrow(300u) + b.g(3u);
}
verified unsigned direct(const Derived& d)
    ensures (result == 6u + 50u + 8u)
{
    return d.f() + d.g(3) + d.qualified();
}
verified unsigned square(const Square& s)
    ensures (result == 4u)
{
    return s.sides();
}
} // namespace

int main() {
    const Derived d;
    const Tile t;
    std::printf("%u %u %u\n", through(d), direct(d), square(t));
    return through(d) == 56u && direct(d) == 64u && square(t) == 4u ? 0 : 1;
}
CPP
expected='56 64 4'
for standard in c++17 c++20; do
    log="$run/accepted.$standard.log"
    "$CPPL" "-std=$standard" --cppl-trust-report "--cppl-emit-projection=$run/accepted.$standard.runtime.cpp" \
        "$run/accepted.cpp" -o "$run/accepted.$standard" > "$log" 2>&1 ||
        fail "the true claims were refused in $standard" "$log"
    grep -Eq '^Function contracts proven: +12$' "$log" ||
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

echo 'dispatched calls claimed past their static type, parameters or overrides are refused; true claims hold'
