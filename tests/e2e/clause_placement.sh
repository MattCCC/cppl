#!/usr/bin/env bash
# Contract clauses on every function declarator form (SPEC.md CONTRACT-003,
# CONTRACT-005, CONTRACT-024, WORD-015, D.5; GRAMMAR.md 6, 7): each form is
# verified end to end in every standard it is C++ in, or refused by name.
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/clause-placement.XXXXXX")

# Accepted in each listed standard with no unresolved obligation, and the
# program it compiles to exits with 0.
accept() {
    local name="$1"
    shift
    cat > "$run/$name.cpp"
    for standard in "$@"; do
        if ! "$CPPL" "-std=$standard" "$run/$name.cpp" -o "$run/$name.$standard" --cppl-trust-report \
            > "$run/$name.$standard.log" 2>&1; then
            echo "$name was refused ($standard)" >&2
            cat "$run/$name.$standard.log" >&2
            exit 1
        fi
        if ! grep -Eq '^Unresolved obligations: +0$' "$run/$name.$standard.log"; then
            echo "$name left an obligation unresolved ($standard)" >&2
            cat "$run/$name.$standard.log" >&2
            exit 1
        fi
        "$run/$name.$standard"
    done
}

# Refused in C++20 with exactly one error, at POSITION, whose line holds TEXT.
reject() {
    local name="$1" position="$2" text="$3"
    cat > "$run/$name.cpp"
    if "$CPPL" -std=c++20 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "$name was accepted" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if [ "$(grep -c 'error' "$run/$name.log")" != 1 ] ||
        ! grep -F -- "$name.cpp:$position: error" "$run/$name.log" | { grep -Fq -- "$text" && cat > /dev/null; }; then
        echo "$name was not refused once at $position for: $text" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# Trailing return types, noexcept, attributes before the declaration and after
# the parameters, default arguments, member qualifiers and ref-qualifiers,
# static members, member templates, constexpr, conversion functions, operators,
# overriding and a plain friend declaration of a verified function, each with
# repeated clauses.
accept declarators c++17 c++20 c++23 <<'CPP'
verified auto trailing(int x) -> int
    expects (x > 0)
    expects (x < 100)
    ensures (result > 1)
{
    return x + 1;
}

verified int quiet(int x) noexcept
    expects (x >= 0)
    expects (x < 100)
    ensures (result == x + 1)
{
    return x + 1;
}

verified auto both(int x) noexcept -> int
    expects (x >= 0)
    expects (x < 100)
    ensures (result >= 1)
    ensures (result == x + 1)
{
    return x + 1;
}

[[nodiscard]] verified int marked(int x)
    expects (x >= 0)
    expects (x < 100)
    ensures (result >= 1)
{
    return x + 1;
}

verified int attributed(int x) [[gnu::const]]
    expects (x >= 0)
    expects (x < 100)
    ensures (result == x)
{
    return x;
}

verified int defaulted(int x = 3)
    expects (x >= 0)
    expects (x < 100)
    ensures (result == x + 1)
{
    return x + 1;
}

constexpr verified int folded(int x)
    expects (x >= 0)
    expects (x < 100)
    ensures (result == x + 2)
{
    return x + 2;
}

struct Gauge {
    int level;

    verified int read() const
        expects (level >= 0)
        expects (level < 100)
        ensures (result == level)
    {
        return level;
    }

    verified int moved() &&
        expects (level >= 0)
        ensures (result == level)
    {
        return level;
    }

    verified int held() const &
        expects (level >= 0)
        ensures (result == level)
    {
        return level;
    }

    verified explicit operator int() const
        expects (level >= 0)
        ensures (result == level)
    {
        return level;
    }

    verified bool operator<(const Gauge& other) const
        expects (level >= 0)
        expects (other.level >= 0)
        ensures (result == (level < other.level))
    {
        return level < other.level;
    }

    static verified int twice(int x)
        expects (x >= 0)
        expects (x < 1000)
        ensures (result == 2 * x)
    {
        return 2 * x;
    }
};

struct Base {
    virtual ~Base() = default;
    verified virtual int value(int x) const
        expects (x >= 0)
        expects (x < 10)
        ensures (result >= 0)
    {
        return x;
    }
};

struct Derived final : Base {
    verified int value(int x) const override
        expects (x >= 0)
        ensures (result >= 0)
        ensures (result == x)
    {
        return x;
    }
};

class Box {
    int content = 1;

  public:
    friend int peek(const Box& box, int extra);
};

verified int peek(const Box& box, int extra)
    expects (extra >= 0)
    expects (extra < 10)
    ensures (result == extra)
{
    return extra;
}

int main() {
    Gauge gauge{3};
    const int total = trailing(1) + quiet(2) + both(3) + marked(4) + attributed(5) + defaulted() + folded(4) +
                      gauge.read() + Gauge{4}.moved() + gauge.held() + static_cast<int>(gauge) +
                      (gauge < Gauge{5} ? 1 : 0) + Gauge::twice(2) + Derived{}.value(2) + peek(Box{}, 1);
    return total == 50 ? 0 : 1;
}
CPP

# A constrained template, its requires-clause after `noexcept` and the
# trailing return type and before the clauses (C++20 and later).
accept constrained c++20 c++23 <<'CPP'
#include <concepts>

template <class T>
verified auto ordered(T x) noexcept -> T
    requires std::integral<T>
    expects (x >= 0)
    expects (x < 100)
    ensures (result >= 1)
    ensures (result == x + 1)
{
    return x + 1;
}

template <class T>
    requires std::integral<T>
verified T leading(T x)
    expects (x >= 0)
    expects (x < 100)
    ensures (result == x)
{
    return x;
}

int main() {
    return ordered(1) + leading(2) == 4 ? 0 : 1;
}
CPP

# SPEC: D.5, CONTRACT-005. A friend declaration redeclares a function of the
# enclosing namespace and only grants it access; `verified` on it, before or
# after `friend`, is refused by name.
reject friend_after 3:12 "'verified' is applied to a friend declaration" <<'CPP'
class Box {
  public:
    friend verified int peek(int extra)
        expects (extra >= 0)
        ensures (result >= 0);
};
CPP
reject friend_before 3:5 "'verified' is applied to a friend declaration" <<'CPP'
class Box {
  public:
    verified friend int peek(int extra);
};
CPP

# A verified member template, with repeated clauses.
accept member_template c++17 c++20 c++23 <<'CPP'
struct Counter {
    int level;

    template <class T>
    verified T shifted(T x) const
        expects (x >= 0)
        expects (x < 100)
        ensures (result == x + 1)
    {
        return x + 1;
    }
};

int main() {
    const Counter counter{1};
    return counter.shifted(3) == 4 ? 0 : 1;
}
CPP

# SPEC: ERASE-019. A clause that reads an object of a class with a member
# template may instantiate it where the program run does not.
reject member_template_read 6:37 "a member template of 'Counter'" <<'CPP'
struct Counter {
    int level;

    verified bool before(const Counter& other) const
        expects (level >= 0)
        ensures (result == (level < other.level))
    {
        return level < other.level;
    }

    template <class T>
    T shifted(T x) const {
        return x + 1;
    }
};
CPP

# A function declared at block scope is not verified here.
reject local_declaration 2:5 "'verified' is applied outside namespace scope" <<'CPP'
int outer() {
    verified int local(int x)
        expects (x >= 0)
        ensures (result >= 0);
    return local(1);
}
CPP

# The clauses come after the whole declarator: a requires-clause or a trailing
# return type after them is refused, naming what follows the clauses.
reject requires_after_clauses 6:5 "'requires' cannot follow the clauses of verified function 'late'" <<'CPP'
#include <concepts>

template <class T>
verified T late(T x)
    expects (x >= 0)
    requires std::integral<T>
    ensures (result == x)
{
    return x;
}
CPP
reject arrow_after_clauses 3:5 "'->' cannot follow the clauses of verified function 'arrow'" <<'CPP'
verified auto arrow(int x)
    expects (x >= 0)
    -> int
{
    return x;
}
CPP

echo "clause placement tests passed"
