#!/usr/bin/env bash
# SPEC: COVERAGE-029, CONSTRUCT-065, CONSTRUCT-074, EXPR-024, EXPR-025,
# DEFINEDBEHAVIOR-017, EXCEPT-001, ABI-001
set -euo pipefail
mkdir -p "$3"
cd "$(mktemp -d "$3/rtti.XXXXXX")"

cat > classes.hpp <<'CPP'
#include <typeinfo>
struct Shape { virtual ~Shape() = default; };
struct Edge { virtual ~Edge() = default; };
struct Square final : Shape, Edge { unsigned side; };
struct Circle final : Shape { unsigned radius; };
using Box = Square;
CPP

cat > checked.cpp <<'CPP'
#include "classes.hpp"
verified bool exact(Square item)
    ensures (result)
{
    return typeid(static_cast<const Shape&>(item)) == typeid(Box);
}

verified bool different(Square item)
    ensures (!result)
{
    return typeid(item) == typeid(Circle);
}

verified bool down(Square item)
    ensures (result)
{
    return dynamic_cast<const Square*>(static_cast<const Shape*>(&item)) != nullptr;
}

verified bool miss(Circle item)
    ensures (!result)
{
    if (nullptr == dynamic_cast<const Square*>(&static_cast<const Shape&>(item)))
        return false;
    return true;
}

verified bool cross(Square item)
    ensures (result)
{
    return dynamic_cast<const Edge*>(&static_cast<const Shape&>(item)) != nullptr;
}

verified bool complete(Circle item)
    ensures (result)
{
    return dynamic_cast<void*>(&item) != nullptr;
}

verified bool absent()
    ensures (result)
{
    return dynamic_cast<const Square*>(static_cast<const Shape*>(nullptr)) == nullptr;
}
CPP

# A native translation unit consumes the erased functions. Exercise the
# exception paths and the non-evaluated operand of typeid as ordinary C++.
cat > caller.cpp <<'CPP'
#include "classes.hpp"
bool exact(Square);
bool different(Square);
bool down(Square);
bool miss(Circle);
bool cross(Square);
bool complete(Circle);
bool absent();
int main() {
    Square square{};
    Circle circle{};
    if (!exact(square) || different(square) || !down(square) || miss(circle) ||
        !cross(square) || !complete(circle) || !absent()) return 1;
    int n = 0;
    (void)typeid(++n);
    if (n != 0) return 2;
    const Shape* p = &circle;
    try {
        (void)dynamic_cast<const Square&>(*p);
        return 3;
    } catch (const std::bad_cast&) {}
    p = nullptr;
    try {
        (void)typeid(*p);
        return 4;
    } catch (const std::bad_typeid&) {}
}
CPP

# A derived-to-base dynamic_cast needs no runtime type lookup. Clang
# accepts it with RTTI disabled, even in a unit with a checked contract.
cat > upcast.cpp <<'CPP'
#include "classes.hpp"
verified bool up(Square item)
    ensures (result)
{
    return dynamic_cast<const Edge*>(&item) != nullptr;
}
int main() {
    Square square{};
    return up(square) ? 0 : 1;
}
CPP

cat > wrong.cpp <<'CPP'
#include "classes.hpp"
verified bool wrong_target(Circle item)
    ensures (result)
{
    return dynamic_cast<const Square*>(static_cast<const Shape*>(&item)) != nullptr;
}
verified bool wrong_identity(Square item)
    ensures (!result)
{
    return typeid(item) == typeid(Square);
}
CPP

cat > unsupported.cpp <<'CPP'
#include "classes.hpp"
verified bool unknown(const Shape& item)
    ensures (result)
{
    return dynamic_cast<const Square*>(&item) != nullptr;
}
verified bool pointer_type(Square item)
    ensures (result)
{
    return typeid(item) == typeid(Square*);
}
verified bool array_type(Square item)
    ensures (result)
{
    return typeid(item) == typeid(Square[2]);
}
struct Redirect final : Shape {
    unsigned side;
    Shape* operator&() noexcept { return nullptr; }
};
verified bool overloaded_address(Redirect item)
    ensures (result)
{
    return dynamic_cast<Redirect*>(&item) != nullptr;
}
verified bool dereference(const Shape* item)
    ensures (result)
{
    return typeid(*item) == typeid(Square);
}
struct Hidden final : private Shape {
    unsigned number;
    friend bool inaccessible(Hidden);
};
verified bool inaccessible(Hidden item)
    ensures (result)
{
    return dynamic_cast<const Hidden*>(static_cast<const Shape*>(&item)) != nullptr;
}
CPP

for standard in c++17 c++20 c++23 c++26; do
    "$4" "-std=$standard" -c caller.cpp -o caller.o
    "$1" "-std=$standard" -frtti --cppl-trust-report --cppl-emit-projection=runtime.cpp \
        checked.cpp caller.o -o program > report
    grep -Eq '^Function contracts proven: +7$' report
    grep -Eq '^Assumption-free claims: +7$' report
    grep -Fq 'dynamic_cast<const Edge*>' runtime.cpp
    grep -Fq 'typeid(Box)' runtime.cpp
    ./program
    "$4" "-std=$standard" -O2 runtime.cpp caller.o -o erased
    ./erased
    "$1" "-std=$standard" -fno-rtti --cppl-trust-report --cppl-emit-projection=upcast.runtime.cpp \
        upcast.cpp -o upcast > upcast.report
    grep -Eq '^Function contracts proven: +1$' upcast.report
    ./upcast
    "$4" "-std=$standard" -fno-rtti -O2 upcast.runtime.cpp -o upcast.erased
    ./upcast.erased
    for test in wrong unsupported disabled; do
        source="$test.cpp"
        flags=(-frtti)
        if [ "$test" = disabled ]; then
            source=checked.cpp
            flags=(-fno-rtti)
        fi
        status=0
        "$1" "-std=$standard" "${flags[@]}" -c "$source" --cppl-trust-report -o "$test.o" > "$test.log" 2>&1 || status=$?
        if [ "$status" -ne 1 ] || [ -f "$test.o" ] || grep -qE 'PROVEN|C\+\+L Trust Report' "$test.log"; then
            cat "$test.log" >&2
            exit 1
        fi
    done
    for name in wrong_target wrong_identity; do
        grep -F "verified function '$name' does not satisfy its contract" wrong.log
    done
    for name in unknown inaccessible overloaded_address; do
        grep -E "$name.*dynamic_cast" unsupported.log
    done
    for name in pointer_type array_type dereference; do
        grep -E "$name.*typeid" unsupported.log
    done
    grep -Ei 'rtti|typeid|dynamic_cast' disabled.log
done
