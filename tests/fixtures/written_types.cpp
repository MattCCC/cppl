// SPEC: EXPR-024, EXPR-025, EXPR-031, COVERAGE-005, CONSTRUCT-064
// Expressions that stand in a type, a qualifier or a template argument list
// form that type, name or argument, and are no operand of the construct that
// writes it. Each contract states what C++ gives, and the program checks it
// where it runs. `negative/written_types_claims.cpp` states what a reader
// that took the expression for the operand would give, and
// `negative/written_types.sh` refuses each of those claims.

#include <cstdio>

template <int N, class T> using Pick = T;

struct Cell {
    int v = 0;

    verified void set(int n)
        ensures (v == n)
    {
        v = n;
    }
};

struct Made {
    int v;

    verified Made(int n)
        ensures (v == n)
        : v(n)
    {}
};

enum class Level { low, high };

// A cast converts its operand, however its type is written.
verified int converted(int x, int y)
    ensures (result == y)
{
    return static_cast<decltype(x)>(y);
}

verified int converted_by_an_alias(int y)
    ensures (result == y)
{
    return (Pick<7, int>)y;
}

verified int converted_functionally(int x, int y)
    ensures (result == y)
{
    return decltype(x)(y);
}

verified long long widened(long long x, int y)
    ensures (result == y)
{
    return static_cast<decltype(x)>(y);
}

// A cast to a reference designates its operand.
verified int written_through(int n)
    ensures (result == n)
{
    Cell x;
    Cell y;
    static_cast<decltype(x)&&>(y).set(n);
    return x.v == 0 ? y.v : 0;
}

// A constructor's argument follows the type it makes.
verified int constructed(Made made, int y)
    ensures (result == y)
{
    Made first = decltype(made)(y);
    Made second = Pick<7, Made>(first.v);
    return second.v;
}

// `T()` is the zero of a scalar type.
verified int zero()
    ensures (result == 0)
{
    return int();
}

verified int zero_of_a_name(int x)
    ensures (result == 0)
{
    return decltype(x)();
}

verified int zero_of_an_alias()
    ensures (result == 0)
{
    return Pick<7, int>();
}

verified bool zero_truth(bool x)
    ensures (!result)
{
    return decltype(x)();
}

verified Level lowest(Level x)
    ensures (result == Level::low)
{
    return decltype(x)();
}

template <class T>
verified T zero_of_a_parameter(T x)
    ensures (result == 0)
{
    return T();
}

law zero_is_neutral(int x)
    expects (x < 100)
    proves (x + decltype(x)() == x);

// It is so wherever a value stands.
verified int added(int x)
    ensures (result == x)
{
    return x + decltype(x)();
}

verified int chosen(int x)
    ensures (result == 2)
{
    if (decltype(x)()) {
        return 1;
    }
    return decltype(x)() ? 1 : 2;
}

verified int indexed(int i)
    ensures (result == 3)
{
    int a[2] = {3, 4};
    return a[decltype(i)()];
}

verified int initialized(int x)
    ensures (result == 0)
{
    int y{decltype(x)()};
    int z = decltype(x)();
    z = decltype(x)();
    return y + z;
}

verified int captured(int x)
    ensures (result == 0)
{
    const auto get = [v = decltype(x)()] {
        return v;
    };
    return get();
}

// The type a closure returns is no part of what it returns.
verified int returned_by_a_closure(int x, int y)
    ensures (result == y)
{
    return [](int a) -> decltype(x) {
        return a;
    }(y);
}

// A declaration is initialized by its initializer, and only by it.
verified int declared(int x, int y)
    ensures (result == y)
{
    decltype(x) first = y;
    Pick<7, int> second = first;
    return second;
}

struct Holder {
    Pick<7, int> m;
    decltype(7) n = 4;
};

verified int member_defaults()
    ensures (result == 4)
{
    Holder holder{};
    return holder.m + holder.n;
}

// A qualifier names a member of its class, of the object before it or of the
// implicit one.
struct Base {
    int b = 5;
};

struct Derived : Base {
    int own = 6;

    verified int read() const
        ensures (result == own)
    {
        return own;
    }

    verified int of_this(Derived other) const
        ensures (result == own)
    {
        return decltype(other)::own;
    }

    verified int called_on_this(Derived other) const
        ensures (result == own)
    {
        return decltype(other)::read();
    }

    verified int of_the_base() const
        ensures (result == b)
    {
        return Base::b;
    }

    verified int of_the_other(Derived other) const
        ensures (result == other.own)
    {
        return other.Derived::own;
    }

    verified void assign(Derived other, int n)
        ensures (own == n && b == old(b))
    {
        decltype(other)::own = n;
    }
};

int main() {
    Derived mine;
    Derived other;
    other.own = 8;
    other.b = 9;
    std::printf("%d %d %d %lld %d %d\n", converted(1, 2), converted_by_an_alias(3), converted_functionally(4, 5),
                widened(6, 7), written_through(8), constructed(Made(9), 10));
    std::printf("%d %d %d %d %d %d\n", zero(), zero_of_a_name(1), zero_of_an_alias(), zero_truth(true) ? 1 : 0,
                static_cast<int>(lowest(Level::high)), zero_of_a_parameter(2));
    std::printf("%d %d %d %d %d %d\n", added(3), chosen(4), indexed(1), initialized(5), captured(6),
                returned_by_a_closure(7, 8));
    std::printf("%d %d %d %d %d %d\n", declared(9, 10), member_defaults(), mine.of_this(other),
                mine.called_on_this(other), mine.of_the_base(), mine.of_the_other(other));
    mine.assign(other, 11);
    std::printf("%d %d %d\n", mine.own, mine.b, other.own);
    return 0;
}
