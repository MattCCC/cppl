// SPEC: EXPR-024, EXPR-025, EXPR-031, COVERAGE-005, CONSTRUCT-064
// The claims of `fixtures/written_types.cpp` as a reader would have them that
// took an expression standing in a type, a qualifier or a template argument
// list for the operand of the construct that writes it. Each is false where
// the program runs, and `negative/written_types.sh` refuses each where it is
// written.

template <int N, class T>
using Pick = T;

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
        ensures (v == n) : v(n) {}
};

struct Row {
    int v;
};

enum class Level { low, high };

type Positive = int where (self > 0);

verified int kept(int v)
    ensures (result == v)
{
    return v;
}

verified int converted(int x, int y)
    ensures (result == x)
{
    return static_cast<decltype(x)>(y);
}

verified int converted_by_an_alias(int y)
    ensures (result == 7)
{
    return (Pick<7, int>)y;
}

verified int converted_functionally(int x, int y)
    ensures (result == x)
{
    return decltype(x)(y);
}

verified int written_through(int n)
    ensures (result == n)
{
    Cell x;
    Cell y;
    static_cast<decltype(x)&&>(y).set(n);
    return x.v;
}

verified int left_alone(int n)
    ensures (result == 0)
{
    Cell x;
    Cell y;
    static_cast<decltype(x)&&>(y).set(n);
    return y.v;
}

verified int constructed(Made made, int y)
    ensures (result == made.v)
{
    Made first = decltype(made)(y);
    return first.v;
}

verified int zero_of_a_name(int x)
    ensures (result == x)
{
    return decltype(x)();
}

verified bool zero_truth(bool x)
    ensures (result == x)
{
    return decltype(x)();
}

verified Level lowest(Level x)
    ensures (result == x)
{
    return decltype(x)();
}

template <class T>
verified T zero_of_a_parameter(T x)
    ensures (result == x)
{
    return T();
}

verified int zero_of_a_literal()
    ensures (result == 7)
{
    const int n = decltype(7)();
    return n;
}

law zero_is_the_name(int x) proves (decltype(x)() == x);

pure int zero_beside(int x) {
    return decltype(x)();
}

law zero_beside_is_the_name(int x) proves (zero_beside(x) == x);

verified int initialized(int x)
    ensures (result == x)
{
    int y = decltype(x)();
    return y;
}

verified int initialized_by_a_list(int x)
    ensures (result == x)
{
    int y{decltype(x)()};
    return y;
}

verified int assigned(int x)
    ensures (result == x)
{
    int y = 1;
    y = decltype(x)();
    return y;
}

verified int passed(int x)
    ensures (result == x)
{
    return kept(decltype(x)());
}

verified int added(int x)
    expects (x < 100)
    ensures (result == x + 1)
{
    return decltype(x)() + 1;
}

verified int chosen(int x)
    expects (x != 0)
    ensures (result == 1)
{
    if (decltype(x)()) {
        return 1;
    }
    return 2;
}

verified int selected(int x, bool c)
    ensures (result == (c ? x : 0))
{
    return c ? decltype(x)() : 0;
}

verified int switched(int x)
    expects (x == 1)
    ensures (result == 1)
{
    switch (decltype(x)()) {
        case 1:
            return 1;
        default:
            return 0;
    }
}

verified int listed(int x)
    ensures (result == x)
{
    Row row{decltype(x)()};
    return row.v;
}

verified int listed_in_an_array(int x)
    ensures (result == x)
{
    int a[1] = {decltype(x)()};
    return a[0];
}

verified int indexed(int i)
    expects (i == 1)
    ensures (result == 4)
{
    int a[2] = {3, 4};
    return a[decltype(i)()];
}

verified int captured(int x)
    ensures (result == x)
{
    const auto get = [v = decltype(x)()] { return v; };
    return get();
}

verified Positive refined(int x)
    expects (x > 0)
{
    return decltype(x)();
}

struct Holder {
    int a;

    verified Holder(int x)
        ensures (a == x) : a(decltype(x)()) {}
};

struct Derived {
    int own = 6;

    verified int read() const
        ensures (result == own)
    {
        return own;
    }

    verified int of_this(Derived other) const
        ensures (result == other.own)
    {
        return decltype(other)::own;
    }

    verified int called_on_this(Derived other) const
        ensures (result == other.own)
    {
        return decltype(other)::read();
    }

    verified int bound_to_this(Derived other) const
        ensures (result == other.own)
    {
        const int& r = decltype(other)::own;
        return r;
    }

    verified void assign(Derived other, int n)
        ensures (own == old(own))
    {
        decltype(other)::own = n;
    }
};

verified int emptied(int x)
    ensures (result == x)
{
    return decltype(x){};
}

verified int accumulated(int x)
    expects (x > 0)
    ensures (result == x)
{
    int n = 0;
    n += decltype(x)();
    return n;
}

verified long long zero_widened(int x)
    ensures (result == x)
{
    return decltype(x)();
}

verified int zero_within_a_closure(int x)
    ensures (result == x)
{
    const auto zero = [](int v) { return decltype(v)(); };
    return zero(x);
}

int main() {
    return zero_of_a_parameter(3);
}
