// Refused twin of fixtures/member_forms_cxx23.cpp (tests/negative/refused_twins.sh):
// the same program, except that through_operators subtracts x where the
// fixture subtracts y.
//
// C++23 member function forms (SPEC.md CLASS-003, CLASS-012, CONSTRUCT-056,
// CONSTRUCT-061).
//
// A static call operator or subscript, `static operator()` and
// `static operator[]`, is a static member function: written on an object,
// `Twice{}(x)` or `next[i]`, it is the call `Twice::operator()(x)` its class
// names, with its own arguments, and the object C++ evaluates and discards is
// one whose evaluation does nothing -- a variable, a parameter or a temporary
// of an empty class. A member function with an explicit object parameter,
// `this Counter& self`, is a function whose first parameter is its object:
// `c.bump()` passes `c` there, by reference or by value as the parameter
// says, and the contract reads the object through the parameter's name.
// Nothing here changes the program: the classes erase to themselves.
//
// The refusals, each with its exact diagnostic, are in
// negative/member_forms.sh.
#include <cstdio>

// SPEC: CONSTRUCT-061, CLASS-012
struct Twice {
    static verified unsigned operator()(unsigned x)
        expects (x < 1000u)
        ensures (result == x + x)
    {
        return x + x;
    }
};

// Two parameters: the arguments stand at their own positions, past the object.
struct Difference {
    static verified unsigned operator()(unsigned a, unsigned b)
        expects (b <= a)
        ensures (result == a - b)
    {
        return a - b;
    }
};

// SPEC: CONSTRUCT-056
struct Successor {
    static verified unsigned operator[](unsigned i)
        expects (i < 1000u)
        ensures (result == i + 1u)
    {
        return i + 1u;
    }
};

// A reference parameter the operator writes.
struct Store {
    static verified void operator()(unsigned& out, unsigned value)
        ensures (out == value)
    {
        out = value;
    }
};

// A default argument fills the parameter past the last one written.
struct Offset {
    static verified unsigned operator()(unsigned x, unsigned by = 7u)
        expects (x < 1000u && by < 1000u)
        ensures (result == x + by)
    {
        return x + by;
    }
};

// A pure static operator, verified through its definition.
struct Add {
    pure static unsigned operator()(unsigned a, unsigned b) {
        return a + b;
    }
};

verified unsigned through_operators(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == x + x + x + y + 1u + x + 7u + y + y)
{
    unsigned stored = 0u;
    Store{}(stored, x);
    return Twice{}(x) + Difference{}(x + y, x) + Successor{}[y] + Offset{}(stored) + Twice::operator()(y);
}

verified unsigned through_named(Twice twice, Successor next, Add add, unsigned x)
    expects (x < 100u)
    ensures (result == x + x + x + 1u + x + 3u)
{
    return twice(x) + next[x] + add(x, 3u);
}

// SPEC: CLASS-003
struct Counter {
    unsigned count;

    verified void bump(this Counter& self)
        expects (self.count < 100u)
        ensures (self.count == old(self.count) + 1u)
    {
        ++self.count;
    }

    verified void set(this Counter& self, unsigned value)
        ensures (self.count == value)
    {
        self.count = value;
    }

    verified unsigned get(this const Counter& self)
        ensures (result == self.count)
    {
        return self.count;
    }

    // By value and alone: the call copies its object, and the copy is the
    // parameter.
    verified unsigned value(this Counter self)
        ensures (result == self.count)
    {
        return self.count;
    }

    verified unsigned plus(this Counter self, unsigned k)
        expects (self.count < 1000u && k < 1000u)
        ensures (result == self.count + k)
    {
        return self.count + k;
    }

    // An explicit object member calls another through its parameter.
    verified unsigned doubled(this const Counter& self)
        expects (self.count < 1000u)
        ensures (result == self.count + self.count)
    {
        return self.get() + self.get();
    }

    // An implicit object member calls one through its own object.
    verified unsigned tripled() const
        expects (count < 1000u)
        ensures (result == count + count + count)
    {
        return get() + this->get() + (*this).get();
    }
};

verified unsigned counted(unsigned start)
    expects (start < 50u)
    ensures (result == start + 2u + 2u + (start + 2u) + (start + 2u))
{
    Counter c{0u};
    c.set(start + 1u);
    c.bump();
    return c.plus(2u) + c.doubled();
}

// The object a pointer parameter designates, under the capability to read and
// write it.
verified unsigned through_pointer(Counter* p, unsigned v)
    expects (readable(p) && writable(p))
    ensures (result == v)
{
    p->set(v);
    return p->get();
}

verified unsigned by_value(unsigned v)
    expects (v < 100u)
    ensures (result == v + 2u + v)
{
    const Counter c{v};
    return c.plus(2u) + c.value();
}

int main() {
    Twice twice{};
    Successor next{};
    const Add add{};
    std::printf("%u %u %u\n", through_operators(3u, 4u), through_named(twice, next, add, 5u), counted(6u));
    Counter c{4u};
    const unsigned through = through_pointer(&c, 9u);
    std::printf("%u %u %u\n", through, c.tripled(), by_value(3u));
    return 0;
}
