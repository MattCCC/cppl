// SPEC: UNSAFE-003, UNSAFE-005, VERIFIED-042
// TRUST.md TCB-UNSAFE-004
//
// Every way a call runs its callee's unsafe block. Each contract claims that
// storage the caller hands to nobody keeps its value, and each is false of the
// global `counter` behind `r`, which every one of those blocks writes.
#include <array>
#include <vector>

namespace {
unsigned counter = 0;
} // namespace

verified void tick()
    ensures (true)
{
    unsafe {
        ++counter;
    }
}

verified unsigned draw()
    ensures (result < 4u)
{
    unsafe {
        ++counter;
    }
    return 1u;
}

verified bool flag()
    ensures (true)
{
    unsafe {
        ++counter;
    }
    return false;
}

verified void relay()
    ensures (true)
{
    tick();
}

template <typename T>
verified void tock(T x)
    ensures (true)
{
    unsafe {
        counter += x;
    }
}

struct Gauge {
    unsigned value;
    verified operator unsigned() const
        ensures (true)
    {
        unsafe {
            ++counter;
        }
        return value;
    }
};

verified unsigned operator+(const Gauge a, const Gauge b)
    ensures (true)
{
    unsafe {
        ++counter;
    }
    return a.value ^ b.value;
}

struct Entry {
    unsigned value;
    verified Entry()
        ensures (value == 1u)
        : value(1u)
    {
        unsafe {
            ++counter;
        }
        value = 1u;
    }
};

struct Exit {
    unsigned value = 1u;
    verified ~Exit()
        ensures (true)
    {
        unsafe {
            ++counter;
        }
    }
};

struct Holder {
    Exit exit;
    unsigned value = 0u;
};

struct Pair {
    unsigned first;
    unsigned second;
};

verified void in_a_statement(unsigned& r)
    ensures (r == old(r))
{
    tick();
}

verified void through_another_function(unsigned& r)
    ensures (r == old(r))
{
    relay();
}

verified void in_an_initializer(unsigned& r)
    ensures (r == old(r))
{
    const unsigned x = draw();
    if (x == 9u) {
        return;
    }
}

verified unsigned in_a_return(unsigned& r)
    ensures (r == old(r))
{
    return draw();
}

verified void inside_an_expression(unsigned& r)
    ensures (r == old(r))
{
    const unsigned x = draw() + 1u;
    if (x == 9u) {
        return;
    }
}

// C++ reads `r` before or after the call, as it likes.
verified unsigned beside_a_read(unsigned& r)
    ensures (result == 0u)
{
    return r - (tick(), r);
}

verified void in_a_condition(unsigned& r)
    ensures (r == old(r))
{
    if (flag()) {
        return;
    }
}

verified bool in_a_selected_operand(unsigned& r)
    ensures (r == old(r))
{
    return r == 7u && flag();
}

verified void in_the_condition_of_a_loop(unsigned& r)
    ensures (r == old(r))
{
    unsigned i = 0u;
    while (i < 2u && draw() != 3u)
        invariant (i <= 2u)
        decreases (2u - i)
    {
        ++i;
    }
}

verified void in_the_body_of_a_loop(unsigned& r)
    ensures (r == old(r))
{
    for (unsigned i = 0u; i < 4u; ++i)
        invariant (i <= 4u)
        decreases (4u - i)
    {
        tick();
    }
}

verified void in_a_range(unsigned& r)
    ensures (r == old(r))
{
    const std::array<unsigned, 2> a{1u, 2u};
    for (const unsigned x : a)
        invariant (true)
    {
        if (x < 9u) {
            tick();
        }
    }
}

verified unsigned pass(unsigned x = draw())
    ensures (result == x)
{
    return x;
}

verified void in_a_default_argument(unsigned& r)
    ensures (r == old(r))
{
    const unsigned y = pass();
    if (y == 9u) {
        return;
    }
}

verified void in_a_constructor(unsigned& r)
    ensures (r == old(r))
{
    const Entry entry;
    if (entry.value == 9u) {
        return;
    }
}

struct Beside {
    Entry entry;
    unsigned value;
    verified explicit Beside(const unsigned& r)
        ensures (value == old(r))
        : entry(), value(r)
    {}
};

verified void in_a_destructor(unsigned& r)
    ensures (r == old(r))
{
    Exit exit;
    exit.value = 2u;
}

verified unsigned at_the_end_of_a_block(unsigned& r)
    ensures (result == old(r))
{
    {
        Exit exit;
        exit.value = 2u;
    }
    return r;
}

verified void in_the_destructor_of_a_member(unsigned& r)
    ensures (r == old(r))
{
    Holder holder;
    holder.value = 2u;
}

verified void in_an_operator(unsigned& r)
    ensures (r == old(r))
{
    const Gauge gauge{1u};
    const unsigned x = gauge + gauge;
    if (x == 9u) {
        return;
    }
}

verified void in_a_conversion(unsigned& r)
    ensures (r == old(r))
{
    const Gauge gauge{1u};
    const unsigned x = gauge;
    if (x == 9u) {
        return;
    }
}

verified void in_a_template(unsigned& r)
    ensures (r == old(r))
{
    tock(1u);
}

verified void in_a_closure(unsigned& r)
    ensures (r == old(r))
{
    const auto run = [] { tick(); };
    run();
}

verified void in_a_try_block(unsigned& r)
    ensures (r == old(r))
{
    try {
        tick();
    } catch (...) {
        return;
    }
}

verified void may_throw(bool b)
    ensures (!b)
{
    if (b) {
        tick();
        throw 1;
    }
}

verified void before_a_handler(unsigned& r, bool b)
    ensures (r == old(r))
{
    try {
        may_throw(b);
    } catch (int) {
        return;
    }
}

verified void in_a_thrown_value(unsigned& r)
    ensures (r == old(r))
{
    try {
        throw draw();
    } catch (unsigned) {
        return;
    }
}

verified unsigned earlier_in_a_list(unsigned& r)
    ensures (result == old(r))
{
    const Pair p{draw(), r};
    return p.second;
}

verified void in_a_library_argument(unsigned& r)
    ensures (r == old(r))
{
    std::vector<unsigned> v;
    v.push_back(draw());
}

verified unsigned in_an_index(unsigned& r)
    ensures (r == old(r))
{
    const std::array<unsigned, 4> a{1u, 2u, 3u, 4u};
    return a[draw()];
}

// The first call's contract describes `x` before the second one runs.
verified void set_five(unsigned& x)
    ensures (x == 5u)
{
    tick();
    x = 5u;
}

verified void after_another_call(unsigned& r)
    ensures (r == 5u)
{
    set_five(r);
    tick();
}

verified unsigned zero()
    ensures (result == 0u)
{
    unsafe {
        ++counter;
    }
    return 0u;
}

// The call may run between the two reads of `r`.
verified unsigned between_two_reads(unsigned& r)
    ensures (result == 0u)
{
    return (r - r) + zero();
}

verified unsigned behind_a_cast(unsigned& r)
    ensures (r == old(r))
{
    return static_cast<unsigned>(draw());
}

verified unsigned draw_or_throw(bool b)
    ensures (true)
{
    tick();
    if (b) {
        throw 1;
    }
    return 3u;
}

// An exception leaves the call that makes the thrown value.
verified void out_of_a_thrown_value(unsigned& r, bool b)
    ensures (r == 0u)
{
    r = 0u;
    try {
        throw draw_or_throw(b);
    } catch (int) {
        return;
    } catch (unsigned) {
        r = 0u;
    }
}

int main() {
    return 0;
}
