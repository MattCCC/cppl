// SPEC: ARITH-013, ARITH-008, DECLCOVER-011
// Each claim is one step past what its twin in compound_integer_types.cpp
// proves.
enum Step { one = 1, two = 2 };

struct Counter {
    unsigned ticks : 4;
    int delta : 5;
    unsigned full : 32;
    long long total : 40;
};

// The sum fits `long long`, not the `int` it is converted back to.
verified int wider_operand(int x, long long k)
    expects (x >= 0 && k >= 0)
    ensures (result == result)
{
    x += k;
    return x;
}

// 65535 becomes 0: the `int` sum is reduced on the way back.
verified char16_t unit_update(char16_t c)
    ensures (result == c + 1)
{
    ++c;
    return c;
}

// The sum is unsigned and wraps, so it is not always greater.
verified char32_t point_update(char32_t c)
    ensures (result > c)
{
    ++c;
    return c;
}

verified int enumerator_update(int x)
    expects (x < 1000)
    ensures (result == x + 1)
{
    x += two;
    return x;
}

// 15 + 1 is an `int` of 16, which four bits do not hold.
verified void tick(Counter& counter)
    ensures (counter.ticks == old(counter.ticks) + 1u)
{
    ++counter.ticks;
}

verified void lower(Counter& counter)
    ensures (counter.delta == old(counter.delta) - 1)
{
    counter.delta -= 1;
}

// 3 % -2 at `int`, not 3 % 4294967294.
verified void remaining(Counter& counter)
    expects (counter.ticks == 3u)
    ensures (counter.ticks == 3u)
{
    counter.ticks %= -2;
}

verified void full(Counter& counter)
    ensures (counter.full > old(counter.full))
{
    ++counter.full;
}

// The bit-field's 40 bits end before `long long` does.
verified void total(Counter& counter)
    expects (counter.total >= 0)
    ensures (counter.total == old(counter.total) + 1)
{
    ++counter.total;
}

verified unsigned before_tick(Counter& counter)
    expects (counter.ticks < 15u)
    ensures (result == old(counter.ticks) + 1u)
{
    const unsigned before = counter.ticks++;
    return before;
}

// Twelve bits promote to `int`, whatever the declared type, so a count of 40 is
// undefined; at `unsigned long long` it would leave 0.
struct Narrow {
    unsigned long long value : 12;
};
verified void shifted(Narrow& narrow)
    ensures (narrow.value == 0u)
{
    narrow.value >>= 40;
}

struct Byte {
    unsigned char value;
};
verified void masked(Byte& byte, unsigned mask)
    expects (byte.value == 178 && mask == 7u)
    ensures (byte.value == 3)
{
    byte.value &= mask;
}

struct Flag {
    bool set;
};
verified void kept(Flag& flag, unsigned mask)
    expects (flag.set == 1 && mask == 2u)
    ensures (flag.set == 1)
{
    flag.set &= mask;
}

verified void scale_small(short& amount, unsigned stride)
    expects (amount >= 0 && stride > 0u && static_cast<unsigned>(amount) <= 32767u / stride)
    ensures (amount >= 0 && static_cast<unsigned>(amount) == static_cast<unsigned>(old(amount)) * stride)
{
    amount *= stride;
}

verified void too_wide(short& amount, unsigned stride)
    expects (amount >= 0 && stride > 0u && static_cast<unsigned>(amount) <= 32768u / stride)
    ensures (amount >= 0)
{
    scale_small(amount, stride);
}

verified void no_room(short& amount, unsigned stride)
    expects (amount >= 0 && stride > 0u && static_cast<unsigned>(amount) <= 32767u / stride)
    ensures (amount >= 1)
{
    scale_small(amount, stride);
    ++amount;
}

verified unsigned reversed_dividends(unsigned stride)
    expects (stride > 0u)
    ensures (result <= 32766u / stride)
{
    return 32767u / stride;
}

int main() {
    return 0;
}
