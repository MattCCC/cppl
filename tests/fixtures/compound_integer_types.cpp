// SPEC: ARITH-013, ARITH-003, ARITH-006, ARITH-008, DECLCOVER-011
// `x op= e` computes at the type C++ selects for `x op e`, which is not always
// the type of `x`, and converts the result back. main repeats each update in
// ordinary code and compares.
#include <climits>

enum Step { one = 1, two = 2 };

struct Counter {
    unsigned ticks : 4;
    unsigned laps : 4;
    int delta : 5;
    unsigned full : 32;
    long long total : 40;
};

verified short wider_update()
    ensures (result == 7)
{
    short x = 3;
    x += 4LL;
    return x;
}

// The sum is a `long long` one, and fits the `int` it is converted to.
verified int wider_operand(int x, long long k)
    expects (x >= 0 && x < 1000 && k >= 0 && k < 1000)
    ensures (result == x + k)
{
    x += k;
    return x;
}

// `x / 2u` is an unsigned division, whatever the sign of `x`.
verified int unsigned_update()
    ensures (result == INT_MAX)
{
    int x = -2;
    x /= 2u;
    return x;
}

verified unsigned char wider_divisor()
    ensures (result == 0)
{
    unsigned char x = 255;
    x /= 256LL;
    return x;
}

verified char16_t unit_update(char16_t c)
    expects (c < 65535)
    ensures (result == c + 1)
{
    c += 1;
    return c;
}

verified char16_t unit_increment(char16_t c)
    expects (c < 65535)
    ensures (result == c + 1)
{
    ++c;
    return c;
}

// `char32_t` promotes to `unsigned int`, whose sum wraps.
verified char32_t point_update(char32_t c)
    ensures (result == c + 1u)
{
    ++c;
    return c;
}

verified wchar_t wide_update(wchar_t c)
    expects (c >= L'a' && c < L'x')
    ensures (result == c + 2)
{
    ++c;
    c += 1;
    return c;
}

verified int enumerator_update(int x)
    expects (x < 1000)
    ensures (result == x + 2)
{
    x += two;
    return x;
}

verified unsigned long element_update(unsigned long first)
    ensures (result == first + 1ul)
{
    unsigned long cells[2] = {first, 0ul};
    ++cells[0];
    return cells[0];
}

verified void tick(Counter& counter)
    expects (counter.ticks < 15u)
    ensures (counter.ticks == old(counter.ticks) + 1u && counter.laps == old(counter.laps))
{
    ++counter.ticks;
}

verified void lap(Counter& counter)
    expects (counter.laps < 14u)
    ensures (counter.laps == old(counter.laps) + 2u && counter.ticks == old(counter.ticks))
{
    counter.laps += 2u;
}

// A 4-bit unsigned bit-field promotes to `int`, so this is a signed difference.
verified void lower(Counter& counter)
    expects (counter.delta > -14)
    ensures (counter.delta == old(counter.delta) - 2)
{
    counter.delta -= 1;
    counter.delta--;
}

verified void doubled(Counter& counter)
    expects (counter.laps < 8u)
    ensures (counter.laps == old(counter.laps) * 2u)
{
    counter.laps <<= 1;
}

// The same promotion makes this remainder a signed one, 1; at `unsigned int`, the
// declared type, the divisor would be 4294967294 and the remainder 3.
verified void remaining(Counter& counter)
    expects (counter.laps == 3u)
    ensures (counter.laps == 1u)
{
    counter.laps %= -2;
}

// A bit-field as wide as `unsigned int` wraps there, and one wider than `int`
// computes at its declared type.
verified void wide_fields(Counter& counter)
    expects (counter.total >= 0 && counter.total < 1000)
    ensures (counter.full == old(counter.full) + 1u && counter.total == old(counter.total) + 1)
{
    ++counter.full;
    ++counter.total;
}

verified unsigned before_tick(Counter& counter)
    expects (counter.ticks < 15u)
    ensures (result == old(counter.ticks))
{
    const unsigned before = counter.ticks++;
    return before;
}

// The premises give the byte's value as `int`; the update converts the byte to
// `unsigned`, the type of its operand.
struct Byte {
    unsigned char value;
};
verified void masked(Byte& byte, unsigned mask)
    expects (byte.value == 178 && mask == 7u)
    ensures (byte.value == 2)
{
    byte.value &= mask;
}

// The same for a `bool` whose value the premise compares as an `int`.
struct Flag {
    bool set;
};
verified void kept(Flag& flag, unsigned mask)
    expects (flag.set == 1 && mask == 3u)
    ensures (flag.set == 1)
{
    flag.set &= mask;
}

// The call needs a weaker bound than the caller has. The subsequent
// increment must use the product in the callee's postcondition.
verified void scale_small(short& amount, unsigned stride)
    expects (amount >= 0 && stride > 0u && static_cast<unsigned>(amount) <= 32767u / stride)
    ensures (amount >= 0 && static_cast<unsigned>(amount) == static_cast<unsigned>(old(amount)) * stride)
{
    amount *= stride;
}

verified int read_after_scale(short count, unsigned stride)
    expects (count >= 0 && stride > 0u && static_cast<unsigned>(count) <= 32767u / stride)
    ensures (result >= 0 && static_cast<unsigned>(result) == static_cast<unsigned>(count) * stride)
{
    short saved = count;
    scale_small(saved, stride);
    return saved;
}

verified void scale_signed(int& amount, int stride)
    expects (amount >= 0 && stride > 0 && amount <= INT_MAX / stride)
    ensures (amount >= 0 && amount == old(amount) * stride)
{
    amount *= stride;
}

verified short scale_rounded(short count, unsigned stride)
    expects (count >= 0 && stride > 0u && static_cast<unsigned>(count) <= 32766u / stride)
    ensures (result >= 1)
{
    short saved = count;
    saved *= stride;
    ++saved;
    return saved;
}

verified void scale_chunk(short& amount, unsigned stride)
    expects (amount >= 0 && stride > 0u && static_cast<unsigned>(amount) <= 32766u / stride)
    ensures (amount >= 1)
{
    scale_small(amount, stride);
    ++amount;
}

verified unsigned ordered_dividends(unsigned stride)
    expects (stride > 0u)
    ensures (result <= 32767u / stride)
{
    return 32766u / stride;
}

int main() {
    short a = 3;
    a += 4LL;
    int b = -2;
    b /= 2u;
    unsigned char c = 255;
    c /= 256LL;
    if (wider_update() != a || unsigned_update() != b || wider_divisor() != c) {
        return 1;
    }
    int d = 40;
    d += 2LL;
    char16_t e = 65534;
    ++e;
    char32_t f = 0xFFFFFFFFu;
    ++f;
    wchar_t g = L'a';
    g += 2;
    if (wider_operand(40, 2LL) != d || unit_update(65534) != e || unit_increment(65534) != e ||
        point_update(0xFFFFFFFFu) != f || wide_update(L'a') != g) {
        return 2;
    }
    int h = 5;
    h += two;
    if (enumerator_update(5) != h || element_update(ULONG_MAX) != 0ul) {
        return 3;
    }
    Counter verified_counter{14u, 7u, -12, 0xFFFFFFFFu, 999};
    Counter ordinary = verified_counter;
    tick(verified_counter);
    ++ordinary.ticks;
    doubled(verified_counter);
    ordinary.laps <<= 1;
    lower(verified_counter);
    ordinary.delta -= 2;
    wide_fields(verified_counter);
    ++ordinary.full;
    ++ordinary.total;
    if (verified_counter.ticks != ordinary.ticks || verified_counter.laps != ordinary.laps ||
        verified_counter.delta != ordinary.delta || verified_counter.full != ordinary.full ||
        verified_counter.total != ordinary.total) {
        return 4;
    }
    Counter next{3u, 4u, 0, 0u, 0};
    lap(next);
    if (before_tick(next) != 3u || next.ticks != 4u || next.laps != 6u) {
        return 5;
    }
    Counter last{0u, 3u, 0, 0u, 0};
    Counter written = last;
    remaining(last);
    written.laps %= -2;
    if (last.laps != written.laps) {
        return 6;
    }
    Byte byte{178};
    masked(byte, 7u);
    if (byte.value != 2) {
        return 7;
    }
    Flag flag{true};
    kept(flag, 3u);
    if (!flag.set) {
        return 8;
    }
    short value = 16383;
    scale_chunk(value, 2u);
    if (value != 32767 || read_after_scale(32767, 1u) != 32767 || scale_rounded(0, ~0u) != 1) {
        return 9;
    }
    int full_value = INT_MAX;
    scale_signed(full_value, 1);
    if (full_value != INT_MAX) {
        return 10;
    }
    for (unsigned stride = 1u; stride <= 32768u; ++stride) {
        if (ordered_dividends(stride) > 32767u / stride) {
            return 11;
        }
    }
    return 0;
}
