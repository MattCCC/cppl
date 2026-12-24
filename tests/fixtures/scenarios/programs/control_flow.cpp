// Loops, switches, jumps, handlers and recursion: every claim gives the result
// for every argument, and `main` compares it with a count of its own.
//
// SPEC: STMT-003, STMT-004, STMT-005, STMT-006, STMT-007, EXCEPTCONCUR-007

namespace {

verified unsigned true_counts(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
    {
        ++i;
    }
    return i;
}

verified unsigned true_adds_up(unsigned n)
    expects (n <= 1000u)
    ensures (result * 2u == n * (n + 1u))
{
    unsigned sum = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && sum * 2u == i * (i + 1u))
    {
        sum += i + 1u;
    }
    return sum;
}

verified unsigned true_steps_by_three(unsigned n)
    expects (n <= 1000u)
    ensures (result % 3u == 0u && result >= n && result < n + 3u)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i % 3u == 0u && i < n + 3u)
        decreases (n + 3u - i)
    {
        i += 3u;
    }
    return i;
}

verified unsigned true_greatest_of_three(unsigned a, unsigned b, unsigned c)
    ensures (result >= a && result >= b && result >= c)
    ensures (result == a || result == b || result == c)
{
    unsigned greatest = a;
    if (b > greatest) {
        greatest = b;
    }
    if (c > greatest) {
        greatest = c;
    }
    return greatest;
}

verified unsigned true_days(unsigned month, bool leap)
    expects (month >= 1u && month <= 12u)
    ensures (result >= 28u && result <= 31u && (month != 2u || result == (leap ? 29u : 28u)))
{
    switch (month) {
        case 2u:
            return leap ? 29u : 28u;
        case 4u:
        case 6u:
        case 9u:
        case 11u:
            return 30u;
        default:
            return 31u;
    }
}

verified unsigned true_factorial(unsigned n)
    expects (n <= 3u)
    ensures (result >= 1u && result <= 6u && (n != 3u || result == 6u))
    decreases (n)
{
    switch (n) {
        case 3u:
            return 6u;
        case 2u:
            return 2u;
        default:
            return 1u;
    }
}

verified unsigned true_down_to_zero(unsigned n)
    ensures (result == 0u)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return true_down_to_zero(n - 1u);
}

verified unsigned true_saved_by_a_handler(unsigned n)
    ensures (result == (n > 5u ? 99u : n))
{
    try {
        if (n > 5u) {
            throw 99u;
        }
        return n;
    } catch (unsigned code) {
        return code;
    }
}

verified unsigned true_leaves_early(unsigned n)
    ensures (result == (n < 7u ? n : 7u))
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && i <= 7u)
    {
        if (i == 7u) {
            break;
        }
        ++i;
    }
    return i;
}

unsigned days(unsigned month, bool leap) {
    constexpr unsigned kDays[] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
    return kDays[month - 1u] + (leap && month == 2u ? 1u : 0u);
}

} // namespace

int main() {
    for (unsigned n = 0u; n <= 1000u; ++n) {
        unsigned sum = 0u;
        for (unsigned i = 1u; i <= n; ++i) {
            sum += i;
        }
        const unsigned threes = (n + 2u) / 3u * 3u;
        if (true_counts(n) != n || true_adds_up(n) != sum || true_steps_by_three(n) != threes ||
            true_down_to_zero(n) != 0u || true_saved_by_a_handler(n) != (n > 5u ? 99u : n) ||
            true_leaves_early(n) != (n < 7u ? n : 7u)) {
            return 1;
        }
    }
    for (unsigned month = 1u; month <= 12u; ++month) {
        if (true_days(month, false) != days(month, false) || true_days(month, true) != days(month, true)) {
            return 2;
        }
    }
    if (true_greatest_of_three(1u, 3u, 2u) != 3u || true_greatest_of_three(5u, 5u, 4u) != 5u ||
        true_factorial(3u) != 6u) {
        return 3;
    }
    return 0;
}
