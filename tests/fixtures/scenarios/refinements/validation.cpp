// `validate<R>(e)` asks the program: on the path where it succeeded the value is
// one of R, and on the other nothing is known of it. A condition that says the
// same proves it without asking.
//
// SPEC: RUNTIMECHECK-002, RUNTIMECHECK-010, RUNTIMECHECK-011, RUNTIMECHECK-018, REFINE-001

namespace validation {

type Percentage = int where (self >= 0 && self <= 100);
type Even = unsigned where (self % 2u == 0u);
type Below(unsigned n) = unsigned where (self < n);

verified int true_asked_first(int raw)
    ensures (result >= 0 && result <= 100)
{
    if (validate<Percentage>(raw)) {
        return raw;
    }
    return 0;
}

verified int false_asked_and_ignored(int raw)
    ensures (result >= 0 && result <= 100)
{
    if (validate<Percentage>(raw)) {
        return 0;
    }
    return raw;
}

verified int false_changed_after_asking(int raw)
    expects (raw < 1000)
    ensures (result >= 0 && result <= 100)
{
    if (validate<Percentage>(raw)) {
        raw += 1;
        return raw;
    }
    return 0;
}

verified int true_condition_proves_it(int raw)
    ensures (result >= 0 && result <= 100)
{
    if (raw >= 0 && raw <= 100) {
        const Percentage p = raw;
        return p;
    }
    return 0;
}

verified int false_condition_misses_a_bound(int raw)
    ensures (result <= 100)
{
    if (raw <= 100) {
        const Percentage p = raw;
        return p;
    }
    return 0;
}

verified unsigned true_even_after_doubling(unsigned n)
    expects (n < 1000u)
    ensures (result % 2u == 0u)
{
    const Even e = n * 2u;
    return e;
}

verified unsigned false_even_after_one_more(unsigned n)
    expects (n < 1000u)
    ensures (result == n)
{
    const Even e = n + 1u;
    return e - 1u;
}

verified unsigned true_index_of_its_own_bound(unsigned i)
    expects (i < 5u)
    ensures (result == i)
{
    const Below<5u> index = i;
    return index;
}

verified unsigned false_index_of_another_bound(unsigned i)
    expects (i < 5u)
    ensures (result == i)
{
    const Below<4u> index = i;
    return index;
}

// A refined object keeps its promise through every write.
verified unsigned false_write_breaks_the_promise(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    Even e = 0u;
    e = n;
    return e;
}

verified unsigned true_write_keeps_the_promise(unsigned n)
    expects (n < 100u)
    ensures (result == n + n)
{
    Even e = 0u;
    e = n + n;
    return e;
}

} // namespace validation
