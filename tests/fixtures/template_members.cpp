// SPEC: TEMPLATE-001, TEMPLATE-002, TEMPLATE-003, CLASS-015, CONTRACT-005
// The contract of a member of a class template, and of a member function
// template, is checked at every specialization the unit instantiates: whatever
// constrains the template, defaults or leaves unnamed its parameters, defines a
// member apart from its class, or states a clause as a formal proposition.

template <typename T>
concept Word = sizeof(T) == sizeof(unsigned);

template <typename T>
struct Cell {
    T value;

    verified T get() const
        ensures (result == value)
    {
        return value;
    }

    verified void put(T next)
        ensures (value == next)
    {
        value = next;
    }

    verified T exchanged(T next)
        ensures (value == next && result == old(value));

    static verified T larger(T a, T b)
        ensures (result >= a && result >= b)
    {
        return a < b ? b : a;
    }
};

template <typename T>
T Cell<T>::exchanged(T next) {
    const T before = value;
    value = next;
    return before;
}

verified unsigned through_cell(unsigned x)
    ensures (result == x)
{
    Cell<unsigned> cell{0u};
    cell.put(x);
    return cell.get();
}

verified int swapped_out(int x)
    ensures (result == x)
{
    Cell<int> cell{x};
    return cell.exchanged(0);
}

verified unsigned largest(unsigned a, unsigned b)
    ensures (result >= a && result >= b)
{
    return Cell<unsigned>::larger(a, b);
}

template <typename T>
    requires Word<T>
class Gauge {
  public:
    verified Gauge(T start)
        ensures (level == start)
        : level(start)
    {
    }

    verified T read() const
        ensures (result == level)
    {
        return level;
    }

  private:
    T level;
};

verified unsigned through_gauge(unsigned x)
    ensures (result == x)
{
    Gauge<unsigned> gauge(x);
    return gauge.read();
}

struct Scale {
    unsigned factor;

    template <unsigned Limit>
    verified unsigned at_most(unsigned x) const
        ensures (result <= Limit)
    {
        return x < Limit ? x : Limit;
    }

    template <typename T = unsigned, unsigned = 0u>
    verified T factor_as() const
        ensures (result == factor)
    {
        return factor;
    }
};

verified unsigned bounded(unsigned x)
    ensures (result <= 7u)
{
    Scale scale{x};
    return scale.at_most<7u>(x);
}

verified unsigned same_factor(unsigned x)
    ensures (result == x)
{
    Scale scale{x};
    return scale.factor_as();
}

template <typename T>
    requires(sizeof(T) >= 2)
verified T kept(T x, bool flag)
    ensures (flag -> result == x)
{
    return x;
}

template <Word T, unsigned Extra = 0u>
verified T same(T x)
    ensures (Eq<T>(result, x))
{
    return x;
}

int main() {
    const bool cells = through_cell(3u) == 3u && swapped_out(-4) == -4 && largest(5u, 6u) == 6u;
    const bool others = through_gauge(8u) == 8u && bounded(9u) == 7u && same_factor(2u) == 2u;
    return cells && others && kept(7, true) == 7 && same(5u) == 5u ? 0 : 1;
}
