// SPEC: SPECEXPR-009
// Refused: a clause of a constructor, of a member function, also of one defined
// outside its class, and of a template or a member of one, which is read for
// each specialization and refused once. A fold over the comma states its last
// operand alone, and with one operand it is no comma.

struct Counter {
    int held;

    verified explicit Counter(int start)
        expects (start > 0, start < 100)
        ensures (this->held == start)
        : held(start) {}

    verified int next() const
        expects (this->held < 100)
        ensures ((result <= this->held, result == this->held + 1))
    {
        return held + 1;
    }

    verified int stored() const
        ensures (result > 100, result == this->held);
};

int Counter::stored() const {
    return held;
}

template <typename T>
verified T same(T value)
    ensures (value != value, result == value)
{
    return value;
}

template <typename T>
struct Box {
    T held;

    verified T get() const
        ensures ((result != this->held, result == this->held))
    {
        return held;
    }
};

template <typename... Values>
verified unsigned folded(unsigned first, Values... rest)
    ensures (((sizeof(rest) == 1), ...))
{
    return first;
}

int main() {
    const Counter counter(-1);
    const Box<unsigned> box{7u};
    const Box<int> other{8};
    return counter.next() == 0 && counter.stored() == -1 && same(3) == 3 && same(4u) == 4u && box.get() == 7u &&
                   other.get() == 8 && folded(5u, 6u, true) == 5u
               ? 0
               : 1;
}
