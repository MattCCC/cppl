// A name in parentheses, or with attributes after it, is the name of the
// function whose contract follows, and each contract is false. So is the one of
// a constructor that is explicit under a condition.
using Number = int;

verified int (enclosed)(int x)
    ensures (result == x)
{
    return 0;
}

verified int ((enclosed_twice))(int x)
    ensures (result == x)
{
    return 0;
}

verified Number (of_a_named_type)(int x)
    ensures (result == x)
{
    return 0;
}

verified int marked [[nodiscard]] (int x)
    ensures (result == x)
{
    return 0;
}

struct Held {
    int value;

    explicit (sizeof(int) == 4) verified Held(int v)
        ensures (this->value == v)
        : value(0)
    {
    }
};

int main() {
    return enclosed(0) + enclosed_twice(0) + of_a_named_type(0) + marked(0) + Held(0).value;
}
