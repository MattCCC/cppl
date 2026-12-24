// Every function breaks a refinement of what its parameter designates, whose
// type is spelled by an alias, a typedef, an alias template that names the
// refinement or takes it as its argument's name, or an array behind one of them.
type Small = unsigned where (self <= 100u);

struct Pair {
    unsigned first;
    unsigned second;
};

type Ordered = Pair where (self.first <= self.second);

struct Measured {
    unsigned first;
    Small second;
};

template <class>
using SmallPointer = Small*;

template <class>
using OrderedPointer = Ordered*;

template <class>
using SmallReference = Small&;

template <class>
using OrderedReference = Ordered&;

using SmallHandle = Small*;
using OrderedHandle = Ordered*;
using MeasuredHandle = Measured*;
using Again = OrderedHandle;
using SmallRow = Small[4];
typedef SmallRow* OldRowHandle;

template <class>
using SmallRowPointer = SmallRow*;

verified void by_alias(SmallHandle value)
    expects (writable(value))
    ensures (true)
{
    *value = 200u;
}

verified void object_by_alias(OrderedHandle pair)
    expects (readable(pair) && writable(pair))
    ensures (true)
{
    pair->second = 0u;
}

verified void object_by_two_aliases(const Again pair)
    expects (readable(pair) && writable(pair))
    ensures (true)
{
    pair->second = 0u;
}

verified void member_by_alias(MeasuredHandle pair)
    expects (writable(pair))
    ensures (true)
{
    pair->second = 200u;
}

verified void by_pattern(SmallPointer<int> value)
    expects (writable(value))
    ensures (true)
{
    *value = 200u;
}

verified void object_by_pattern(OrderedPointer<int> pair)
    expects (readable(pair) && writable(pair))
    ensures (true)
{
    pair->second = 0u;
}

verified void reference_by_pattern(SmallReference<int> value)
    ensures (true)
{
    value = 200u;
}

verified void object_reference_by_pattern(OrderedReference<int> pair)
    ensures (true)
{
    pair.second = 0u;
}

verified void row_written_out(SmallRow* row)
    expects (writable(row))
    ensures (true)
{
    (*row)[2] = 700u;
}

verified void row_by_typedef(OldRowHandle row)
    expects (writable(row))
    ensures (true)
{
    (*row)[2] = 700u;
}

verified void row_by_pattern(SmallRowPointer<int> row)
    expects (writable(row))
    ensures (true)
{
    (*row)[2] = 700u;
}

int main() {
    return 0;
}
