// SPEC: ABI-001, ERASE-010
// A class may declare a member along with a class, a union or an enumeration
// that has no name. A function taking such an object erases to one with the same
// binary interface, whatever lines and columns the unnamed class stands at.
#include <cstdio>

struct Interval {
    struct {
        int low;
        int high;
    } range;
    enum { closed, open } kind;
    int count;
};

struct Mark {
    union {
        int held;
        unsigned raw;
    };
    struct {
        struct {
            int inner;
        } nested;
    } outer[2];
    int count;
};

verified int counted(Interval interval)
    ensures (result == interval.count)
{
    return interval.count;
}

verified int marked(const Mark& mark)
    ensures (result == mark.count)
{
    return mark.count;
}

int main() {
    const Interval interval{{1, 2}, Interval::open, 3};
    Mark mark{};
    mark.count = 4;
    std::printf("%d %d\n", counted(interval), marked(mark));
}
