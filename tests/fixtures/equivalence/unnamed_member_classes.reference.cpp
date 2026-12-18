// `unnamed_member_classes.cpp`, erased by hand: the contracts and the `verified`
// specifier removed, and nothing else changed.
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

int counted(Interval interval) {
    return interval.count;
}

int marked(const Mark& mark) {
    return mark.count;
}

int main() {
    const Interval interval{{1, 2}, Interval::open, 3};
    Mark mark{};
    mark.count = 4;
    std::printf("%d %d\n", counted(interval), marked(mark));
}
