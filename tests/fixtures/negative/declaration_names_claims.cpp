// SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-015, DECLCOVER-016
// The claims of `fixtures/declaration_names.cpp` as they would be proven if
// one of two declarations Clang gives one USR stood for both: a second body
// its contract is false of, behind a first one that satisfies the same
// contract, and a call to the one that is not verified, read as a call to the
// one that is. Each is false where the program runs, which returns 26, and
// `negative/declaration_names.sh` refuses each where it is written.

inline verified int sign(int x) __attribute__((enable_if(x > 0, "positive")))
    ensures (result == 1)
{
    return 1;
}

inline verified int sign(int x) __attribute__((enable_if(x <= 0, "other")))
    ensures (result == 1)
{
    return 2;
}

inline verified int low(int x) __attribute__((enable_if(x > 0, "positive")))
    ensures (result == 1)
{
    return 1;
}

inline int low(int x) __attribute__((enable_if(x <= 0, "other"))) {
    return x - 2;
}

verified int lowest()
    ensures (result == 1)
{
    return low(-3);
}

template <class F>
verified unsigned long size_of()
    ensures (result == sizeof(F))
{
    return sizeof(F);
}

const auto one = [] {
    return 1;
};
const auto two = [a = 1LL, b = 2LL] {
    return a + b;
};

verified unsigned long last()
    ensures (result == 1ul)
{
    unsigned long small = size_of<decltype(one)>();
    return size_of<decltype(two)>();
}

template <class T>
verified int value(T)
    ensures (result == T::k)
{
    return 1;
}

template <class T> struct Holder {
    verified int get() const
        ensures (result == T::k + 10)
    {
        return 11;
    }
};

inline int use(bool which) {
    if (which) {
        struct S {
            enum { k = 1 };
        };
        return value(S{}) + Holder<S>{}.get();
    }
    struct S {
        enum { k = 2 };
    };
    return value(S{}) + Holder<S>{}.get();
}

int main() {
    return sign(3) + sign(-3) + lowest() + static_cast<int>(last()) + use(false);
}
