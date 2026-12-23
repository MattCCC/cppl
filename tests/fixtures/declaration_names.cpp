// SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-015, DECLCOVER-016, BIND-001
// Declarations Clang gives one USR: two overloads told apart by an attribute,
// the specializations of one template for two closure types, and for two
// local classes of one name. Each is a declaration of its own, with its own
// contract and its own body, and each is proven against that contract and
// called by it. The program checks every contract where it runs.
// `negative/declaration_names_claims.cpp` states what would be proven if one
// of each pair stood for both, and `negative/declaration_names.sh` refuses
// each of those claims.

#include <cstdio>

verified int sign(int x) __attribute__((enable_if(x > 0, "positive")))
    ensures (result == 1)
{
    return 1;
}

verified int sign(int x) __attribute__((enable_if(x <= 0, "other")))
    ensures (result == 2)
{
    return 2;
}

verified int signs()
    ensures (result == 3)
{
    int positive = sign(3);
    return positive + sign(-3);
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

verified unsigned long sizes()
    ensures (result == 17ul)
{
    unsigned long small = size_of<decltype(one)>();
    return small + size_of<decltype(two)>();
}

template <class T>
verified int value(T)
    ensures (result == T::k)
{
    return T::k;
}

template <class T> struct Holder {
    verified int get() const
        ensures (result == T::k + 10)
    {
        return T::k + 10;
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
    std::printf("%d %lu %d %d\n", signs(), sizes(), use(true), use(false));
}
