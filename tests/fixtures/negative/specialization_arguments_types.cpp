// SPEC: TEMPLATE-001, TEMPLATE-003
// Contracts true of one specialization and false of another that libclang
// reports with the same template arguments: `size<1>` and
// `size<static_cast<char>(1)>`, and `value` for two local classes named `S`.
// Each is false of exactly one specialization where the program runs, and
// `negative/specialization_arguments.sh` refuses that one and no other.

template <auto V>
verified unsigned long size()
    ensures (result == 4ul)
{
    return sizeof(V);
}

template <class T>
verified int value(T)
    ensures (result == 1)
{
    return T::k;
}

int first() {
    struct S {
        enum { k = 1 };
    };
    return value(S{});
}

int second() {
    struct S {
        enum { k = 2 };
    };
    return value(S{});
}

int main() {
    return static_cast<int>(size<1>() + size<static_cast<char>(1)>()) + first() + second();
}
