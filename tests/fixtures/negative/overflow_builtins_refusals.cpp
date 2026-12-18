// Every form of a checked arithmetic builtin this implementation does not
// model (SPEC.md ARITH-016, ARITH-017), one function each.
// tests/negative/overflow_builtins.sh pins each refusal by name.

long running_total = 0;

struct Account {
    long balance;
};

verified bool into_global(long a, long b) {
    return __builtin_add_overflow(a, b, &running_total);
}

verified bool into_member(Account& account, long a) {
    return __builtin_add_overflow(account.balance, a, &account.balance);
}

verified bool through_pointer(long a, long b, long* out) {
    return __builtin_add_overflow(a, b, out);
}

verified long aliased(long a, long b) {
    long sum = 0;
    long* alias = &sum;
    const bool overflowed = __builtin_add_overflow(a, b, &sum);
    return overflowed ? 0 : *alias;
}

verified bool in_arm(bool chosen, long a, long b) {
    long sum = 0;
    return chosen ? __builtin_add_overflow(a, b, &sum) : false;
}

verified bool on_some_paths(long a, long b) {
    long sum = 0;
    return a > 0 && __builtin_add_overflow(a, b, &sum);
}

verified bool narrowing(long a, int b) {
    int sum = 0;
    return __builtin_add_overflow(a, b, &sum);
}

verified bool into_volatile(int a, int b) {
    volatile int sum = 0;
    return __builtin_add_overflow(a, b, &sum);
}

verified bool into_static(long a, long b) {
    static long sum = 0;
    return __builtin_add_overflow(a, b, &sum);
}

verified long unsequenced(long a, long b) {
    long sum = 0;
    return __builtin_add_overflow(a, b, &sum) + sum;
}

verified bool into_bool(int a, int b) {
    bool sum = false;
    return __builtin_add_overflow(a, b, &sum);
}

verified bool typed_variant(long a, long b) {
    long sum = 0;
    return __builtin_saddl_overflow(a, b, &sum);
}

// SPEC: ARITH-016. Only the Clang builtin has this write and flag.
namespace other {
bool __builtin_add_overflow(int, int, int*);
bool __builtin_mul_overflow(...) noexcept;
} // namespace other

verified bool ordinary_call(int a, int b, int& out) {
    return other::__builtin_add_overflow(a, b, &out);
}

verified bool variadic_call(int a, int b, int& out) {
    return other::__builtin_mul_overflow(a, b, &out);
}

int main() {
    return 0;
}
