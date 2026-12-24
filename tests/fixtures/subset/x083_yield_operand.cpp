// SPEC: CONSTRUCT-083, EXPR-030, COVERAGE-073
#include <coroutine>

struct Input {
    unsigned divisor;
};

struct Promise {
    unsigned get_return_object() noexcept {
        return 7u;
    }
    std::suspend_never initial_suspend() noexcept {
        return {};
    }
    std::suspend_never final_suspend() noexcept {
        return {};
    }
    std::suspend_never yield_value(unsigned) noexcept {
        return {};
    }
    void return_value(unsigned) noexcept {}
    void unhandled_exception() noexcept {}
};

template <> struct std::coroutine_traits<unsigned, Input> {
    using promise_type = Promise;
};

verified unsigned probe(Input input)
    expects (input.divisor != 0u)
    ensures (result == 7u)
{
    co_yield 12u / input.divisor;
    co_return 1u;
}

int main() {
    return probe(Input{3u}) == 7u ? 0 : 1;
}
