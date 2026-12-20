// SPEC: ARITH-014, FFI-001, FFI-002, FFI-008, FFI-011, EXPR-025, ABI-001
static_assert(sizeof(void*) == 4 && sizeof(unsigned long) == 4 && sizeof(__SIZE_TYPE__) == 4);
static_assert(sizeof(int) == 4);

extern "C" __attribute__((import_module("sensor"), import_name("read"))) int sample(int key) noexcept;

extern "C" __attribute__((export_name("bounded"))) verified int bounded(int key)
    ensures (result >= 0 && result <= 100)
{
    int raw = 0;
    unsafe {
        raw = sample(key);
    }
    if (raw < 0)
        return 0;
    if (raw > 100)
        return 100;
    return raw;
}

// Target-sized unsigned addition wraps at 32 bits for every caller.
extern "C" __attribute__((export_name("next"))) verified __SIZE_TYPE__ next(__SIZE_TYPE__ value) noexcept
    ensures (value != 4294967295u || result == 0u)
{
    return value + 1u;
}
