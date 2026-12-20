// SPEC: FFI-001, FFI-002. Neither the import nor unsafe supplies a range.
extern "C" __attribute__((import_module("sensor"), import_name("read"))) int sample(int) noexcept;
verified int unguarded(int key) ensures (result >= 0) {
    int value = 0;
    unsafe { value = sample(key); }
    return value;
}
