// The functions Clang calls by `-finstrument-functions` and by
// `-fsanitize-coverage=trace-pc`, as a program defines them.
unsigned entered = 0u;

extern "C" void __cyg_profile_func_enter(void*, void*) {
    ++entered;
}

extern "C" void __cyg_profile_func_exit(void*, void*) {}

extern "C" void __sanitizer_cov_trace_pc() {
    ++entered;
}
