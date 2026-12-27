// The extracted Linux checker also runs directly on private wires.
// It needs the stack budget of replay.sh even outside that launcher.
// This primitive runs once, before reading input, and sees no proof data.
#include <caml/mlvalues.h>

#if defined(__linux__)
#include <sys/resource.h>
#endif

extern "C" value cppl_prepare_replay_stack(value) noexcept {
#if defined(__linux__)
    constexpr rlim_t budget = 1024UL * 1024UL * 1024UL;
    constexpr rlim_t minimum = 64UL * 1024UL * 1024UL;
    struct rlimit limits{};
    if (getrlimit(RLIMIT_STACK, &limits) != 0)
        return Val_false;
    const auto target = limits.rlim_max < budget ? limits.rlim_max : budget;
    if (target < minimum)
        return Val_false;
    if (limits.rlim_cur < target) {
        limits.rlim_cur = target;
        if (setrlimit(RLIMIT_STACK, &limits) != 0)
            return Val_false;
    }
#endif
    return Val_true;
}
