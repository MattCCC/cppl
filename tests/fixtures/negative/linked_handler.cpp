// SPEC: STDMODEL-013, UNSAFE-005. This unit runs before main. A later
// allocation in another unit can retry after changing the value it reads.
#include <new>

#ifdef INSTALL_HANDLER
extern unsigned changes;

static void recover() {
    ++changes;
}

static const auto install = &std::set_new_handler;
const auto previous = install(recover);
#else
const auto previous = std::get_new_handler();
#endif
