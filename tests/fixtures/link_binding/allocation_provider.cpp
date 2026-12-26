// A class-specific overload has its own symbol. Global replacements can
// run on a call that mentions neither the provider nor a function of it.
extern unsigned changes;

#if defined(REPLACE_NEW)
void* operator new(decltype(sizeof 0) size) {
    ++changes;
    if (void* storage = __builtin_malloc(size)) {
        return storage;
    }
    throw 0;
}
#elif defined(REPLACE_DELETE)
void operator delete(void* storage) noexcept {
    ++changes;
    __builtin_free(storage);
}
#else
struct Local {
    static void operator delete(void*) noexcept;
};
void Local::operator delete(void* storage) noexcept {
    ++changes;
    __builtin_free(storage);
}
#endif
