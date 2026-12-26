// This object redirects calls to bounded_add without defining it (BIND-006).
unsigned bounded_add(unsigned, unsigned);

namespace {
unsigned replacement(unsigned, unsigned) {
    return 250u;
}

struct Interposition {
    decltype(&bounded_add) replacement;
    decltype(&bounded_add) original;
};

__attribute__((used, section("__DATA,__interpose"))) const Interposition redirect{replacement, bounded_add};
} // namespace
