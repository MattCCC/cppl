// SPEC: MEM-036. Layout queries and leading zeros in static initializers.
struct Header final {
    unsigned tag;
    unsigned data[2];
};

template <class T> inline const bool closed = __is_final(T);
template <class T> inline const bool comparable = __is_trivially_equality_comparable(T);
template <class T> inline const auto offset = __builtin_offsetof(T, data);
template <unsigned N> inline const unsigned leading = __builtin_clzg(N);

bool matches = closed<Header> && comparable<unsigned> && offset<Header> == sizeof(unsigned);
unsigned top = 1u << (31 - leading<24>);
unsigned narrow = __builtin_clzg(static_cast<unsigned char>(1)) + 1;
static_assert(leading<24> == 27);

#ifdef INVALID
namespace other {
constexpr int __builtin_clzg(unsigned) {
    return 17;
}
} // namespace other

int zero = __builtin_clzg(0u);
int shadow = other::__builtin_clzg(1u);
unsigned shifted = 1u << __builtin_clzg(1ull);
int overflow = 2147483647 + __builtin_clzg(1u);
unsigned indexed = __builtin_offsetof(Header, data[1]) + 1;
#endif
