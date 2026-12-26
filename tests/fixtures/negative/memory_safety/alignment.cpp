// MEM-041, MEM-052, DEFINEDBEHAVIOR-011. The profiled entry point is
// ordinary C++. Its storage must still meet the accessed type's alignment.
verified unsigned identity(unsigned n)
    ensures (result == n)
{
    return n;
}

#if defined(WEAK_ALIAS)
typedef unsigned Word __attribute__((aligned(1)));
#else
using Word = unsigned;
#endif

#if defined(PACKED)
#pragma pack(push, 1)
#endif
struct Record {
    bool flag;
    Word value;
};
#if defined(PACKED)
#pragma pack(pop)
#endif

struct __attribute__((packed)) Array {
    bool flag;
    unsigned values[2];
};

void set(unsigned& value) {
    value = 3u;
}

#if defined(STRONG_ALIAS)
typedef unsigned Word16 __attribute__((aligned(16)));
#endif

int main() {
#if defined(ARRAY)
    Array record{true, {1u, 2u}};
    unsigned* p = record.values;
    p[1] = 3u;
    return 0;
#elif defined(STRONG_ALIAS) || defined(LOCAL_ALIAS)
#if defined(LOCAL_ALIAS)
    typedef unsigned Word16 __attribute__((aligned(16)));
#endif
    unsigned words[4] = {1u, 2u, 3u, 4u};
    Word16* p = words + 1;
    p[0] = 3u;
    return 0;
#else
    Record record{true, 2u};
#if defined(REFERENCE)
    set(record.value);
#elif defined(DIRECT)
    record.value = 3u;
#else
    unsigned* p = &record.value;
    *p = 3u;
#endif
    if (record.value == 3u) {
        return 0;
    }
    return 1;
#endif
}
