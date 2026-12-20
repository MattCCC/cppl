#include <metal_stdlib>
using namespace metal;
#define U ulong
#define PAIR(...) Pair{__VA_ARGS__}
#define REAL(...) Real{__VA_ARGS__}
#define ANSWER(...) Answer{__VA_ARGS__}
#include "model.inc"

struct Params { uint kind, first, count; };
struct Record { U a,b,c,d; Answer result; uint id; atomic_uint visits; };
kernel void runCases(device Record* rows [[buffer(0)]], constant Params& p [[buffer(1)]],
                     uint i [[thread_position_in_grid]]) {
    if (i >= p.count) return;
    if (atomic_fetch_add_explicit(&rows[i].visits, 1u, memory_order_relaxed) != 0u) return;
    rows[i].result = computeCase(p.kind, rows[i].a, rows[i].b, rows[i].c, rows[i].d);
    rows[i].id = p.first + i + 1u;
}
