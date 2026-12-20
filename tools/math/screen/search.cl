// Each work group processes disjoint assignments to one closed formula.
__kernel void search(__global const uint *programs, __global uint *out) {
    const uint id = get_global_id(1);
    __global const uint *code = programs + id * 128u;
    const uint limit = 1u << code[1];
    if (get_group_id(0) * 64u >= limit) return;
    uint flags = 0u, first = 0xffffffffu;
    for (uint i = get_global_id(0); i < limit; i += get_global_size(0)) {
        const uint answer = evaluate(code, i);
        flags |= answer;
        if (answer == 2u) first = min(first,i);
    }
    __local uint values[64];
    const uint lane = get_local_id(0);
    values[lane] = flags;
    for (uint n = 32; n; n >>= 1) {
        barrier(CLK_LOCAL_MEM_FENCE);
        if (lane < n) values[lane] |= values[lane+n];
    }
    if (!lane && values[0]) atomic_or(out+2*id,values[0]);
    if (first != 0xffffffffu) atomic_min(out+2*id+1,first);
}
