// A function declared `noreturn` that returns, and a call of it: returning
// from it is undefined ([dcl.attr.noreturn]), while the resource program
// follows every function and call as returning, so neither is covered; a
// function that calls nothing such is (SPEC.md MEM-052, MEM-058).
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

[[noreturn]] void stop(unsigned x)
{
}

unsigned calls_stop(unsigned x)
{
    stop(x);
    return x;
}

unsigned plain(unsigned x)
{
    return x;
}
