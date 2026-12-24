// SPEC: WORD-006. The name is absent from the C++ analysis projection.
#if __cplusplus < 201103L
proof class(unsigned x)
    proves (x == x)
{
    refl;
}
#elif __cplusplus < 202002L
proof nullptr(unsigned x)
    proves (x == x)
{
    refl;
}
#else
proof concept(unsigned x)
    proves (x == x)
{
    refl;
}
#endif
