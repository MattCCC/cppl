// Holds no C++L, so Clang compiles it as it stands, with every option of the
// command. Its exit status says whether OpenMP was among them.
int main() {
#ifdef _OPENMP
    return 7;
#else
    return 0;
#endif
}
