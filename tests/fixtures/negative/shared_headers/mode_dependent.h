/* Refused by --cppl-emit-erased-header: C++ reads a clause on the last line,
 * and C reads a declaration of its own there, which deleting the clause would
 * break, so the erased header does not read in C as the header does. */
#ifdef __cplusplus
verified int half(int value)
#else
int half(int value);
extern int
#endif
    ensures (int);
