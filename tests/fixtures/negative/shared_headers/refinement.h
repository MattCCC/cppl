/* Refused by --cppl-emit-erased-header: a refinement type lowers to C++, so
 * deleting it would change the program. */
#ifdef __cplusplus
type Small = unsigned where (self < 10u);
#endif
