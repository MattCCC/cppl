/* Refused by --cppl-emit-erased-header: clauses on a function that is not
 * verified are refused in any C++L unit, so they are not erased either. */
inline int half(int value) expects (value >= 0);
