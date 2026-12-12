/* Refused by --cppl-emit-erased-header unless HALF_STRICT is defined: then
 * every mode reads the contract; otherwise no mode reads it, so erasure cannot
 * tell what it is. */
#ifdef HALF_STRICT
verified int half(int value) expects (value >= 0);
#else
int half(int value);
#endif
