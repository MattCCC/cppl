/* Refused by --cppl-emit-erased-header unless HALF_NARROW is defined: the
 * contract encloses a line the configuration does not read, so the reading
 * cannot show what deleting it deletes. */
verified int half(int value)
    expects (value >= 0
#ifdef HALF_NARROW
             && value <= 100
#endif
             )
    ensures (result >= 0);
