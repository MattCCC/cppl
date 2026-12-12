/* Refused by --cppl-emit-erased-header: the header it includes carries C++L,
 * which its own erased form keeps, so Clang refuses the erased form. */
#include "included_construct.h"

int twice(int value);
