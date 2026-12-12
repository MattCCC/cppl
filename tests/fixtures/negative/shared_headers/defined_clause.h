/* Refused by --cppl-emit-erased-header: a macro whose replacement holds a
 * clause would bring it back wherever it is used. */
#define HALF_CONTRACT expects (value >= 0)

int half(int value);
