/* Refused by --cppl-emit-erased-header: C++L recognizes no construct after an
 * attribute, so `verified` is left in the erased form, and Clang, reading that
 * form, refuses it. */
#define HALF_API __attribute__((visibility("default")))

HALF_API verified int half(int value) expects (value >= 0);
