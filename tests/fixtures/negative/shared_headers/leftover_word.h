/* Refused by --cppl-emit-erased-header: C++L recognizes no construct with an
 * attribute between `verified` and its return type, so `verified` is left in
 * the erased form, and Clang, reading that form, refuses it. An attribute
 * before `verified` is read, as C++ places it (RFC 0032 CLI-029). */
#define HALF_API __attribute__((visibility("default")))

verified HALF_API int half(int value) expects (value >= 0);
