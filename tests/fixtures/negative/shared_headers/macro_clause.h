/* Refused by --cppl-emit-erased-header (tests/negative/erased_headers.sh): a
 * clause a macro spells has no written text erasure could delete. */
#define HALF_REQUIRES(condition) expects (condition)

verified int half(int value) HALF_REQUIRES(value >= 0);
