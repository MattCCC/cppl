/* A header shared with C and C++ consumers only: Objective-C and
 * Objective-C++ do not read it, and erasing it says so. */
#ifdef __OBJC__
#error "not an Objective-C header"
#endif

#ifdef __cplusplus
extern "C" {
#endif

verified int quarter(int value) expects (value >= 0) ensures (result <= value);

#ifdef __cplusplus
}
#endif
