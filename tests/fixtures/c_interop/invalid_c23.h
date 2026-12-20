/* The C++ modes and the default C mode cannot see this error. */
#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 202311L
int invalid_c23_array[-1];
#endif

verified unsigned bridge_clip(unsigned value) ensures (result <= 255u);
