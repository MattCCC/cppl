// SPEC: TUBOUND-005. The imported identity does not increment its argument.
verified unsigned preserve(unsigned value) ensures (result == value);
verified unsigned consume(unsigned value) ensures (result == value + 1u) {
    return preserve(value);
}
