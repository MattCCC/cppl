// A trusted law admits a capability whatever the pointer is; one under a null
// test is stated only by a contract's precondition (SPEC.md VERIFIED-046).
// tests/negative/nullable_capabilities.sh pins the refusal.

trusted law device_flag(bool* flag)
    proves (flag == nullptr || writable(flag));

int main() {
    return 0;
}
