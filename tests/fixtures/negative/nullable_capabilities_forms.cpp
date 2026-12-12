// Forms of a capability under a null test this implementation does not read
// (SPEC.md VERIFIED-046): the sized form and a test of another pointer.
// tests/negative/nullable_capabilities.sh pins each refusal.

verified void sized(bool* flags, int n)
    expects (flags == nullptr || writable(flags, n))
{
}

verified void other_pointer(bool* out, bool* other)
    expects (other == nullptr || writable(out))
{
}

int main() {
    return 0;
}
