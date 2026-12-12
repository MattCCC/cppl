// What a capability held only where a pointer is not null cannot let through
// (SPEC.md VERIFIED-046): a write with no test, on the route that found the
// pointer null, after a test of another pointer, through a nullable capability
// of another kind, and a nullable pointer handed to a callee that owes the
// capability whatever the pointer is. tests/negative/nullable_capabilities.sh
// pins each refusal.

verified void unchecked(bool* out)
    expects (out == nullptr || writable(out))
{
    *out = false;
}

verified void null_route(bool* out)
    expects (out == nullptr || writable(out))
{
    if (out == nullptr) {
        *out = false;
    }
}

verified void other_tested(bool* out, bool* other)
    expects (out == nullptr || writable(out))
{
    if (other != nullptr) {
        *out = false;
    }
}

verified void read_only(bool* out)
    expects (out == nullptr || readable(out))
{
    if (out != nullptr) {
        *out = false;
    }
}

verified void strict(bool* flag)
    expects (writable(flag))
{
    *flag = true;
}

verified void nullable_to_strict(bool* flag)
    expects (flag == nullptr || writable(flag))
{
    if (flag != nullptr) {
        strict(flag);
    }
}

int main() {
    return 0;
}
