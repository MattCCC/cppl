// An exception object whose construction runs code the verifier does not
// model is refused rather than assumed harmless (SPEC.md EXCEPT-001).

struct Failure {
    explicit Failure(int code) : code(code * 2) {}
    int code;
};

verified int checked(int x)
    ensures (result >= 0)
{
    if (x < 0)
        throw Failure(x);
    return x;
}

int main() {
    return 0;
}
