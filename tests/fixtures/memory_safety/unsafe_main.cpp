// An executable whose only definition is a declared unsafe `main`: a closed
// domain (RFC 0031 MSP-042) whose claim is Unchecked under the memory-safe
// policy and Rejected under the strict one.
unsafe int main() {
    return 0;
}
