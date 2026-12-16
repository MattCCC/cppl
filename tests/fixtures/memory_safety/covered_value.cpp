// A definition the profile covers in a C++ unit. Compiled as Objective-C++
// (`-x objective-c++`), whose runtime semantics the profile does not model, the
// same definition is refused (RFC 0031 MSP-002, RFC 0032 7).
verified unsigned covered_value(unsigned x)
    ensures (result == x)
{
    return x;
}
