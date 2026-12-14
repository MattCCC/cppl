// Resource specification intrinsics of the memory safety profile (SPEC.md
// MEM-024 to MEM-030), each where a rule admits it. Under the profile each is
// read as the intrinsic and refused by name, since no certificate is checked
// for one yet (RFC 0031 MSP-055). Outside the profile none of the five names
// is an intrinsic, and each is the ordinary C++ it always was: here, a name
// nothing declares. tests/negative/resource_intrinsics.sh pins each refusal in
// C++17, C++20 and C++23.

verified void consume(int* p)
    expects (owns(p));

verified void observe(int* p, int* q, int n)
    expects (n > 0 && alive(p) && aliases(p, q) && disjoint(p, n, q, n));

verified int* lend(int* p)
    expects (readable(p))
    ensures (borrows(result, p));

// Ordinary lookup finds the member of the same name as well, so the clause is
// ambiguous and refused (MEM-026), never compiled as an unchecked call.
struct Tracker {
    bool alive(int* p) const;

    verified void watch(int* p) const
        expects (alive(p));
};
