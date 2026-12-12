// Objective-C's `@` words in a C++ unit are what they were before
// Objective-C++ units were supported: written where a domain may be, each is
// refused as no C++L mathematical domain (SPEC.md CXXTYPE-005, RFC 0032
// CLI-006).

law ends(@end x)
    proves (true);

law interfaces(@interface x)
    proves (true);

verified int one()
    ensures (result == 1)
{
    return 1;
}
