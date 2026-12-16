// SPEC: CXXTYPE-008
// The domain is written as an '@' and a name a macro puts together, which the
// macro `Z` changes on the way: read as it expands, the law would range over
// the natural numbers.
#define Z N
#define DOMAIN_OF(name) @name

law signed_is_not_natural(DOMAIN_OF(Z) x)
    proves (x >= 0);

int main() {
    return 0;
}
