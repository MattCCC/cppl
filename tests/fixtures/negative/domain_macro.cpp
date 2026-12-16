// SPEC: CXXTYPE-008. Expansion of Z would change the quantifier domain.
#define Z N
law signed_is_not_natural(@Z x)
    proves (x >= 0);
int main() {
    return 0;
}
