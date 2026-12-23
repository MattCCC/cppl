// Only the statement of a Law quantifies over a quotient: a definition would observe representatives
// that no independence claim covers (SPEC.md SCHEMA-086, SCHEMA-087). Accepted twin: the Law
// `everywhere` in the unit `pointwise` of e2e/typed_quotients.sh.

@quotient Pointwise(@Z x, @Z y) = forall(@N k){x + toInt(k) == y + toInt(k)};
@def alone(Pointwise a) : @Prop = forall(Pointwise b){b == a};

law repeated(Pointwise a) expects (h : alone(a)) proves (alone(a));

int main() {
    return 0;
}
