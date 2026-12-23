// SPEC: EXPR-020
// Refused as the operand it is: a comma expression beside `==>`, or beneath the
// `!` of the author, is not the whole proposition, and it is not modeled there.

law premise(int a, int b)
    proves ((a == b, b == b) ==> a == a);

law conclusion(int a, int b)
    proves (forall (int i) { i == i ==> (a == b, b == b) });

law denied(int a, int b)
    proves (forall (int i) { !(a == b, b != b) });

int main() {
    return 0;
}
