// SPEC: PROOF-015, PROOF-016
// Inside the body of `local` the premise of `step` stands, so the first
// `exact` is accepted. It goes out of scope with that body, and what stands at
// the second `exact` does not establish it. Twin of `inside_let` in
// exact_premises.cpp.
law step(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u);

proof escaped_premise(unsigned x)
    proves (x != 3u ==> x + 1u <= 10u)
{
    let local : x < 10u ==> x + 1u <= 10u = {
        assume small : x < 10u;
        exact step(x);
    }
    assume other : x != 3u;
    exact step(x);
}

int main() {
    return 0;
}
