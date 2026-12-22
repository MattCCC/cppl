// A proof states its premises in its proposition, and it is never trusted.
proof with_premise(unsigned x)
    expects (x < 5u)
    proves (x < 10u)
{
    assume h : x < 5u;
    exact h;
}

trusted proof assumed_fact(unsigned x)
    proves (x + 0u == x);

int main() {
    return 0;
}
