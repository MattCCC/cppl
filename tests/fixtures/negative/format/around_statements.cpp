// Out of layout: `cppl-format --check` refuses this unit. A case split stands
// where any other statement may: as the unbraced body of an `if` inside another
// one and of an `else`, under a `case` label, on the line of its function's `{`
// and between two statements of one line. A loop with an invariant stands below
// an `if`, and a binding does not fit on one line. The lines around them were
// once laid out as if nothing stood there (format/format_meaning.sh).

enum class Flag { on, off };

verified unsigned below_if(Flag f, bool a, bool b, unsigned n) ensures (result == 0u)
{
    unsigned y = n;
    if (a)
        if (b)
            cases f { Flag::on => {} Flag::off => {} unnamed(v) => {} }
    if (y > 9u) {
        y = 9u;
        y = 8u;
    }
    if (a)
        y = 1u;
    else cases f { Flag::on => {} Flag::off => {} unnamed(w) => {} }
    y = 0u;
    return y;
}

verified int below_label(Flag f, int x) ensures (result == 0)
{
    switch (x) {
        case 1:
            cases f { Flag::on => {} Flag::off => {} unnamed(v) => {} }
            break;
        default:
            break;
    }
    return 0;
}

verified int on_one_line(Flag f) ensures (result == 0) { cases f { Flag::on => {} Flag::off => {} unnamed(v) => {} } return 0; }

verified int between(Flag f) ensures (result == 0)
{
    int y = 0; cases f { Flag::on => {} Flag::off => {} unnamed(v) => {} } return y;
}

verified unsigned counted(bool b, unsigned n) ensures (result == 0u)
{
    unsigned i = 0u;
    if (b)
        while (i < n) invariant (i <= n) decreases (n - i) { ++i; }
    return 0u;
}

law same_number(unsigned first_number, unsigned second_number) proves (first_number == first_number);

proof bound(unsigned first_number, unsigned second_number) proves (first_number == first_number)
{
    let the_first_one : first_number == first_number = same_number(first_number, second_number * second_number + second_number + 1u); exact the_first_one;
}

int main() {
    return on_one_line(Flag::on);
}
