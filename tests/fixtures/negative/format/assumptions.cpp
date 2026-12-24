// Out of layout: `cppl-format --check` refuses this unit. An assumption stands
// in every place one may, with a space on one side of its colon or on none,
// with more than one, over several lines and with comments between its words.
// The formatter once put one space before the colon at the top of a proof,
// `assume h :P;`, and left one in an arm or in a binding's body as written
// (format/format_meaning.sh).

proof at_the_top(unsigned n) proves (n == 0u ==> n == 0u)
{
    assume none:n == 0u;
    exact none;
}

proof on_lines_of_their_own(unsigned n) proves (n == 0u ==> n == 0u)
{
    assume
        none
      :
    n == 0u
    ;
    exact none;
}

proof with_comments(unsigned n) proves (n == 0u ==> n == 0u)
{
    assume/* its name */none// and what it states
        :/* as given */n == 0u/* no more */;
    exact none;
}

proof of_two_premises(unsigned n, unsigned m) proves (n == 0u ==> m == 1u ==> n == 0u)
{
    assume first :n == 0u; // the one the claim follows from
    assume second: m == 1u;
    exact first;
}

proof in_an_arm(bool b, unsigned n) proves (n == 0u ==> n == 0u)
{
    cases b {
        true => { assume none:n == 0u; exact none; }
        false => {
            assume  none  :  n == 0u  ;
            exact none;
        }
    }
}

proof in_a_binding(unsigned n) proves (n == 0u ==> n == 0u)
{
    let outer : n == 0u ==> n == 0u = { assume none :n == 0u; exact none; }
    exact outer;
}

int main() {
    return 0;
}
