// Out of layout: `cppl-format --check` refuses this unit. The statements of an
// arm and of a binding's body are spaced, broken and as long as any statement
// at the top of a proof's body may be. They were once copied as written: a
// binding over two lines was joined onto one of any length, and a call kept
// its operators and its line breaks (format/format_meaning.sh).

law same_number(unsigned first_number, unsigned second_number) proves (first_number == first_number);

law stays(unsigned n, unsigned long size) proves (n == n);

proof in_an_arm(bool b, unsigned first_number, unsigned second_number) proves (first_number == first_number)
{
    cases b {
        true => {
            let the_first_one : first_number == first_number
                = same_number(first_number, second_number * second_number + second_number + second_number + 1u);
            exact  the_first_one ;
        }
        false => { exact same_number(first_number,second_number*second_number+1u); }
    }
}

proof in_a_binding(unsigned first_number, unsigned second_number) proves (first_number == first_number)
{
    let outer : first_number == first_number = {
        let the_first_one = same_number(first_number, (second_number + second_number) * (second_number + second_number + 1u) + second_number);
        exact same_number(
first_number,
first_number);
    }
    exact outer;
}

proof in_both(bool b, unsigned n) proves (n == n)
{
    let outer : n == n = {
        cases b {
            true => {
                exact stays(n,sizeof("a string literal is never parted, however far beyond the end of a line it reaches, in an arm"));
            }
            false => {
                let inner : n == n = { exact stays( n , 2ul+2ul ); }
                exact inner;
            }
        }
    }
    exact outer;
}

proof with_an_assumption(bool b, unsigned n) proves (n == 0u ==> n == 0u)
{
    cases b {
        true => { assume none : n==0u; exact none; }
        false => { assume none : n  ==  0u; exact   none; }
    }
}

int main() {
    return 0;
}
