// Out of layout: `cppl-format --check` refuses this unit. Clauses too long for
// a line, in a class, below an `if` without braces and in a Law: each further
// line is aligned behind the `(` of its clause, a premise that holds a
// quantifier or a line break written between two premises notwithstanding, and
// the lines of a comment move with it (format/format_meaning.sh).

struct Gauge {
    unsigned level = 0u;

verified unsigned highest(unsigned first,unsigned second,unsigned third,unsigned fourth) const expects(first<=second&&second<=third&&third<=fourth&&fourth<1000u&&first<1000u) ensures(result>=first&&result>=second&&result>=third&&result>=fourth&&(result==fourth||result>fourth)) { return fourth; }
};

verified unsigned lowered(unsigned start,bool wanted) ensures(result<=start)
{
    unsigned left=start;
    if(wanted)
        while(left>10u) invariant(left<=start/* never
                                                 above it */&&(left>10u||left<=10u)&&(start>10u||start<=10u)&&(left<=start||left>start)&&(left>5u||left<=5u)) decreases(left) {left=left-1u;}
    return left;
}

law long_premise(@Fn<@N,@Prop> P,@N i,@N k)
    expects(all:forall(@N first,@N second){first+second<=second+first+first+second ==> P(first+second) ==> P(second+first)},
        below:i<k,
      above:k>i,same:i==i)
    proves(i<k);

law long_beside(@Fn<@N,@Prop> P,@N alpha,@N beta) expects(all:forall(@N j){j<alpha ==> P(j)},below:alpha+beta<beta+alpha+@N(1),other:beta<alpha+beta+@N(1)) proves(beta<alpha+beta+@N(1));
