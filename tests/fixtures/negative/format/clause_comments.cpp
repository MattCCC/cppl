// Out of layout: `cppl-format --check` refuses this unit. Comments stand in
// every place of a contract: on the line of the declarator and of each clause,
// between clauses, before a clause's parenthesis, after the last clause and in
// front of the brace, of the `;` or of the mem-initializers that follow it.
// Each once went missing, or lost its first half where it held a URL
// (format/format_meaning.sh).

verified int bounded(int x) /* the input */ // as given
  // the premise
      /* of a caller,
         on two lines */
 expects /* the caller owes this */ (x > 0) /* see http://example.com/bound */ expects(x<9) // both ends
        ensures // what it is worth
   (result == x)   // no more

     // and no less
{
    return x;
}

law reflexive(int x) // stated of every value
proves (x == x) // concluded
;

law proven(int x)
proves (x == x)
// by the body
{
refl;
}

struct Meter {
    int level;

    verified Meter(int start) // where it begins
      expects (start > 0) // never empty
      : level(start) {}

    verified int read() const // changes nothing
        ensures (result == this->level) /* as it is */
    { return level; }
};

verified unsigned drained(unsigned n)
    ensures (result == 0u)
{
    while (n > 0u) // until it is empty
    /* nothing is
       known of n */
        invariant (true) /* always */ decreases (n) // by one
    {
        --n;
    }
    return n;
}

proof held(int x) // the claim
  proves /* that */ (x == x) // of itself
    // and of nothing else
{
    refl;
}

int main() {
    return bounded(1) - 1;
}
