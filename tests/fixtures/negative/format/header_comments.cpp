// Out of layout: `cppl-format --check` refuses this unit. Comments stand
// between the words of a binding's header, before and after the arrow of an
// arm, among its binders, between the words of an omitted case and before the
// predicate of a refinement. Each once went missing (format/format_meaning.sh).

type Positive = int where/* the bound */(self>0);
type Small = int where // and the other bound
  (self < 10 /* strictly */);

pure constexpr bool flip(bool b) {
    return !b;
}

law same(unsigned x) proves (x == x);

proof named(unsigned x) proves (x == x)
{
  let/* its name */h : x == x = same(x);
  let g/* what it states */: x == x // needed below
  = /* the law */ same(x);
  let f = // by the law alone
      same(x);
  exact h;
}

proof nested(unsigned x) proves (x == x)
{
  let outer : x == x = // by reflexivity
  {
      let inner : x == x /* the same */ = {
      refl;
      }
      exact inner;
  }
  exact outer;
}

proof counted(unsigned n) proves (n == n)
{
    induction n {
        zero /* the base */ => /* at once */ { refl; }
        successor( /* the one before */ pred ) => // the step
        { refl; }
    }
}

proof flipped(bool b) proves (b ==> flip(b) == false)
{
    assume given : b;
    cases b {
        true // as given
        => { assume h : b; rewrite h; refl; }
        omit /* the other */ false by // what was assumed
            contradiction given;
    }
}

verified int bounded(Positive a, Small b) ensures (result == 0)
{
    return 0;
}

int main() {
    return bounded(1, 2);
}
