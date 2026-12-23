// Out of layout: `cppl-format --check` refuses this unit. The header of each
// binding stands on several lines, so the `{` of its body or its right-hand
// side is written below the name it binds. Formatting keeps every brace
// (format/format_meaning.sh).

law same(unsigned x)
    proves (x == x);

proof a_part_a_line(unsigned x)
    proves (x == x)
{
  let h
    : x == x
    = {
    refl;
  }
  exact h;
}

proof the_brace_below(unsigned x)
    proves (x == x)
{
    let h :
        x == x =
    {
        refl;
    }
    exact h;
}

proof a_word_a_line(unsigned x)
    proves (x == x)
{
let
h
:
x == x
=
{
refl;
}
exact h;
}

proof without_a_body(unsigned x)
    proves (x == x)
{
  let h
    : x == x
    = same(x);
  exact h;
}

proof one_in_another(unsigned x)
    proves (x == x)
{
  let outer
    : x == x
    = {
    let inner
      : x == x
      = {
      refl;
    }
    exact inner;
  }
  exact outer;
}

proof in_an_arm(unsigned n, unsigned x)
    proves (n == n)
{
  induction n {
    zero => {
      let h
        : x == x
        = {
        refl;
      }
      refl;
    }
    successor(pred) => {
      refl;
    }
  }
}

int main()
{
  return 0;
}
