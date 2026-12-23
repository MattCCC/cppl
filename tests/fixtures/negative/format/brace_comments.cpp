// Out of layout: `cppl-format --check` refuses this unit. Comments stand on the
// line of the `{` and of the `}` of a case analysis, of its arms and of a
// binding, at the top of a proof, inside an arm and in a verified body. Each
// once moved to a line of its own (format/format_meaning.sh).

enum class Flag { on, off };

proof named(unsigned x) proves (x == x)
{
  let outer : x == x = { // the claim itself
      let inner : x == x = { /* at once */ refl; } // the inner one
      /* nothing is left */ exact inner; /* but this */
  } // the outer one
  exact outer;
}

proof counted(unsigned n) proves (n == n)
{
  induction n { // on the count
      zero => { // the base
          refl; /* by computation,
                   as every closed claim */
      } // the base is done
      successor(pred) => { refl; } /* the step, too */
  } // every count
}

proof both(bool a, bool b) proves (a == a)
{
  cases a {
      true => {
          cases b { /* the other one */
              true => { refl; } // both
              false => { refl; } // one of them
          } // either way
      }
      false => { refl; }
  }
}

verified int paths(Flag f) ensures (result == 0)
{
  cases f { // which way it points
      Flag::on => {}
      Flag::off => { // nothing to do
      }
      unnamed(v) => {}
  } /* every state */ // and no other
  return 0;
}

int main() {
    return paths(Flag::on);
}
