// Out of layout: `cppl-format --check` refuses this unit. Each case split or
// induction here stands inside an arm or a binding's body, with a comment
// between its subject and the `{` of its arms, the brace below the subject or
// a word on a line each. Formatting leaves no brace inside a comment
// (format/format_meaning.sh).

enum class Flag { on, off };

proof a_line_comment_before_the_brace(bool a, bool b)
    proves (a == a)
{
    cases a {
        true => {
          cases b // the second one
          {
            true => {
              refl;
            }
            false => {
              refl;
            }
          }
        }
        false => {
            refl;
        }
    }
}

proof a_block_comment_before_the_brace(bool a, bool b)
    proves (a == a)
{
    cases a {
        true => {
            cases b /* the second one */
            {
                true => {
                    refl;
                }
                false => {
                    refl;
                }
            }
        }
        false => {
            refl;
        }
    }
}

proof in_the_body_of_a_binding(unsigned n)
    proves (n == n)
{
    let h : n == n = {
      induction n // by its size
              {
        zero => {
          refl;
        }
        successor(pred) => {
          refl;
        }
      }
    }
    exact h;
}

proof a_word_a_line(bool a, bool b)
    proves (a == a)
{
    cases a {
        true => {
cases
b
{
true => {
refl;
}
false => {
refl;
}
}
        }
        false => {
            refl;
        }
    }
}

verified int in_a_verified_body(Flag f, Flag g)
    ensures (result == 0)
{
    cases f {
        Flag::on => {
          cases g // the second flag
          {
            Flag::on => {}
            Flag::off => {}
            unnamed(w) => {}
          }
        }
        Flag::off => {}
        unnamed(v) => {}
    }
    return 0;
}

int main()
{
  return in_a_verified_body(Flag::on, Flag::off);
}
