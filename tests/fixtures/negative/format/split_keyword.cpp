// Out of layout: `cppl-format --check` refuses this unit. Its case splits and
// its induction are written with the brace below the subject, at other
// indentations, one after another, one word a line and with a comment between
// the subject and the brace. Formatting keeps every letter of each and leaves
// no brace inside a comment (format/format_meaning.sh).

enum class Flag { on, off };

verified int brace_below(Flag f)
  ensures (result == 0)
{
  cases f
  {
    Flag::on => {}
    Flag::off => {}
    unnamed(v) => {}
  }
  return 0;
}

verified int two_in_a_row(Flag f, Flag g)
  ensures (result == 0)
{
  cases f {
    Flag::on => {}
    Flag::off => {}
    unnamed(v) => {}
  }
  cases g {
    Flag::on => {}
    Flag::off => {}
    unnamed(w) => {}
  }
  return 0;
}

verified int a_word_a_line(Flag f)
    ensures (result == 0)
{
cases
f
{
Flag::on => {}
Flag::off => {}
unnamed(v) => {}
}
return 0;
}

verified int too_deep(Flag f)
    ensures (result == 0)
{
            cases f
            {
                Flag::on => {}
                Flag::off => {}
                unnamed(v) => {}
            }
    return 0;
}

verified int a_line_comment_after_the_subject(Flag f)
    ensures (result == 0)
{
  cases f // which way the flag points
        {
    Flag::on => {}
    Flag::off => {}
    unnamed(v) => {}
  }
  return 0;
}

verified int a_block_comment_after_the_subject(Flag f)
    ensures (result == 0)
{
  cases f /* which way */
  {
    Flag::on => {}
    Flag::off => {}
    unnamed(v) => {}
  }
  return 0;
}

proof by_induction(unsigned n)
  proves (n == n)
{
  induction n
  {
    zero =>
    {
      refl;
    }
    successor(pred) =>
    {
      refl;
    }
  }
}

int main()
{
  return brace_below(Flag::on) + two_in_a_row(Flag::on, Flag::off) + a_word_a_line(Flag::off) + too_deep(Flag::on) +
         a_line_comment_after_the_subject(Flag::on) + a_block_comment_after_the_subject(Flag::off);
}
