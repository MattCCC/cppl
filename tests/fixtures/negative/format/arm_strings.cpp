// Out of layout: `cppl-format --check` refuses this unit. Each string literal
// here holds a line break, as a raw string or continued with a backslash, in
// an arm, in a binding's body and in the body of a binding inside an arm, so
// the whitespace after the break is part of the value the proof measures.
// Formatting indents the statement and leaves the literal as written
// (format/format_meaning.sh).

law stays(unsigned long a, unsigned long b)
    expects (a == b)
    proves (a == b);

proof in_an_arm(bool b, unsigned long n)
    proves (n == 4ul ==> n == sizeof(R"(a
b)"))
{
  cases b {
    true => {
      assume h : n == 4ul;
      exact stays(n, sizeof(R"(a
b)"));
    }
    false => {
      assume h : n == 4ul;
      exact h;
    }
  }
}

proof with_spaces_and_a_blank_line(bool b, unsigned long n)
    proves (n == 10ul ==> n == sizeof(R"(a

   b
 )"))
{
  cases b {
    true => {
      assume h : n == 10ul;
      exact stays(n, sizeof(R"(a

   b
 )"));
    }
    false => {
      assume h : n == 10ul;
      exact h;
    }
  }
}

proof in_the_body_of_a_binding(unsigned long n)
    proves (n == 4ul ==> n == sizeof(R"(a
b)"))
{
  let all : n == 4ul ==> n == sizeof(R"(a
b)") = {
      assume h : n == 4ul;
      exact stays(n, sizeof(R"(a
b)"));
  }
  exact all;
}

proof in_a_binding_inside_an_arm(bool b, unsigned long n)
    proves (n == 4ul ==> n == sizeof(R"(a
b)"))
{
  cases b {
    true => {
      let all : n == 4ul ==> n == sizeof(R"(a
b)") = {
          assume h : n == 4ul;
          exact stays(n, sizeof(R"(a
b)"));
      }
      exact all;
    }
    false => {
      assume h : n == 4ul;
      exact h;
    }
  }
}

proof continued_with_a_backslash(bool b, unsigned long n)
    proves (n == 6ul ==> n == sizeof("a\
   b"))
{
  cases b {
    true => {
      assume h : n == 6ul;
      exact stays(n, sizeof("a\
   b"));
    }
    false => {
      assume h : n == 6ul;
      exact h;
    }
  }
}

int main()
{
  return 0;
}
