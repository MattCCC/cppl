// Out of layout: `cppl-format --check` refuses this unit. Its macros hold the
// arrow of a proof arm and of a match arm, which clang-format reads as `=`
// and `>` and writes apart. Each directive is left as written, its spacing
// included, while the code around it is laid out
// (format/format_meaning.sh).

#define OTHERS Flag::off => {} unnamed(v) => {}
#define  FLIPPED( c )  match(c) {Red=>Blue, Blue  =>  Red}

enum class Flag { on, off };

@inductive Color {
    Red;
    Blue;
}

@def flip(Color c) : Color = FLIPPED(c);

law twice(Color c) proves (flip(flip(c)) == c);

verified int f(Flag f) ensures (result == 0)
{
    cases f {
        Flag::on => {}
        OTHERS
    }
    return 0;
}

int main()
{
  return f(Flag::on);
}
