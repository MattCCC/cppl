// Out of layout: `cppl-format --check` refuses this unit. C++ joins the `>`
// that closes the arguments of a type to the `=` after it, where C++L reads two
// tokens (GRAMMAR.md 3.1), so the `=` is spaced as it is after any other type
// (format/format_meaning.sh).

@def same(@Seq<@Z> s):@Seq<@Z>=s;
@def nested(@Seq<@Seq<@Z>> s) :@Seq<@Seq<@Z>>=s;
@def small(@N n,@Fin<n> i):@Fin<n>=i;
@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@lift lengths(Length a):@Seq<@N>=@Seq<@N>{size(a)};

law sequences(@Seq<@Z> s, @Seq<@Seq<@Z>> w)
    proves (same(s) == s && nested(w) == w);
law index(@N n, @Fin<n> i)
    proves (value(small(n, i)) == value(i));
law lifted(Length a, Length b)
    expects (a == b)
    proves (lengths(a) == lengths(b));

law bound(@Seq<@Z> s)
    proves (same(s) == s)
{
    let t:@Seq<@Z>=same(s);
    let u:@Seq<@Seq<@Z>>=nested(@Seq<@Seq<@Z>>{t});
}

int main() {
    return 0;
}
