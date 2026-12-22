// SPEC: FORALL-002
// The twin of canonical_syntax.cpp: the last postcondition of larger groups
// its implications to the left, which a result of zero does not meet.
// SPEC: FORALL-002 FORALL-003 CONTRACT-024 PROOF-018 PROOF-019 SCHEMA-030 SCHEMA-077 SCHEMA-078
// The syntax of C++L 1.2.0 in one program, from source through evidence,
// recheck, erasure and a native run: `==>` and `<==>` by their precedence
// beside C++ member access, repeated contract clauses, `let` proof and value
// bindings, member and index notation in mathematical Laws, and Laws and
// premises invoked by call syntax.

#include <iostream>

// Member access on either side of `==>`, several `expects` and `ensures`.
struct Gauge {
    int level;

    verified int clamped() const
        expects (this->level >= 0)
        expects (this->level <= 1000)
        ensures (this->level > 9 ==> result == 9)
        ensures (this->level <= 9 ==> result == this->level)
    {
        if (level > 9) {
            return 9;
        }
        return level;
    }
};

// `==>` associates to the right: the last postcondition holds only read as
// `x > 0 ==> (y > 0 ==> result > 0)`.
verified int larger(int x, int y)
    expects (x >= 0)
    expects (y >= 0)
    ensures (result >= x && result >= y)
    ensures ((x > 0 ==> y > 0) ==> result > 0)
{
    return x > y ? x : y;
}

// `&&` binds tighter than `<==>`: the postcondition holds only read as
// `result <==> ((a ==> b) && (b ==> a))`.
verified bool agree(bool a, bool b)
    ensures (result <==> (a ==> b) && (b ==> a))
{
    return a == b;
}

pure unsigned identity(unsigned x) {
    return x;
}

// A Law invoked by call syntax, its proposition inferred or stated.
law step(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u);

proof stepped(unsigned x)
    proves (x < 5u ==> x + 1u <= 10u)
{
    assume small : x < 5u;
    let s = step(x);
    exact s;
}

proof stated(unsigned x)
    proves (x < 5u ==> x + 1u <= 10u)
{
    assume small : x < 5u;
    let s : x + 1u <= 10u = step(x);
    exact s;
}

// A binding proved by a body, then instantiated by call syntax.
law identity_everywhere(unsigned x)
    proves (identity(x) == x)
{
    let every : forall (unsigned y) { identity(y) == y } = {
        refl;
    }
    let here = every(x);
    exact here;
}

// A value binding read by a later binding.
law step_up(@Z x, @Z y)
    expects (x < y)
    proves (x + 1 <= y);

proof step_up_named(@Z x, @Z y)
    proves (x < y ==> x + 1 <= y)
{
    assume lower : x < y;
    let above : @Z = x + 1;
    let fits : above <= y = step_up(x, y);
    exact fits;
}

// A mathematical Law naming a term and invoking its premise.
law named(@Type T, @Fn<T, T, T> op, T a, T b)
    expects (idem : forall(T x){op(x,x)==x})
    proves (op(op(a, b), op(a, b)) == op(a, b))
{
    let s : T = op(a, b);
    exact idem(s);
}

// Repeated premises and index notation in mathematical Laws.
law between(@N x, @N y)
    expects (a : x == y)
    expects (b : y == @N(3))
    proves (x == @N(3));

law indexed(@Type T, @Seq<T> s, @N i, T x)
    expects (h : i < s.size())
    expects (s[i] == x)
    proves (x == at(s, i, h));

int main() {
    const Gauge high{12};
    const Gauge low{4};
    std::cout << high.clamped() << ' ' << low.clamped() << ' ' << larger(3, 7) << ' ' << agree(true, false) << "\n";
    return 0;
}
