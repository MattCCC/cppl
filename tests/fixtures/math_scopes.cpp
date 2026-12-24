// Mathematical declarations in namespaces (SPEC.md SCOPE-001, SCOPE-002,
// SCHEMA-018). A definition, a type and a constructor of a namespace are found
// in it and in the namespaces within it.
#include <cstdio>

@def counted(@N x) : @N = x + @N(1);

namespace geometry {
@def related(@Type T, T a, T b) : @Prop = a == b;
law related_turned(@Type T, T a, T b)
    expects (h : related(T, a, b))
    proves (related(T, b, a));

// A definition of the file, and one of the namespace around this one.
namespace plane {
law counted_here(@Type T, @N x)
    proves (counted(x) == x + @N(1));
law related_here(@Type T, T a)
    proves (related(T, a, a));
} // namespace plane

inline int area(int width, int height) {
    return width * height;
}
} // namespace geometry

// The same namespace again, and one within it by its whole name.
namespace geometry {
law related_again(@Type T, T a)
    proves (related(T, a, a));
}
namespace geometry::plane {
@def doubled(@N x) : @N = x + x;
}
namespace geometry {
namespace plane {
law doubled_sum(@N x, @N y)
    proves (doubled(x) + y == y + doubled(x));
law doubled_twice(@N x, @N y)
    proves (doubled(doubled(x)) + y == y + doubled(doubled(x)))
{
    exact doubled_sum(doubled(x), y);
}
} // namespace plane
} // namespace geometry

namespace signals {
@inductive Light {
    Stop;
    Go;
}
law every_light(@Fn<Light, @Prop> p, Light l)
    expects (s : p(Stop), g : p(Go))
    proves (p(l));

@structure Turning(@Type T) {
    @Fn<T, T> step;
    @Fn<T, T> back;
};
law turned(@Type T, @Instance<Turning<T>> o, T x)
    proves (o.step(x) == o.step(x));
} // namespace signals

// The claims of a quotient are Laws of its namespace (SCHEMA-040), so a Law of
// a class or of another namespace has the name of one.
namespace differences {
@quotient Difference(@Sigma(@Z n){@Z} p, @Sigma(@Z n){@Z} q) = fst(p) + snd(q) == fst(q) + snd(p);
law difference_itself(Difference a)
    proves (a == a);
struct Counter {
    int value;
    law DifferenceSymmetric(int x)
        proves (x == x);
};
} // namespace differences
law DifferenceReflexive(int x)
    proves (x == x);

// What an unnamed or an inline namespace holds is found around it too.
namespace {
@def tripled(@N x) : @N = x + x + x;
}
inline namespace first {
@def fourfold(@N x) : @N = x + x + (x + x);
}
law found_around(@Type T, @N x)
    proves (tripled(x) + fourfold(x) == x + x + x + (x + x + (x + x)));

// The braces of a linkage specification are no scope.
extern "C++" {
@def linked(@N x) : @N = x + x;
}
law linked_sum(@Type T, @N x)
    proves (linked(x) == x + x);

// A proof gives its terms and the binders of its arms names of its own, also
// inside an arm and inside the proof of a binding.
law own_term(@Fn<@N, @Prop> p, @N x)
    expects (h : forall (@N y) { p(y) })
    proves (p(x + x))
{
    let doubled : @N = x + x;
    exact h(doubled);
}
law own_term_inside(@Fn<@N, @Prop> p, @N x)
    expects (h : forall (@N y) { p(y) })
    proves (p(x + x))
{
    let e : p(x + x) = {
        let doubled : @N = x + x;
        exact h(doubled);
    }
    exact e;
}
law own_binder(@Fn<@N, @N> s, @N n)
    expects (z : s(@N(0)) == @N(0), st : forall(@N m){s(m + @N(1)) == s(m) + @N(2)})
    proves (s(n) == @N(2) * n)
{
    induction n {
        zero => {
        }

        successor(doubled) => {
            assume ih : s(doubled) == @N(2) * doubled;
            let related : @N = doubled + @N(1);
            let e : s(related) == s(doubled) + @N(2) = st(doubled);
        }
    }
}

int main() {
    std::printf("%d\n", geometry::area(6, 7));
}
