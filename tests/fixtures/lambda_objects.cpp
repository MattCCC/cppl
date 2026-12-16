// Objects captured by copy, passed to and returned from lambdas (SPEC.md B.23
// EXPR-029, F.13, X.78 CONSTRUCT-078).
//
// A copy of an object a lambda captures holds each member as it was where the
// closure was created, whichever member is written since, and the body's name
// for the object means that copy; where the body calls another lambda, that
// one's names mean what they mean where it is written. A parameter by value is
// an object of the call's own, and one by reference is the caller's object, each
// member read and written as the caller's. Each function is the accepted twin of
// a false claim in tests/fixtures/negative/lambda_object_claims.cpp, refused by
// tests/negative/lambdas.sh. `main` runs every function.

struct Pair {
    int a;
    int b;
};

verified int sum(const Pair& pair)
    expects (pair.a >= 0 && pair.a < 1000 && pair.b >= 0 && pair.b < 1000)
    ensures (result == pair.a + pair.b)
{
    return pair.a + pair.b;
}

// ---- copies ---------------------------------------------------------------------

// SPEC: CONSTRUCT-078, EXPR-029
verified int copied_before_write(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 57)
{
    Pair pair{x, 7};
    auto total = [pair]() {
        return pair.a + pair.b;
    };
    pair.a = 50;
    return total() + pair.a;
}

// The `=` default copies each object the body names; one parameter is written
// here and the other never is.
// SPEC: CONSTRUCT-078, EXPR-029
verified int copied_by_default(Pair written, Pair kept)
    expects (written.a == 1 && kept.a == 2)
    ensures (result == 3)
{
    auto total = [=]() {
        return written.a + kept.a;
    };
    written.a = 50;
    return total();
}

// A lambda called where it is written copies what the object holds there.
// SPEC: CONSTRUCT-078, EXPR-029
verified int copied_at_call(Pair pair)
    expects (pair.a == 1 && pair.b == 3)
    ensures (result == 8)
{
    pair.a = 5;
    return [pair]() {
        return pair.a + pair.b;
    }();
}

// An init-capture holds an object of its own.
// SPEC: CONSTRUCT-078, EXPR-029
verified int initialized_objects(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x + 4)
{
    Pair pair{x, 1};
    auto total = [p = pair, q = Pair{x, 3}]() {
        return p.a + p.b + q.a + q.b;
    };
    pair.a = 50;
    return total();
}

// `seen` reads the object itself, where `both` reads its copy.
// SPEC: CONSTRUCT-078, EXPR-029
verified int copy_beside_original(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 70)
{
    Pair pair{x, 0};
    auto seen = [&pair]() {
        return pair.a;
    };
    auto both = [pair, &seen]() {
        const int original = seen();
        return original + pair.a;
    };
    pair.a = 70;
    return both();
}

// SPEC: CONSTRUCT-078, EXPR-029, LOOP-005
verified int copied_before_loop(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x)
{
    Pair pair{x, 0};
    auto first = [pair]() {
        return pair.a;
    };
    int seen = x;
    for (int i = 0; i < 3; ++i)
        invariant (i >= 0 && i <= 3 && seen == x)
        decreases (static_cast<unsigned>(3 - i))
    {
        pair.a = i;
        seen = first();
    }
    return seen;
}

// ---- parameters -----------------------------------------------------------------

// SPEC: CONSTRUCT-078, EXPR-029
verified int passed_by_value(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x + 1)
{
    auto next = [](Pair p) {
        p.a = p.a + 1;
        return p.a;
    };
    const Pair pair{x, 0};
    return next(pair) + pair.a;
}

// SPEC: CONSTRUCT-078, EXPR-029
verified int passed_list(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 2)
{
    auto total = [](Pair p, const Pair& q) {
        return p.a + q.b;
    };
    return total(Pair{x, 1}, Pair{1, 2});
}

// A write through a reference parameter is the caller's object's.
// SPEC: CONSTRUCT-078, EXPR-029, 12.9
verified int written_by_reference(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 9)
{
    auto add = [](Pair& p, int by) {
        p.a = p.a + by;
    };
    Pair pair{x, 4};
    add(pair, 2);
    add(pair, 3);
    return pair.a + pair.b;
}

// SPEC: CONSTRUCT-078, EXPR-029, 12.9
verified int assigned_by_reference(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + 5)
{
    auto set = [](Pair& p, int v) {
        p = Pair{v, 5};
    };
    Pair pair{0, 0};
    set(pair, x);
    return pair.a + pair.b;
}

// A parameter no one writes, read through a reference, and an object handed on
// whole by one.
// SPEC: CONSTRUCT-078, EXPR-029
verified int read_by_reference(Pair given, int x)
    expects (given.a == 1 && x >= 0 && x < 100)
    ensures (result == x + 5)
{
    auto first = [](const Pair& p) {
        return p.a;
    };
    auto total = [](const Pair& p) {
        return sum(p);
    };
    const Pair pair{x, 4};
    const int whole = total(pair);
    return first(given) + whole;
}

// ---- results --------------------------------------------------------------------

// SPEC: CONSTRUCT-078, EXPR-029
verified int returned_object(int x)
    expects (x >= 0 && x < 100)
    ensures (result == x + x + 3)
{
    auto make = [x](int v) {
        return Pair{x, v};
    };
    const Pair pair = make(3);
    return pair.a + pair.b + make(4).a;
}

// A return of a local copies it, and each path returns an object of its own.
// SPEC: CONSTRUCT-078, EXPR-029
verified int returned_copy(Pair given)
    expects (given.a >= 0 && given.a < 100 && given.b >= 0 && given.b < 100)
    ensures (result >= given.a && result >= given.b)
{
    auto ordered = [](Pair p) {
        if (p.a >= p.b) {
            return p;
        }
        Pair swapped{p.b, p.a};
        return swapped;
    };
    const Pair pair = ordered(given);
    return pair.a;
}

int main() {
    const bool copies = copied_before_write(3) == 60 && copied_by_default(Pair{1, 0}, Pair{2, 0}) == 3 &&
                        copied_at_call(Pair{1, 3}) == 8 && initialized_objects(3) == 10 &&
                        copy_beside_original(3) == 73 && copied_before_loop(3) == 3;
    const bool parameters = passed_by_value(3) == 7 && passed_list(3) == 5 && written_by_reference(3) == 12 &&
                            assigned_by_reference(3) == 8 && read_by_reference(Pair{1, 0}, 3) == 8;
    const bool results = returned_object(3) == 9 && returned_copy(Pair{3, 4}) == 4 && returned_copy(Pair{4, 3}) == 4;
    return copies && parameters && results ? 0 : 1;
}
