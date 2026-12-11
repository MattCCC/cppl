// SPEC: REFINEOBL-002, REFINEOBL-007, REFINE-055
//
// A member of a class whose type states a refinement of the whole object owes
// it at each write a member function or a constructor makes, even where a later
// write restores it, and of what a braced mem-initializer leaves; a member a
// constructor default-initializes leaves members no value its refinement could
// be owed of, and an override's object with such a member is not stated to the
// overridden function: each is refused. The accepted twin is
// `refined_objects.cpp`, driven by `negative/refined_objects.sh`.
struct Pair {
    unsigned a;
    unsigned b;
};

struct Wrong {
    unsigned a = 5;
    unsigned b = 0;
};

type Ordered = Pair where (self.a <= self.b);
type WrongOrdered = Wrong where (self.a <= self.b);

struct Holder {
    Ordered p;
    unsigned c;

    verified void spoil(unsigned x)
        expects (x < 100u)
        ensures (p.a == x + 5u)
    {
        p.a = x + 5u;
        p.b = x + 5u;
    }
};

class Leaves {
  public:
    verified Leaves(unsigned x)
        expects (x < 100u)
        ensures (c == x) : c(x) {}

    Ordered p;
    unsigned c;
};

class Inverted {
  public:
    verified Inverted(unsigned x)
        expects (x < 100u)
        ensures (c == x) : p{x + 1u, x},
          c(x) {}

    Ordered p;
    unsigned c;
};

class Broken {
  public:
    verified Broken(unsigned x)
        expects (x < 100u)
        ensures (c == x) : c(x) {}

    WrongOrdered w;
    unsigned c;
};

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};

struct Boxed final : Shape {
    Ordered p;

    verified unsigned sides() const override
        ensures (result == 4u)
    {
        return 4u;
    }
};

int main() {
    return 0;
}
