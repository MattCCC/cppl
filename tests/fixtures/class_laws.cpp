// Laws and proofs declared in a class (SPEC.md LAW-005, LAW-006, GRAMMAR.md 36,
// 37). What one states is stated of every object of the class, its members
// named as a member function names them, private ones included. None of it is a
// member of the class the program runs. The refused halves are driven by
// `e2e/class_laws.sh`.

#include <cstdio>

pure unsigned kept(unsigned x) {
    return x;
}

law keeps(unsigned x)
    proves (kept(x) == x);

enum class Mode : unsigned { idle = 0u, busy = 1u };

class Meter {
    unsigned reading_;
    unsigned limit_;
    Mode mode_;

  public:
    Meter(unsigned reading, unsigned limit) : reading_(reading), limit_(limit), mode_(Mode::idle) {}

    unsigned reading() const {
        return reading_;
    }

    // A member named alone and through `this` is one place of one object.
    law one_object()
        proves (reading_ == (this->reading_));

    // Every object and every argument, under a premise about both.
    law reads(unsigned x)
        expects (reading_ == x)
        proves (kept(reading_) == x);

    // A law of the class, and one of the namespace around it, by name.
    law reads_again(unsigned x)
        proves (reads(x));

    law keeps_reading()
        proves (keeps(reading_) && keeps(limit_));

    // A parameter hides the law of its own name, as it would any declaration.
    law hidden(unsigned hidden)
        proves (hidden == hidden);

    law swapped(unsigned x)
        expects (limit_ == x)
        proves (x == limit_)
    {
        assume h : limit_ == x;
        rewrite h;
        refl;
    }

    proof reading_is(unsigned x)
        proves (reads(x))
    {
        assume h : reading_ == x;
        rewrite h;
        refl;
    }

    // One proof of the class names another of the same object.
    proof reading_is_again(unsigned x)
        proves (reading_ == x ==> kept(reading_) == x)
    {
        exact reading_is(x);
    }

    proof any_mode()
        proves (mode_ == mode_)
    {
        cases mode_ {
            Mode::idle => {
                refl;
            }

            Mode::busy => {
                refl;
            }

            unnamed(value) => {
                refl;
            }
        }
    }
};

int main() {
    const Meter meter(7u, 9u);
    std::printf("%u %zu\n", meter.reading(), sizeof(Meter) / sizeof(unsigned));
}
