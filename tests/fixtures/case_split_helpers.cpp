// SPEC: CASE-017, CASE-021, CASE-022, TEMPLATE-001, REFINE-019, CLASS-008
// A case split asks nothing of the program around it. What it needs of its
// subject's type is stated by templates the implementation writes beside the
// function. They are no functions to verify, share no name with the program's
// and take none of the words written before `verified`: here they stand beside a
// refinement type, beside verified templates and their instantiations, in class
// templates whose parameters have any name, and before declarations that begin
// with a specifier or an attribute. negative/case_split_helpers.cpp holds the
// same forms with contracts that are false.
type Percentage = unsigned where (self <= 100u);

struct Pair {
    unsigned first;
    unsigned second;
};

enum class Side : unsigned { left, right };

template <class T>
verified T kept(T x)
    ensures (result == x)
{
    return x;
}

template unsigned char kept(unsigned char);

verified Percentage capped(unsigned x)
    ensures (result <= x)
{
    return x <= 100u ? kept(x) : 100u;
}

verified unsigned part(const Pair& pair)
    ensures (result == pair.first)
{
    decompose pair {
        components(first, second) => {
        }
    }
    return kept(pair.first);
}

verified Percentage chosen(Side side)
    ensures (result <= 1u)
{
    cases side {
        Side::left => {
        }

        Side::right => {
        }

        unnamed(value) => {
        }
    }
    return side == Side::left ? 0u : 1u;
}

proof numbered(Side side)
    proves (Eq<bool>(side == Side::right, static_cast<unsigned>(side) == 1u))
{
    cases side {
        Side::left => {
            refl;
        }

        Side::right => {
            refl;
        }

        unnamed(value) => {
            refl;
        }
    }
}

// The members of a class template are declared in the scope of its parameter,
// which no declaration there may name again (C++ [temp.local]).
template <class T> struct Box {
    T value;

    verified unsigned read(const Pair& pair) const
        ensures (result == pair.first)
    {
        decompose pair {
            components(first, second) => {
            }
        }
        return pair.first;
    }

    static verified unsigned of(Side side)
        ensures (result <= 1u)
    {
        cases side {
            Side::left => {
            }

            Side::right => {
            }

            unnamed(value) => {
            }
        }
        return side == Side::left ? 0u : 1u;
    }
};

template struct Box<unsigned>;

// A specifier, an attribute, a linkage specification or a template header
// before `verified` belongs to the function alone.
struct Counter {
    unsigned count;

    explicit verified Counter(const Pair& pair)
        ensures (count == pair.second)
        : count(pair.second)
    {
        decompose pair {
            components(first, second) => {
            }
        }
    }

    constexpr static verified unsigned flag(bool on)
        ensures (result <= 1u)
    {
        cases on {
            true => {
            }

            false => {
            }
        }
        return on ? 1u : 0u;
    }
};

static_assert(Counter::flag(true) == 1u);

[[nodiscard]] verified unsigned marked(const Pair& pair)
    ensures (result == pair.second)
{
    decompose pair {
        components(first, second) => {
        }
    }
    return pair.second;
}

extern "C" verified unsigned linked(const Pair& pair)
    ensures (result == pair.second)
{
    decompose pair {
        components(first, second) => {
        }
    }
    return pair.second;
}

template <class T>
inline verified T scaled(T x, const Pair& pair)
    ensures (result == x)
{
    decompose pair {
        components(first, second) => {
        }
    }
    return x;
}

template <>
inline verified unsigned scaled<unsigned>(unsigned x, const Pair& pair)
    ensures (result == x)
{
    decompose pair {
        components(first, second) => {
        }
    }
    return kept(x);
}

int main() {
    const Pair pair{3u, 4u};
    const bool functions = capped(205u) == 100u && part(pair) == 3u && chosen(Side::right) == 1u;
    const bool members = Box<unsigned>{1u}.read(pair) == 3u && Box<unsigned>::of(Side::left) == 0u &&
                         Counter(pair).count == 4u && Counter::flag(false) == 0u;
    const bool specified = marked(pair) == 4u && linked(pair) == 4u && scaled(7u, pair) == 7u && scaled(7, pair) == 7;
    return functions && members && specified ? 0 : 1;
}
