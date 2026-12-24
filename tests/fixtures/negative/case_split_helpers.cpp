// Each contract is false, or each refinement unmet, where a case split stands
// beside a refinement type and a verified template that is instantiated, in a
// member of a class template, or in a function declared with a specifier or an
// attribute before `verified`. What the split needs is written beside each, and
// takes no place of what is to be verified.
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

template <class T>
verified T grown(T x)
    ensures (result == x + 1)
{
    return static_cast<T>(x + 1);
}

template unsigned char grown(unsigned char);

verified Percentage uncapped(unsigned x)
{
    return kept(x);
}

verified unsigned part(const Pair& pair)
    ensures (result == pair.second)
{
    decompose pair {
        components(first, second) => {
        }
    }
    return kept(pair.first);
}

verified Percentage chosen(Side side)
{
    cases side {
        Side::left => {
        }
        Side::right => {
        }
        unnamed(value) => {
        }
    }
    return side == Side::left ? 0u : 101u;
}

proof always_left(Side side)
    proves (side == Side::left)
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

template <class T>
struct Box {
    T value;

    verified unsigned read(const Pair& pair) const
        ensures (result == pair.second)
    {
        decompose pair {
            components(first, second) => {
            }
        }
        return pair.first;
    }

    static verified unsigned of(Side side)
        ensures (result == 0u)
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

struct Counter {
    unsigned count;

    explicit verified Counter(const Pair& pair)
        ensures (count == pair.first)
        : count(pair.second)
    {
        decompose pair {
            components(first, second) => {
            }
        }
    }

    constexpr static verified unsigned flag(bool on)
        ensures (result == 0u)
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

[[nodiscard]] verified unsigned marked(const Pair& pair)
    ensures (result == pair.first)
{
    decompose pair {
        components(first, second) => {
        }
    }
    return pair.second;
}

extern "C" verified unsigned linked(const Pair& pair)
    ensures (result == pair.first)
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
    return kept(x / 2u);
}

int main() {
    const Pair pair{3u, 4u};
    return scaled(7, pair) == 7 ? 0 : 1;
}
