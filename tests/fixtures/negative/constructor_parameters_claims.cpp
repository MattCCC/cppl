// SPEC: CLASS-004, CLASS-015, CLASS-019, CONTRACT-011
// The refused counterparts of `constructor_parameters.cpp`.
struct Pair {
    unsigned first;
    unsigned second;
};

// A member takes the value its initializer names, not another member of it.
struct Copied {
    Pair kept;

    verified explicit Copied(Pair given)
        ensures (kept.first == given.second)
        : kept(given)
    {
    }
};

// The value chosen is one of the two, and neither is known to be the one.
struct Chosen {
    Pair kept;

    verified Chosen(Pair one, Pair other, bool which)
        ensures (kept.first == other.first)
        : kept(which ? one : other)
    {
    }
};

// A base initializer passes its target the member the argument names.
struct Origin {
    unsigned at;

    verified explicit Origin(const unsigned& start)
        ensures (at == start)
        : at(start)
    {
    }
};

struct Marker : Origin {
    verified explicit Marker(const Pair& from)
        ensures (at == from.first)
        : Origin(from.second)
    {
    }
};

// A byte may be one of the object under construction, whose member the second
// initializer then reads as the first left it.
struct Narrow {
    unsigned char kept;
    unsigned char again;

    verified explicit Narrow(const unsigned char& given)
        ensures (again == old(given))
        : kept(0u), again(given)
    {
    }
};

// The caller supposes the postcondition alone.
verified unsigned read(const Pair& from)
    ensures (result == from.first)
{
    const Origin origin(from.second);
    return origin.at;
}

int main() {
    const Pair pair{1u, 2u};
    return static_cast<int>(Copied(pair).kept.first + Chosen(pair, pair, true).kept.first + Marker(pair).at +
                            Narrow(3u).again + read(pair));
}
