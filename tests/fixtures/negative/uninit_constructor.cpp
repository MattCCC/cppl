// A class that declares a constructor runs it where it is default-initialized,
// and what that constructor leaves is not modeled: the local is refused rather
// than assumed assigned or indeterminate.

struct Built {
    Built() {}
    unsigned a;
};

verified unsigned built(unsigned y)
    ensures (result == y)
{
    Built p;
    p.a = y;
    return p.a;
}

int main() {
    return static_cast<int>(built(1u));
}
