// A class that declares a constructor runs it where it is default-initialized.
// One that is not verified has no summary of the members it leaves: the call is
// refused rather than the local assumed assigned or indeterminate.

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
