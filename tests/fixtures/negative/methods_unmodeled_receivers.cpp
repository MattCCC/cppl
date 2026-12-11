// SPEC: CLASS-015
// A member function is verified with its implicit object only where that
// object's storage is modeled: a union's active member, and a base subobject
// whose member a member of the class hides, are not. Each is refused by name.
union Word {
    unsigned whole;
    unsigned short half;

    verified unsigned get() const
        ensures (result == whole)
    {
        return whole;
    }
};

struct Base {
    unsigned value;
};

struct Derived : Base {
    unsigned value;

    verified unsigned get() const
        ensures (result == value)
    {
        return value;
    }
};

int main() {
    return 0;
}
