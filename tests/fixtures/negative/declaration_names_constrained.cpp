// SPEC: TEMPLATE-003, DECLCOVER-015, DECLCOVER-016
// A call to a member that is not verified, read as a call to the verified
// member Clang gives the same USR: a trailing requires-clause tells the two
// apart, and the more constrained one is called. The claim is false where
// the program runs, which returns 2, and `negative/declaration_names.sh`
// refuses it.

template <class T> struct Box {
    verified int tag() const
        ensures (result == 1)
    {
        return 1;
    }

    int tag() const
        requires(sizeof(T) == 4)
    {
        return 2;
    }
};
template struct Box<int>;

verified int tagged(const Box<int>& box)
    ensures (result == 1)
{
    return box.tag();
}

int main() {
    return tagged(Box<int>{});
}
