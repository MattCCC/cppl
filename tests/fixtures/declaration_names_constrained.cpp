// SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-015, DECLCOVER-016
// Declarations told apart by a requires-clause, which Clang's USR leaves out:
// two members of a class template and two function templates. Each is a
// declaration of its own, proven against its own contract, and a call is
// proven by the contract of the one overload resolution selects. The program
// checks every contract where it runs.
// `negative/declaration_names_constrained.cpp` calls a constrained member
// that is not verified, and `negative/declaration_names.sh` refuses it.

#include <cstdio>

template <class T> struct Box {
    verified int tag() const
        ensures (result == 1)
    {
        return 1;
    }

    verified int tag() const
        requires(sizeof(T) == 4)
        ensures (result == 2)
    {
        return 2;
    }
};
template struct Box<int>;
template struct Box<char>;

verified int wide(const Box<int>& box)
    ensures (result == 2)
{
    return box.tag();
}

verified int narrow(const Box<char>& box)
    ensures (result == 1)
{
    return box.tag();
}

template <class T>
verified int rank(T)
    ensures (result == 1)
{
    return 1;
}

template <class T>
    requires(sizeof(T) == 4)
verified int rank(T)
    ensures (result == 2)
{
    return 2;
}

verified int ranks()
    ensures (result == 3)
{
    int first = rank('a');
    return first + rank(7);
}

int main() {
    std::printf("%d %d %d\n", wide(Box<int>{}), narrow(Box<char>{}), ranks());
}
