// SPEC: CLASS-011, CONSTRUCT-061
// A call through a verified operator function from a verified body is that
// function called on its object, as a call that names it is: its precondition
// is put to the caller, and an argument that cannot meet it is refused rather
// than the call read as some other call.
struct Adder {
    unsigned base;
    verified unsigned operator()(unsigned k) const
        expects (base < 100u && k < 100u)
        ensures (result == base + k)
    {
        return base + k;
    }
};

verified unsigned call_it()
    ensures (result == 301u)
{
    Adder add{1u};
    return add(300u);
}

int main() {
    return call_it() == 301u ? 0 : 1;
}
