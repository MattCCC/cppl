// SPEC: REFINE-008, REFINE-015, DEP-006
// The template argument is constant. The braced operand also runs a call.
type Index(unsigned n) = unsigned where (self < n);
template <unsigned N> using Slot = Index<N>;
unsigned calls = 0;
unsigned next() {
    return ++calls;
}
struct Box {
    Slot<4u> value = Slot<8u>{(next(), 3u)};
};
verified unsigned initialized_member()
    ensures (result < 4u)
{
    Box box{};
    return box.value;
}
int main() {
    return 0;
}
