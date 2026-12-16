// SPEC: REFINE-008, REFINE-015
// The wider refinement spelled in the initializer is not the member's type.
type Index(unsigned n) = unsigned where (self < n);
template <unsigned N> using Slot = Index<N>;
struct Box { Slot<4u> value = Slot<8u>{4u}; };
verified unsigned wrong_initializer()
    ensures (result < 4u)
{
    Box box{};
    return box.value;
}
int main() { return 0; }
