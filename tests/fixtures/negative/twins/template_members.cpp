// SPEC: TEMPLATE-001, TEMPLATE-003, CLASS-015
// The contract of a member of a class template holds at one specialization of
// the class and not at another, so the unit is refused: what is proven of one
// says nothing of the other.

template <unsigned Limit>
struct Window {
    unsigned at;

    verified unsigned clamped() const
        ensures (result < 8u)
    {
        return at < Limit ? at : Limit - 1u;
    }
};

int main() {
    const Window<8u> narrow{3u};
    const Window<16u> wide{3u};
    return narrow.clamped() == 3u && wide.clamped() == 3u ? 0 : 1;
}
