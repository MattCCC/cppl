// SPEC: SCOPE-001, SCOPE-002, SCOPE-003, PROOFSRC-006, VERIFIED-045.
// A reference denotes a declaration even when the last identifiers agree.
namespace first {
proof same(unsigned x)
    proves (x == x)
{
    refl;
}
} // namespace first

namespace second {
proof same(unsigned x)
    proves (x == x)
{
    exact missing::same(x);
}

namespace inside {
proof local(unsigned x)
    proves (x == x)
{
    apply same(x);
}
} // namespace inside
} // namespace second

namespace {
proof internal(unsigned x)
    proves (x == x)
{
    let h : x == x = ::second::inside::local(x);
    exact h;
}
} // namespace

inline namespace api {
proof exported(unsigned x)
    proves (x == x)
{
    exact internal(x);
}
} // namespace api

proof caller(unsigned x)
    proves (x == x)
{
    exact exported(x);
}

verified void guarded(unsigned x)
    expects (x > 0u)
{
    if (x == 0u) {
        contradiction second::same(x);
    }
}

int main() {
    guarded(1u);
    return 0;
}
