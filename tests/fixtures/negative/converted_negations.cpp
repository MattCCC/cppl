// Each contract states the opposite of what the condition decides, or supposes
// the other value of the Boolean, so a path does not keep it.
#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)

verified int hinted(bool b)
    ensures (result == (b ? 1 : 0))
{
    if (likely(!b)) {
        return 1;
    }
    return 0;
}

verified int hinted_against(bool b)
    ensures (result == (b ? 0 : 1))
{
    if (unlikely(!b)) {
        return 0;
    }
    return 1;
}

verified int hinted_conjunction(int x, int y)
    ensures (result == ((x > 0 || y > 0) ? 0 : 1))
{
    if (unlikely(!(x > 0 && y > 0))) {
        return 1;
    }
    return 0;
}

verified int converted(bool b)
    ensures (result == (b ? 1 : 0))
{
    if (static_cast<long>(!b)) {
        return 1;
    }
    return 0;
}

verified int compared(bool b)
    ensures (result == (b ? 0 : 1))
{
    if (static_cast<unsigned char>(!b) == 0) {
        return 1;
    }
    return 0;
}

verified int supposed(bool b)
    expects (static_cast<int>(!b) == 0)
    ensures (result == 1)
{
    if (b) {
        return 0;
    }
    return 1;
}

int main() {
    return 0;
}
