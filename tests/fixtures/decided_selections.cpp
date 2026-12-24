#include <cstdio>

// A contract stated as one `&&` chain of bounds over nested choices. Each early
// return is decided by the first bound its path refutes, before the choices
// nested under the last bound are ever split.
verified bool fits(int width, int kind, int length)
    ensures (result == (width >= 100 && width <= 500 && kind >= 1 && kind <= 9 && length >= 1 &&
                        length <= (kind == 3 ? (((width % 3 == 0 && width % 5 != 0) || width % 7 == 0) ? 40 : 35)
                                             : (kind == 2 || kind == 5 || kind == 7 || kind == 8 ? 60 : 80))))
{
    if (width < 100 || width > 500) {
        return false;
    }
    if (kind < 1 || kind > 9) {
        return false;
    }
    if (length < 1) {
        return false;
    }
    return length <= (kind == 3 ? (((width % 3 == 0 && width % 5 != 0) || width % 7 == 0) ? 40 : 35)
                                : (kind == 2 || kind == 5 || kind == 7 || kind == 8 ? 60 : 80));
}

int main() {
    std::printf("%d %d %d %d\n", fits(105, 3, 40) ? 1 : 0, fits(104, 3, 40) ? 1 : 0, fits(200, 5, 61) ? 1 : 0,
                fits(99, 1, 1) ? 1 : 0);
    return 0;
}
