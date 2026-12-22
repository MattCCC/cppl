#include <cstdio>

// The refused twin of fixtures/settled_refutation.cpp: the contract lists 13,
// which no `case` labels, among the codes weighing 7. The default path returns
// 0 for it, so the refutation must not settle that path.
verified int weight(int code)
    ensures ((code < 2 || code > 15 ==> result == 0) &&
            (code == 2 || code == 4 || code == 6 || code == 8 || code == 10 || code == 12 || code == 13 ==>
             result == 7) &&
            (code == 3 || code == 9 || code == 15 ==> result == 5))
{
    switch (code) {
        case 2:
        case 4:
        case 6:
        case 8:
        case 10:
        case 12:
        case 14:
            return 7;
        case 3:
        case 9:
        case 15:
            return 5;
        default:
            return 0;
    }
}

int main() {
    std::printf("%d %d %d %d\n", weight(14), weight(9), weight(5), weight(40));
    return 0;
}
