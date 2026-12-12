#include <cstdio>

// `room` states the value of each group of shelves as an implication. The
// caller's contract restates those groups as nested choices, so where its last
// return names `room`, each case of the choices is proven from the implication
// that concludes the value that case names, and the last group, which the
// choices reach only by excluding the others, from the shelves that remain.
verified int room(int tier, int shelf)
    ensures ((shelf < 1 || shelf > 9 -> result == 0) && result >= 0 && result <= 50 &&
            (shelf == 1 || shelf == 4 || shelf == 7 -> result == 50) &&
            (shelf == 2 || shelf == 5 || shelf == 8 -> result == 40) &&
            (shelf == 3 && tier % 3 == 0 -> result == 45) && (shelf == 3 && tier % 3 != 0 -> result == 35) &&
            (shelf == 6 || shelf == 9 -> result == 20))
{
    switch (shelf) {
        case 1:
        case 4:
        case 7:
            return 50;
        case 2:
        case 5:
        case 8:
            return 40;
        case 3:
            return tier % 3 == 0 ? 45 : 35;
        case 6:
        case 9:
            return 20;
        default:
            return 0;
    }
}

verified bool holds(int tier, int shelf, int count)
    ensures (result ==
            (tier >= 1 && tier <= 40 && shelf >= 1 && shelf <= 9 && count >= 1 &&
             count <= (shelf == 3
                           ? (tier % 3 == 0 ? 45 : 35)
                           : (shelf == 6 || shelf == 9 ? 20 : (shelf == 2 || shelf == 5 || shelf == 8 ? 40 : 50)))))
{
    if (tier < 1 || tier > 40) {
        return false;
    }
    if (shelf < 1 || shelf > 9) {
        return false;
    }
    if (count < 1) {
        return false;
    }
    return count <= room(tier, shelf);
}

int main() {
    std::printf("%d %d %d %d %d\n", holds(3, 3, 45), holds(4, 3, 45), holds(2, 7, 50), holds(2, 9, 21), holds(0, 1, 1));
    return 0;
}
