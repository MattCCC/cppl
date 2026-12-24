#include <cstdio>

// `room` states the value of each group of shelves as an implication. The
// caller's contract restates those groups as nested choices, so where its last
// return names `room`, each case of the choices is proven from the implication
// that concludes the value that case names, and the last group, which the
// choices reach only by excluding the others, from the shelves that remain.
verified int room(int tier, int shelf)
    ensures ((shelf < 1 || shelf > 9 ==> result == 0) && result >= 0 && result <= 50 &&
             (shelf == 1 || shelf == 4 || shelf == 7 ==> result == 50) &&
             (shelf == 2 || shelf == 5 || shelf == 8 ==> result == 40) &&
             (shelf == 3 && tier % 3 == 0 ==> result == 45) && (shelf == 3 && tier % 3 != 0 ==> result == 35) &&
             (shelf == 6 || shelf == 9 ==> result == 20))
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

// `track` leaves eight of its lanes to the group the caller's choices reach
// last, so that group is a disjunction of eight values, taken apart by cases
// on each value in turn, each side tried by arithmetic alone.
verified int track(int mode, int lane)
    ensures ((lane < 1 || lane > 12 ==> result == 0) && result >= 0 && result <= 32 &&
             (lane == 1 || lane == 3 || lane == 4 || lane == 7 || lane == 8 || lane == 10 || lane == 11 ||
                  lane == 12 ==> result == 32) &&
             (lane == 2 || lane == 5 || lane == 9 ==> result == 28) && (lane == 6 && mode % 2 == 0 ==> result == 25) &&
             (lane == 6 && mode % 2 != 0 ==> result == 24))
{
    switch (lane) {
        case 2:
        case 5:
        case 9:
            return 28;
        case 6:
            return mode % 2 == 0 ? 25 : 24;
        case 1:
        case 3:
        case 4:
        case 7:
        case 8:
        case 10:
        case 11:
        case 12:
            return 32;
        default:
            return 0;
    }
}

verified bool admits(int mode, int lane, int load)
    ensures (result ==
             (mode >= 1 && mode <= 99 && lane >= 1 && lane <= 12 && load >= 1 &&
              load <= (lane == 6 ? (mode % 2 == 0 ? 25 : 24) : (lane == 2 || lane == 5 || lane == 9 ? 28 : 32))))
{
    if (mode < 1 || mode > 99) {
        return false;
    }
    if (lane < 1 || lane > 12) {
        return false;
    }
    if (load < 1) {
        return false;
    }
    return load <= track(mode, lane);
}

// `width` states its groups both ways, and the group the caller's choices
// reach last is seven lanes, one of the others four, and one lane depends on
// a disjunction over the mode: only an implication concluding the value the
// case names is tried, so the attempts on implications stay within their bound.
verified bool marked(int mode)
    ensures (result == ((mode % 3 == 0 && mode % 9 != 0) || mode % 27 == 0))
{
    return (mode % 3 == 0 && mode % 9 != 0) || (mode % 27 == 0);
}

verified int width(int mode, int lane)
    ensures ((lane < 1 || lane > 12 ==> result == 0) && result >= 0 && result <= 32 && (result != 0 ==> result >= 24) &&
             (result == 32 ==>
              (lane == 1 || lane == 3 || lane == 4 || lane == 7 || lane == 8 || lane == 11 || lane == 12)) &&
             (result == 28 ==> (lane == 2 || lane == 5 || lane == 9 || lane == 10)) && (result == 25 ==> lane == 6) &&
             (result == 24 ==> lane == 6 && !((mode % 3 == 0 && mode % 9 != 0) || mode % 27 == 0)) &&
             (lane == 1 || lane == 3 || lane == 4 || lane == 7 || lane == 8 || lane == 11 || lane == 12 ==>
              result == 32) &&
             (lane == 2 || lane == 5 || lane == 9 || lane == 10 ==> result == 28) &&
             (lane == 6 && ((mode % 3 == 0 && mode % 9 != 0) || mode % 27 == 0) ==> result == 25) &&
             (lane == 6 && !((mode % 3 == 0 && mode % 9 != 0) || mode % 27 == 0) ==> result == 24))
{
    switch (lane) {
        case 1:
        case 3:
        case 4:
        case 7:
        case 8:
        case 11:
        case 12:
            return 32;
        case 2:
        case 5:
        case 9:
        case 10:
            return 28;
        case 6:
            return marked(mode) ? 25 : 24;
        default:
            return 0;
    }
}

verified bool accepts(int mode, int lane, int load)
    ensures (result == (mode >= 1 && mode <= 999 && lane >= 1 && lane <= 12 && load >= 1 &&
                        load <= (lane == 6 ? (((mode % 3 == 0 && mode % 9 != 0) || mode % 27 == 0) ? 25 : 24)
                                           : (lane == 2 || lane == 5 || lane == 9 || lane == 10 ? 28 : 32))))
{
    if (mode < 1 || mode > 999) {
        return false;
    }
    if (lane < 1 || lane > 12) {
        return false;
    }
    if (load < 1) {
        return false;
    }
    return load <= width(mode, lane);
}

int main() {
    std::printf("%d %d %d %d %d %d %d %d %d %d %d %d %d\n", holds(3, 3, 45), holds(4, 3, 45), holds(2, 7, 50),
                holds(2, 9, 21), holds(0, 1, 1), admits(2, 6, 25), admits(3, 6, 25), admits(1, 12, 32),
                admits(1, 5, 29), accepts(3, 6, 25), accepts(9, 6, 25), accepts(1, 12, 32), accepts(1, 5, 29));
    return 0;
}
