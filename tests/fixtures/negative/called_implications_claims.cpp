// Refused counterparts of the lane claims in `fixtures/called_implications.cpp`.
verified int track(int mode, int lane)
    ensures ((lane < 1 || lane > 12 ==> result == 0) && result >= 0 && result <= 32 &&
             (lane == 1 || lane == 3 || lane == 4 || lane == 7 || lane == 8 || lane == 10 || lane == 11 || lane == 12 ==>
              result == 32) &&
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

// Lane 12 is given the value of the group of three, where the contract keeps it
// in the group of eight.
verified int track_moved(int mode, int lane)
    ensures ((lane < 1 || lane > 12 ==> result == 0) && result >= 0 && result <= 32 &&
             (lane == 1 || lane == 3 || lane == 4 || lane == 7 || lane == 8 || lane == 10 || lane == 11 || lane == 12 ==>
              result == 32) &&
             (lane == 2 || lane == 5 || lane == 9 ==> result == 28) && (lane == 6 && mode % 2 == 0 ==> result == 25) &&
             (lane == 6 && mode % 2 != 0 ==> result == 24))
{
    switch (lane) {
        case 2:
        case 5:
        case 9:
        case 12:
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
            return 32;
        default:
            return 0;
    }
}

// The group of eight is bounded by 31, where `track` concludes 32.
verified bool admits_short(int mode, int lane, int load)
    ensures (result ==
            (mode >= 1 && mode <= 99 && lane >= 1 && lane <= 12 && load >= 1 &&
             load <= (lane == 6 ? (mode % 2 == 0 ? 25 : 24) : (lane == 2 || lane == 5 || lane == 9 ? 28 : 31))))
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

// Lane 6 is bounded by 25 whatever the mode, where `track` concludes 24 for an
// odd one.
verified bool admits_any_mode(int mode, int lane, int load)
    ensures (result == (mode >= 1 && mode <= 99 && lane >= 1 && lane <= 12 && load >= 1 &&
                       load <= (lane == 6 ? 25 : (lane == 2 || lane == 5 || lane == 9 ? 28 : 32))))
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

verified bool marked(int mode)
    ensures (result == ((mode % 3 == 0 && mode % 9 != 0) || mode % 27 == 0))
{
    return (mode % 3 == 0 && mode % 9 != 0) || (mode % 27 == 0);
}

verified int width(int mode, int lane)
    ensures ((lane < 1 || lane > 12 ==> result == 0) && result >= 0 && result <= 32 && (result != 0 ==> result >= 24) &&
             (result == 32 ==> (lane == 1 || lane == 3 || lane == 4 || lane == 7 || lane == 8 || lane == 11 || lane == 12)) &&
             (result == 28 ==> (lane == 2 || lane == 5 || lane == 9 || lane == 10)) && (result == 25 ==> lane == 6) &&
             (result == 24 ==> lane == 6 && !((mode % 3 == 0 && mode % 9 != 0) || mode % 27 == 0)) &&
             (lane == 1 || lane == 3 || lane == 4 || lane == 7 || lane == 8 || lane == 11 || lane == 12 ==> result == 32) &&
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

// `marked_wrong` takes every 81st mode where its contract takes every 27th.
verified bool marked_wrong(int mode)
    ensures (result == ((mode % 3 == 0 && mode % 9 != 0) || mode % 27 == 0))
{
    return (mode % 3 == 0 && mode % 9 != 0) || (mode % 81 == 0);
}

// Lane 10 is given the value of the group of seven, where the contract keeps
// it in the group of four.
verified int width_moved(int mode, int lane)
    ensures ((lane < 1 || lane > 12 ==> result == 0) && result >= 0 && result <= 32 && (result != 0 ==> result >= 24) &&
             (result == 32 ==> (lane == 1 || lane == 3 || lane == 4 || lane == 7 || lane == 8 || lane == 11 || lane == 12)) &&
             (result == 28 ==> (lane == 2 || lane == 5 || lane == 9 || lane == 10)) && (result == 25 ==> lane == 6) &&
             (result == 24 ==> lane == 6 && !((mode % 3 == 0 && mode % 9 != 0) || mode % 27 == 0)) &&
             (lane == 1 || lane == 3 || lane == 4 || lane == 7 || lane == 8 || lane == 11 || lane == 12 ==> result == 32) &&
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
        case 10:
        case 11:
        case 12:
            return 32;
        case 2:
        case 5:
        case 9:
            return 28;
        case 6:
            return marked(mode) ? 25 : 24;
        default:
            return 0;
    }
}

// The group of four is bounded by 27, where `width` concludes 28.
verified bool accepts_narrow(int mode, int lane, int load)
    ensures (result == (mode >= 1 && mode <= 999 && lane >= 1 && lane <= 12 && load >= 1 &&
                       load <= (lane == 6 ? (((mode % 3 == 0 && mode % 9 != 0) || mode % 27 == 0) ? 25 : 24)
                                          : (lane == 2 || lane == 5 || lane == 9 || lane == 10 ? 27 : 32))))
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
