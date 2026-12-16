// A law `relative.cpp` proves only relative to a trusted law, which no
// interface offers to another unit: there it would be proven without the
// assumption it rests on. Both laws are false, so a unit that took the proof
// would prove a falsehood.
#pragma once

inline pure unsigned reading(unsigned x) {
    return x;
}

law reads_seven(unsigned x)
    proves (reading(x) == 7u);
