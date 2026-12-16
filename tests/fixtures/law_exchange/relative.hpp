// Laws `relative.cpp` proves only relative to trusted laws. Each is false, so a
// unit that took a proof without the assumptions it rests on would prove a
// falsehood outright. A unit that states the same trusted laws takes it, and
// rests on them (SPEC.md TRUSTED-002).
#pragma once

inline pure unsigned reading(unsigned x) {
    return x;
}

inline pure unsigned origin() {
    return 0u;
}

law reads_seven(unsigned x)
    proves (reading(x) == 7u);

law steps_to_nine(unsigned x)
    expects (x == 3u)
    proves (x + origin() + 1u == 9u);
