// SCHEMA-008, SCHEMA-100. The Law as provider.cpp states it, where its proof
// makes it a mathematical one. Without the proof it is read as C++, and a claim
// of a mathematical Law does not prove it.
law twice_wider(@Z a, @Z b, @Z c)
    expects (a <= b && @Z(0) <= c)
    proves (a * c * c <= b * c * c);
