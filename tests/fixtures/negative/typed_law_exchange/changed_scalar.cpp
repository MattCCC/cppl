// SCHEMA-100. A Law that a scalar certificate states here. It lacks a premise of
// the Law of provider.cpp and is false without it.
law scaled(@N n, @Z b, @Z c)
    expects (p : @Z(0) <= c)
    proves (toInt(n) * c * c <= b * c * c);
