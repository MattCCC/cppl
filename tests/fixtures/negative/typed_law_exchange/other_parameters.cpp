// SCHEMA-100. The premise and the conclusion read as in provider.cpp, but over
// the integers, where a negative `c` turns the order round.
law widened(@Z a, @Z b, @Z c)
    expects (h : a <= b)
    proves (a * c <= b * c);
