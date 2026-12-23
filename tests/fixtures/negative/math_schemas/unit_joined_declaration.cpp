// GRAMMAR.md 3.1, `unit`: the declarations of a unit follow one another, each on its own; a
// definition is no part of a C++ declaration. Accepted with `;` in place of the first `,`.
int before = 0, @def twice(@N n) : @N = n + n;
law doubled() proves (twice(@N(2)) == @N(4));
