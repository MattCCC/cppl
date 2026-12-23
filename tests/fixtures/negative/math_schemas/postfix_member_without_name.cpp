// GRAMMAR.md 3.1, `postfix`: a name follows the `.` of a member selection.
// Accepted as `b.e == b.e`.
@structure Box(@Type T) { T e; }
law held(@Type T, @Instance<Box<T>> b) proves (b. == b.e);
