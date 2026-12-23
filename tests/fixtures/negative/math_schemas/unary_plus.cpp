// GRAMMAR.md 3.1, `unary`: the unary operators are `!` and `-`. Accepted as `-a == -a`.
law negated(@Type T, @Z a) proves (+a == -a);
