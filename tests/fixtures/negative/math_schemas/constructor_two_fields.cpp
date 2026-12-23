// GRAMMAR.md 3.1, `constructor`: a constructor has no field or one, the field of a chain.
// Accepted as `Node(Tree);`.
@inductive Tree { Leaf; Node(Tree, Tree); }
law grown(Tree t) proves (Node(t) == Node(t));
