// GRAMMAR.md 3.1, `index`: an index is a sum, so it ends before an equality or a comparison.
// Accepted as `@Fin<k + k> j`.
law indexed(@N k, @Fin<k == k> j) proves (value(j) < k + k);
