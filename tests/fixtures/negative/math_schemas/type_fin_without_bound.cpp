// GRAMMAR.md 3.1, `type-keyword`: `@Fin` takes its bound. Accepted as `@Fin<k> j`.
law finite(@N k, @Fin<> j) proves (value(j) < k);
