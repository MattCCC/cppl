// SCHEMA-097. The antecedent of the goal is introduced and guards the read,
// and the claim that remains is false: the fact gives `0 <= s[i]`, not one.
law false_guarded(@Fn<@N, @Prop> P, @Seq<@Z> s, @N i, @Z d)
    expects (b : @Z(0) <= d, a : forall(@N j){j < size(s) ==> @Z(0) <= s[j]}, c : forall(@N j){j < i ==> P(j)})
    proves (i < size(s) ==> @Z(1) <= s[i] + d);
