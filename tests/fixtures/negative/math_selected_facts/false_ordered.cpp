// SCHEMA-097. A quantified fact that is selected proves nothing it does not
// state: from `a <= b` it gives `f(a) <= f(b)` and no `f(b) <= f(a)`.
law false_ordered(@Fn<@N, @N> f, @Fn<@N, @Prop> P, @N a, @N b)
    expects (mono : forall(@N x, @N y){x <= y ==> f(x) <= f(y)}, c : forall(@N j){j < a ==> P(j)}, h : a <= b)
    proves (f(b) <= f(a));
