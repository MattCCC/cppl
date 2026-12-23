// SCHEMA-100, LAW-007. A Law in an unnamed namespace is one of this unit alone
// and takes nothing from an interface.
@def below(@Fn<@N, @Prop> P, @N m) : @Prop = forall(@N i) { i < m ==> P(i) };

namespace {
law strong(@Fn<@N, @Prop> P, @N n)
    expects (step : forall(@N k){below(P, k) ==> P(k)})
    proves (P(n));
}
