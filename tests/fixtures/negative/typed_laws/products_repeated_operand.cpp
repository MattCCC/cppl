@structure Operations(@Level u,@Type<u> T) {
    @Fn<T,T,T> combine;
    T neutral;
    @Fn<@N,T,T> repeat;
}
law unique(@Level u,@Type<u> A,@Instance<Operations<u,A>> d,A x,A y,A z)
    expects(forall(A a,A b,A c){d.combine(d.combine(a,b),c)==d.combine(a,d.combine(b,c))},
            forall(A a){d.combine(d.neutral,a)==a},
            forall(A a){d.combine(a,d.neutral)==a},
            forall(A a,A b){d.combine(a,b)==d.combine(b,a)},
            d.combine(x,y)==d.neutral,d.combine(x,z)==d.neutral)
    proves(y==z);
law distribute(@Level u,@Type<u> A,@Instance<Operations<u,A>> d,A x,A y,@N n)
    expects(forall(A a,A b,A c){d.combine(d.combine(a,b),c)==d.combine(a,d.combine(b,c))},
            forall(A a){d.combine(d.neutral,a)==a},
            forall(A a){d.combine(a,d.neutral)==a},
            forall(A a,A b){d.combine(a,b)==d.combine(b,a)},
            forall(A a){d.repeat(@N(0),a)==d.neutral},
            forall(@N i,A a){d.repeat(i+@N(1),a)==d.combine(d.repeat(i,a),a)})
    proves(d.repeat(n,d.combine(x,y))==d.combine(d.repeat(n,x),d.repeat(n,x)));
