law dimension(@Level u,@N n,@Type<u> T,@Sized<T,(n)> v) proves(size(v)==n);
law readElement(@Level u,@Type<u> T,@Seq<T> s,T x,@N i)
    expects(h:i<size(s),at(s,i,h)==x) proves(x==at(s,i,h));
law castEqual(@Level u,@N n,@N m,@Type<u> T) expects(h:n==m)
    proves(forall(@Sized<T,n> v,@Sized<T,n> w){v==w ==> (transport(v,m,h)==transport(w,m,h))});
law reflected(@Level u,@Type<u> T,@Fn<T,T,bool> d,T x,T y)
    expects(forall(T a,T b){holds(d(a,b)) <==> (a==b)})
    proves(decide(x==y)==d(x,y));
law reflectedBranch(@Type T,@Fn<T,T,bool> d,T x,T y)
    expects(forall(T a,T b){holds(d(a,b)) <==> (a==b)})
    proves(((x==y)?@N(2):@N(1))==(holds(d(x,y))?@N(2):@N(1)));
law getCount(@Level u,@Type<u> T,@Fn<T,T,bool> d,@Map<T,@N> m,T x,@N n)
    expects(forall(T a,T b){holds(d(a,b)) <==> (a==b)},h:contains(m,x),at(m,x,h)==n)
    proves(n==at(m,x,h));
law sameResult(@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d)
    expects(forall(T a){holds(d(a)) <==> p(a)})
    proves(forall(T x){(holds(d(x)) ? @N(0) : @N(0))==@N(0)});
law singleton(@Type T,T x,T y,@N n) expects(@N(0)<((x==y)?n:@N(0))) proves(y==x);
law countMono(@Type T,T x,@N n,@N m) expects(n<=m)
    proves(forall(T y){((x==y)?n:@N(0))<=((x==y)?m:@N(0))});
law notEmpty(@Type T,T x) proves(!forall(T y){((x==y)?@N(1):@N(0))==@N(0)});
law countSym(@Type T,T x,T y)
    proves((@N(0)+((x==y)?@N(1):@N(0)))==((y==x)?@N(1):@N(0)));
law member(@Type T,@N n,@Sized<T,n> s) expects(@N(0)<n)
    proves(exists(T x){exists(@N i){i<size(s) && branch(i<size(s),h,at(s,i,h),x)==x}});
law emptyList(@Type T,@N n,@Sized<T,n> s)
    proves(n==@N(0) <==> forall(T x){!exists(@N i){i<size(s) && branch(i<size(s),h,at(s,i,h),x)==x}});
law excluded(@Type T,@Seq<T> s,T y)
    proves((forall(T x){(exists(@N i){i<size(s) && branch(i<size(s),h,at(s,i,h),x)==x}) ==> !(x==y)})
        <==> !exists(@N i){i<size(s) && branch(i<size(s),h,at(s,i,h),y)==y});
law image(@Type A,@Type B,@Fn<A,B> f,@Fn<B,@Prop> p,@Seq<A> s)
    proves((forall(B y){(exists(@N i){i<size(s) && branch(i<size(s),h,f(at(s,i,h)),y)==y}) ==> p(y)})
       <==> forall(A x){(exists(@N j){j<size(s) && branch(j<size(s),g,at(s,j,g),x)==x}) ==> p(f(x))});
law dimensionUse(@Level u,@N i,@Type<u> A,@Sized<A,i> xs) proves(size(xs)==i)
    { exact dimension(u,i,A,xs); }
law useCount(@Level v,@Type<v> A,@Fn<A,A,bool> e,@Fn<A,A,bool> f,@Map<A,@N> k,A y,@N i)
    expects(forall(A a,A b){holds(e(a,b)) <==> (a==b)},w:contains(k,y),at(k,y,w)==i)
    proves(i==at(k,y,w)) { exact getCount(v,A,f,k,y,i); }
