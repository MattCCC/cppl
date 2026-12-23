namespace {
law binary_congruence(@Type A, @Type B, @Fn<A,A,B> f, A x, A y, A z)
    expects (x == y) proves (f(x,z) == f(y,z));

law binary_reordered(@Type T, @Type U, @Fn<T,T,U> op, T z, T x, T y)
    expects (x == y) proves (op(x,z) == op(y,z))
{ exact binary_congruence(op,x,y,z); }

}
