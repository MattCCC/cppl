law earlier(@Type A, @Type B, @Fn<A,A,B> f, A x, A y, A z)
    expects (x == y) proves (f(x,z) == f(y,z));

law binary_reordered(@Type T, @Type U, @Fn<T,T,U> op, T z, T x, T y)
    expects (x == y) proves (op(x,z) == op(y,z))
{ exact earlier(op,x,y,z); }

law consumer(@Type A, @Type B, @Fn<A,A,B> f, A x, A y, A z)
    expects (x==y) proves (f(x,z)==f(y,z))
{ exact binary_reordered(f,z,x,y); }
