// SCHEMA-100. The premises of the Law of provider.cpp with a conclusion that
// they do not give.
law image_of_image(@Type A, @Fn<A, A> g, @Fn<A, @Prop> r, @Fn<A, @Prop> s)
    expects (some : exists(A x){r(x)}, keeps : forall(A x){r(x) ==> r(g(x))}, moves : forall(A x){r(x) ==> s(g(x))})
    proves (exists(A y){r(y) && s(y)});
