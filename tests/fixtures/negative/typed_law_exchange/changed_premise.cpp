// SCHEMA-100. The Law of provider.cpp without its first premise. Nothing says
// then that `r` holds of anything.
law image_of_image(@Type A, @Fn<A, A> g, @Fn<A, @Prop> r, @Fn<A, @Prop> s)
    expects (keeps : forall(A x){r(x) ==> r(g(x))}, moves : forall(A x){r(x) ==> s(g(x))})
    proves (exists(A y){s(y)});
