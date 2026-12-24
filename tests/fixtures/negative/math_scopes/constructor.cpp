// SCOPE-001. A definition names a constructor of a namespace that it does not
// stand in.
namespace signals {
@inductive Light { Stop; Go; }
law every_light(@Fn<Light, @Prop> p, Light l)
    expects (s : p(Stop), g : p(Go))
    proves (p(l));
}

@def constructor(@Type T, T a) : @Prop = Stop == Go;
law named(@Type T, T a)
    proves (constructor(T, a) == constructor(T, a));
