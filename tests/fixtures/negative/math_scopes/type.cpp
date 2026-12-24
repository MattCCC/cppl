// SCOPE-001. The type of a parameter is one of a namespace that the Law does
// not stand in.
namespace signals {
@inductive Light { Stop; Go; }
law every_light(@Fn<Light, @Prop> p, Light l)
    expects (s : p(Stop), g : p(Go))
    proves (p(l));
}

law type(@Fn<Light, @Prop> p, Light l)
    expects (h : p(l))
    proves (p(l));
