// Out of layout: `cppl-format --check` refuses this unit. Mathematical Laws
// write collections by their elements, an empty one with its type and without,
// and hand a family of types and a function to another Law
// (format/format_meaning.sh).

law sized(@Type T,T a,T b) proves(size(@Seq<T>{ a,b })==@N(2));

law second(@Type T,T a,T b) proves(@Seq<T>{a,b}[ @N(1) ]==b);

law nobody(@Z x) proves(!contains(@Set<@Z>{ },x)&&!contains(@Map<@Z,@N>{},x));

@def nothing(@Type T):@Seq<T> = {};
@def both(@Z a,@Z b):@Seq<@Z> = @Seq<@Z>{a,b};

law returned(@Type T) proves(size(nothing(T))==@N(0));

law returned_both(@Z a,@Z b) proves(size(both(a,b))==@N(2));

law family_reflexive(@Family<@N> F,@N n,F(n) x) proves(x==x);

law of_a_family(@N n,@Sized<@Z,n> x) proves(x==x){exact family_reflexive(family(@N k){@Sized<@Z,k>},n,x);}

law applied(@Fn<@Z,@Z> f,@Z a) proves(f(a)==f(a));

law of_a_function(@Z a) proves(a+@Z(1)==a+@Z(1)){exact applied(lambda(@Z x){x+@Z(1)},a);}
