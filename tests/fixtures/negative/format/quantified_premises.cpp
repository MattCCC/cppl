// Out of layout: `cppl-format --check` refuses this unit. The premises of a
// Law beside a quantified one: their names, the commas between them and the
// ones without a quantifier are laid out as in any clause, and each quantified
// proposition stands there as it is written here (format/format_meaning.sh).

law beside_predicate(@Fn<@N,@Prop> P,@N i,@N k) expects(a:forall(@N j){j<k ==> P(j)},b:i<k+@N(1)) proves(i<k||i==k);

law unnamed(@Fn<@N,@Prop> P,@N i,@N k) expects(forall(@N j) { j < k ==> P(j) } ,i<k+@N(1)) proves(i<k||i==k);

law witness(@Fn<@N,@Prop> P,@N k) expects( a   :forall(@N j){j<k ==> P(j)} ) proves( exists(@N m){k<m} );

law through_step(@Fn<@N,@Prop> P,@N i,@N k)
    expects(a:forall(@N j){
                j<k ==> P(j)
            }, // the values below k
            b:i+@N(1)<k)
    proves(P(i))
{let c:i<k={} exact a(i);}

law twice_ordered(@Fn<@N,@N> f,@N a,@N b) expects(mono:forall(@N x,@N y){x<=y ==> f(x)<=f(y)},h:a<=b)
    proves(f(f(a))<=f(f(b))+@N(1));

// Two premises that compare are no angle brackets around what is between them.
law between(@Fn<@N,@Prop> P,@N i,@N k,@N m) expects(i<k,a:forall(@N j){j<k ==> P(j)},m>k) proves(i<k||i==k);
law ordered(@Z a,@Z b,@Z c) expects(l:a<b,g:c>b) proves(a<c);
