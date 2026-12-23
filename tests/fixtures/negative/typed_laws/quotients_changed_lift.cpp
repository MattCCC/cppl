@quotient Q(@Z x,@Z y) = x == y;
@lift successor(Q x) : @Z = x + @Z(2);
law congruent(Q x,Q y) expects(x==y) proves(successor(x)==successor(y));
law flipped(Q a,Q b) expects(b==a) proves(successor(b)==successor(a)) { exact congruent(b,a); }
@quotient All(@N a,@N b) = true;
@lift constant(All a) : @N = @N(0);
law unique(All a,All b) proves(constant(a)==constant(b));
@quotient Flag(bool x,bool y) = x == y;
@lift inspect(Flag f) : bool = f;
law boolean(Flag x,Flag y) expects(x==y) proves(inspect(x)==inspect(y));
