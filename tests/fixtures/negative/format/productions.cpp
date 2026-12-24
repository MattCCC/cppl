// Out of layout: `cppl-format --check` refuses this unit. It writes, without a
// space or a line break that is not needed, the productions no other unit here
// has: a constructor, a destructor, operators, a conversion function and a pure
// virtual function with contracts, a body that is a `try` block, an entry value,
// a validation, an invariant of a function, an induction without arms, and on a
// path a contradiction, omitted cases and a decomposition
// (format/format_meaning.sh).

enum class Flag{on,off};

type Percentage=unsigned where(self<=100u);

law same(unsigned x) proves(x==x);

proof same(unsigned x) proves(x==x){induction x ;}

proof none() proves(1u==1u){refl;}

struct Gauge{
unsigned level;
verified explicit Gauge(unsigned start) expects(start<10u) ensures(level==start):level(start){}
verified~Gauge() expects(level<=10u) ensures(old( level )<=10u){}
verified unsigned operator [](unsigned index)const expects(index<10u&&level<10u) ensures(result==level+index){return level+index;}
verified void operator ()(unsigned amount) expects(level<5u&&amount<5u) ensures(level==old( level )+amount){level=level+amount;}
verified explicit operator unsigned()const ensures(result==level){return level;}
};

struct Shape{
virtual~Shape()=default;
virtual verified unsigned sides()const ensures(result>=3u)=0;
};

struct Slot{
unsigned count;
verified bool operator ==(const Slot&other)const ensures(result<==>count==other.count){return count==other.count;}
};

verified unsigned throwing(unsigned value) ensures(result==value&&result<=8u){if(value>8u){throw 2;}return value;}

verified unsigned caught(unsigned value) ensures(result<=8u) try{return throwing(value);}catch(int){return 8u;}

verified unsigned read(unsigned raw) ensures(result<=100u){if(validate<Percentage>( raw )){Percentage p=raw;return p;}return 0u;}

verified void set_limit(unsigned&x) invariant(x<=20u){x=20u;}

verified unsigned path(unsigned x) expects(x<5u) ensures(result==x){if(x>=5u)contradiction  none;if(x>=6u){contradiction same( x );}return x;}

verified int one_case(Flag f) expects(f==Flag::on) ensures(result==0){cases f{Flag::on=>{} omit Flag::off by contradiction  none; omit unnamed by contradiction same( 0u );}return 0;}

verified unsigned parts(const Slot&s) expects(s.count==0u) ensures(result==0u){decompose s{components( count )=>{}}return s.count;}

int main(){return one_case(Flag::on);}
