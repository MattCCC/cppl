// Out of layout: `cppl-format --check` refuses this unit. A constraint stands in
// the header of a template and after a declarator with a contract, templates are
// instantiated explicitly, and their members have contracts
// (format/format_meaning.sh).

template<class T>concept Word=sizeof(T)==4;

template<class T>requires(sizeof(T)==4) verified T in_the_header(T x) ensures(result==x){return x;}

template<Word T> verified T after_the_declarator(T x) requires(sizeof(T)<=8) expects(x==x) ensures(result==x){return x;}

template<class T>struct Cell{T value;verified T get()const requires Word<T> ensures(result==value){return value;}};
template struct Cell< unsigned > ;
extern  template struct Cell< int >;
template unsigned in_the_header <unsigned>( unsigned );

verified unsigned used(unsigned x) ensures(result==x){return after_the_declarator(in_the_header(x));}

verified unsigned stored(unsigned x) ensures(result==x){Cell<unsigned>cell{x};return cell.get();}

int main(){return 0;}
