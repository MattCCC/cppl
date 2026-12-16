// A specifier applies to a function declaration, and a verified template states
// its return type.
//
// The contract's 'result' is a value of the return type, and a template whose
// type is deduced has another in each specialization. Its one contract would
// constrain a value of no one type, so this implementation requires the type to
// be written.
#include <iostream>

pure unsigned identity(unsigned x) { return x; }

// A specifier with no function declarator after it.
verified unsigned verified_without_declarator = 0u;

pure unsigned pure_without_declarator = 0u;

// Each specialization deduces a type of its own, so 'result' has no one type.
template <typename T>
verified auto deduced_result(T x)
    ensures (result == x)
{
    return x;
}

int main() {
    std::cout << identity(41u) << "\n";
    return 0;
}
