// Resource specification intrinsics whose lookup or operands a rule refuses
// under the memory safety profile (SPEC.md MEM-026, MEM-027), beside one that
// is the intrinsic and is still refused, since no contract stating one is
// checked yet (RFC 0031 MSP-055). tests/negative/resource_intrinsics.sh pins
// each refusal in C++17, C++20 and C++23.

bool owns(const int* p);

namespace store {
struct Cell {
    int value;
};

bool alive(const Cell* cell);
} // namespace store

// Ordinary lookup finds 'owns' where the clause stands.
verified void held(int* p)
    expects (owns(p));

// Argument-dependent lookup could find 'store::alive' by the operand's type.
verified void kept(store::Cell* cell)
    expects (alive(cell));

// Nothing declares 'disjoint' for any lookup to find, whatever the operands.
verified void apart(store::Cell* cell, store::Cell* other, int n)
    expects (disjoint(cell, n, other, n));

// An integer is no pointer, so this is not the intrinsic; 'owns' is declared.
verified void counted(int n)
    expects (owns(n));

// An integer is no pointer, and nothing declares 'aliases'.
verified void paired(int* p, int n)
    expects (aliases(p, n));

// An element count is integral.
verified void spaced(int* p, int* q, int n)
    expects (disjoint(p, q, q, n));

// A borrowed source is a pointer or a reference parameter.
verified int* lent(int* p, int n)
    ensures (borrows(result, n));

// A borrowed pointer is the one returned, named 'result'.
verified int* passed(int* p, int* q)
    ensures (borrows(p, q));

// A precondition binds no 'result', whatever its last parameter is called.
verified void early(int* p, int* q)
    expects (borrows(q, p));
