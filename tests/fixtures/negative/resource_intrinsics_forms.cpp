// Resource specification intrinsics of the memory safety profile where no rule
// admits them (SPEC.md MEM-028, MEM-031): under a disjunction, under a null
// test and inside an expression. Each is refused by the rule it breaks.
// tests/negative/resource_intrinsics.sh pins each refusal in C++17, C++20 and
// C++23.

verified void either(int* p, int n)
    expects (n > 0 || owns(p));

verified void guarded_owns(int* p)
    expects (p == nullptr || owns(p));

verified void inside(int* p, bool b)
    expects (b == alive(p));
