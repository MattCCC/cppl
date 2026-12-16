// SPEC: TEMPLATE-001, CLASS-015
// A contract on a member function template is checked at every specialization
// of the member. This one is never called, so there is no specialization to
// check, and it is refused where it is written rather than reported verified.
// A member of a class template is the same case one level up
// (`methods_class_template.cpp`).
struct Picker {
    template <typename T>
    verified unsigned pick(T x)
        ensures (result == 0u)
    {
        return 0u;
    }
};

int main() {
    return 0;
}
