// SPEC: CXXTYPE-007
// No conversion takes a value of @Z back to a machine integer.
law back(int x)
    proves (static_cast<int>(@Z(x)) == x);

int main() {
    return 0;
}
