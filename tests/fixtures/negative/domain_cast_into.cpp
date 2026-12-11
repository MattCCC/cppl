// SPEC: CXXTYPE-007
// A conversion into @Z is written @Z(x), never as a cast.
law cast_into(int x)
    proves (static_cast<@Z>(x) == @Z(x));

int main() {
    return 0;
}
