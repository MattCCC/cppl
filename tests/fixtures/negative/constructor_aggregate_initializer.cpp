// SPEC: CONTRACT-011, CLASS-015
// A character array a string literal initializes takes its elements from the
// literal's, which is not modeled; a braced list of them is.
struct Meter {
    char first[3];
    char text[3];

    verified explicit Meter(char value)
        ensures (first[0] == value)
        : first{value, value, value}, text("ab")
    {
    }
};

int main() {
    const Meter label('a');
    return label.first[0] - label.text[0];
}
