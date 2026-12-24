// Holds no C++L: the name of a domain stands in a string alone. The compile is
// given the preprocessed text all the same, in which the name is as written.
#define SAID(text) #text

int main() {
    const char* const said = SAID(@Z);
    return said[0] == '@' && said[1] == 'Z' && said[2] == '\0' ? 7 : 0;
}
