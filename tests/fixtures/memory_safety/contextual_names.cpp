// The words of the memory safety profile, and C++L's own, used as ordinary
// names. They stay names under the profile as outside it, and a definition
// is refused by the name it has (RFC 0031 MSP-004, SPEC.md WORD-001).
int profile;
int memory_safe;
int strict;
int owns;
int alive;
int borrows;
int unsafe_count;
constexpr int checked = 1;

int memory(int region) {
    return region + checked;
}
