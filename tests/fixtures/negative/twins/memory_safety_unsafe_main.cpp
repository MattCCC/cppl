// The refused twin of memory_safety/unsafe_main.cpp: `main` is not declared
// unsafe, so it is a definition the profile cannot check, refused by name
// (RFC 0031 MSP-003, MSP-042).
int main() {
    return 0;
}
