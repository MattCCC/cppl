// The refused twin of memory_safety/unsafe_boundary.cpp: the function is not
// declared unsafe, so it is not a declared boundary but a definition the
// profile cannot check, refused by name (RFC 0031 MSP-003, MSP-025).
int read_cell(const int* cell) {
    return *cell;
}
