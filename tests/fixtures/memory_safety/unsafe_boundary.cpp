// A declared unsafe boundary and nothing else (RFC 0031 MSP-025). The
// memory-safe policy admits it and reports the claim Unchecked; the strict
// policy refuses it (MSP-027, MSP-044).
unsafe int read_cell(const int* cell) {
    return *cell;
}
