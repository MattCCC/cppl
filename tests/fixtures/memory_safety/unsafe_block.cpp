// An unsafe block in an ordinary function: the function is refused as not
// modeled, and under the strict policy so is the block it reaches (RFC 0031
// MSP-027, MSP-044).
int first_cell(const int* cells) {
    unsafe {
        return cells[0];
    }
}
