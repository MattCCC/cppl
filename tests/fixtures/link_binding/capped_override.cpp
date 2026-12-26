// The strong definition can replace the inline function that capped_sum
// relies on. Neither this object nor the original has a record for capped.
unsigned capped_sum(unsigned, unsigned);

#ifdef REPLACE_CAPPED
unsigned capped(unsigned) {
    return 125u;
}
#endif

int main() {
    return capped_sum(1u, 2u) <= 200u ? 0 : 1;
}
