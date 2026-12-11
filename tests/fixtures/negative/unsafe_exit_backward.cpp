// A `goto` out of an unsafe block to a label before it forms a loop that
// states no invariant (SPEC.md C.11), as it would from outside a block.
unsafe unsigned sample();

verified unsigned backward(unsigned x)
    ensures (result == x)
{
again:
    unsafe {
        if (sample() == 0u) {
            goto again;
        }
    }
    return x;
}

int main() {
    return 0;
}
