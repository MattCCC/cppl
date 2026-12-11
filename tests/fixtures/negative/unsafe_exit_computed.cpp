// A computed `goto` names no label, so where control goes when it leaves an
// unsafe block is not known (SPEC.md C.11).
verified unsigned computed(unsigned x)
    ensures (result == x)
{
    unsafe {
        goto *&&done;
    }
done:
    return x;
}

int main() {
    return 0;
}
