// An unsafe block is not modeled, so whether it assigned a local it names
// is not known after it.

unsafe unsigned device();

unsafe unsigned device() {
    return 4u;
}

verified unsigned read_after(unsigned y)
    ensures (result == result)
{
    unsigned x;
    unsafe {
        x = device();
    }
    return x;
}

int main() {
    return static_cast<int>(read_after(0u)) - 4;
}
