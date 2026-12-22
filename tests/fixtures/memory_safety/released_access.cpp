// Reads through pointers to objects no longer there: the profile refuses each
// function and names where the access stands and where the storage it
// designates was released (RFC 0031 section 10, MSP-003). The verified
// function beside them gives the unit its checked erased bytes.
verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

int scoped(int a) {
    int* p = &a;
    {
        int x = a;
        p = &x;
    }
    return *p;
}

int deleted(int a) {
    int* p = new int(a);
    delete p;
    return *p;
}
