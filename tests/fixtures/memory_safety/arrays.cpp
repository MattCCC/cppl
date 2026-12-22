// A local array under the profile, written and read at constant indices.
// Every bound the resource checker owes is met, so the body is covered
// (SPEC.md MEM-057).
verified unsigned arrays(unsigned value)
    ensures (result == value)
{
    unsigned a[3] = {};
    a[1] = value;
    return a[1] + a[0];
}
