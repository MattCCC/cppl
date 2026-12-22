// The twin of arrays.cpp that reads one element past the end of its array.
// The value lowering of a verified body admits a constant index within the
// extent only, so it refuses the body before the profile's resource program
// does; the resource checker refuses the same read as out of bounds (MEM-020,
// MEM-057). No object is written.
verified unsigned arrays_beyond(unsigned value)
    ensures (result == value)
{
    unsigned a[3] = {};
    a[1] = value;
    return a[3];
}
