// SPEC: STORAGE-013
//
// Only an integer or `bool` object is spoken of.
enum class Mode : unsigned { off, on };

verified bool enumerated(const Mode* p)
    expects (readable(p))
    ensures (result == (*p == Mode::on))
{
    return *p == Mode::on;
}
