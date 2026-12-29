// SPEC: STORAGE-013
//
// Where the unit declares a refinement, an object whose type is written through
// an alias is not spoken of: the alias may state one.
type Small = unsigned where (self < 4u);

verified unsigned refined(const Small* p)
    expects (readable(p))
    ensures (result == *p)
{
    return *p;
}
