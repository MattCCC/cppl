// SPEC: STORAGE-013
//
// A member function's clause is a member, and is not read.
struct Reader {
    verified unsigned member_function(const unsigned* p) const
        expects (readable(p))
        ensures (result == *p)
    {
        return *p;
    }
};
