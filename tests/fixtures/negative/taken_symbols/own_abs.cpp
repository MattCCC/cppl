// SPEC: DECLCOVER-031, STDOBL-043
// The program declares `abs` itself, and no header of the library does. Nothing
// says then that the function is the library's, so the model of that one says
// nothing of it.
extern "C" int abs(int);

verified int magnitude(int x)
    expects (x > -100 && x < 100)
    ensures (result == x || result == -x)
{
    return abs(x);
}
