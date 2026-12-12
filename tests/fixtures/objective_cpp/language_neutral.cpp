// A verified C++ unit that needs nothing of C++ to preprocess. Compiled as
// C++ or Objective-C++ it is checked; compiled in a language C++L does not
// verify, C or Objective-C, whatever its name says, it is refused, never
// compiled with its C++L read as anything else (RFC 0032 CLI-001), which
// negative/objective_cpp.sh shows.

verified int one()
    ensures (result == 1)
{
    return 1;
}
