// RFC 0032: CLI-001
// The twin of objective_cpp/language_neutral.cpp: `one` returns two.

verified int one()
    ensures (result == 1)
{
    return 2;
}
