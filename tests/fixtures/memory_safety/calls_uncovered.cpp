// A function calling one the profile does not cover is not covered either, and
// says which (SPEC.md MEM-058): `scaled` holds signed arithmetic, whose
// definedness the standalone resource program does not carry yet.
verified int scaled(int value)
    expects (value < 1000 && value > -1000)
    ensures (result == value * 2)
{
    return value * 2;
}

verified int scaled_once(int value)
    expects (value < 100 && value > -100)
    ensures (result == value * 2)
{
    int once = scaled(value);
    return once;
}
