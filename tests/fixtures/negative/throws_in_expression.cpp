// A throw inside an expression is not a path's end the walk can see.

verified int checked(int x)
    ensures (result >= 0)
{
    return x >= 0 ? x : throw 1;
}

int main() {
    return 0;
}
