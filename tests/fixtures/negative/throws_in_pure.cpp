// A pure function is a definition specifications unfold, and a path that
// throws has no value to unfold to.

pure int magnitude(int x) {
    if (x < 0)
        throw 1;
    return x;
}

law magnitude_of_zero()
    proves (magnitude(0) == 0)
{
    refl;
}

int main() {
    return 0;
}
