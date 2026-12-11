// SPEC: WORD-004
// $Z is the name the analysis text gives @Z, so a program cannot declare it.
int $Z = 0;

law trivial()
    proves (forall (@Z z) { z == z });

int main() {
    return $Z;
}
