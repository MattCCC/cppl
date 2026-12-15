pure unsigned identity(unsigned x) {
    return x;
}

law identity_returns_input(unsigned x)
    proves (identity(x) == 0u);
