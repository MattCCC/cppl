#include <cstdio>
#include <cstring>

// A checked core, plus an ordinary C++ boundary that enforces the precondition.
verified unsigned withdraw(unsigned balance, unsigned amount)
    expects (amount <= balance)
    ensures (result == balance - amount)
{
    return balance - amount;
}

int main(int argc, char** argv) {
    // The sample chooses one of two inputs to exercise both boundary paths.
    if (argc != 2) {
        return 2;
    }
    const unsigned balance = 10u;
    unsigned amount = 0u;
    if (std::strcmp(argv[1], "valid") == 0) {
        amount = 3u;
    } else if (std::strcmp(argv[1], "invalid") == 0) {
        amount = 11u;
    } else {
        return 2;
    }
    if (amount > balance) {
        std::puts("rejected");
        return 1;
    }
    std::printf("%u\n", withdraw(balance, amount));
    return 0;
}
