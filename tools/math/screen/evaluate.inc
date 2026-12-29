// Shared by the CPU and OpenCL search. Every live operand lies in
// [-32000,32000], so even a product is representable in a signed int.
// Unknowns never count as witnesses. Lazy operations mask unused arms.
#define UNKNOWN 32001
#ifndef PROGRAM
#define PROGRAM const unsigned*
#endif

static inline unsigned evaluate(PROGRAM code, unsigned sample) {
    int reg[112];
    for (unsigned i = 0; i < code[0]; ++i) {
        const unsigned instruction = code[16 + i];
        const unsigned op = instruction & 255u;
        const unsigned x = (instruction >> 8) & 255u;
        const unsigned y = (instruction >> 16) & 255u;
        const unsigned z = instruction >> 24;
        const int a = x < i ? reg[x] : UNKNOWN;
        const int b = y < i ? reg[y] : UNKNOWN;
        int v = UNKNOWN;
        if (op == 0)
            v = (int)(x + 256u * y);
        else if (op <= 3) {
            v = (int)((sample >> x) & ((1u << y) - 1u));
            if (op == 1)
                v -= 1 << (y - 1);
        } else if (a != UNKNOWN) {
            if (op == 19)
                v = a ? b : reg[z];
            else if (op == 20)
                v = a >= 0 ? a : UNKNOWN;
            else if (op == 21)
                v = a;
            else if (op == 15)
                v = !a;
            else if (op == 16 && !a)
                v = 0;
            else if ((op == 17 && a) || (op == 18 && !a))
                v = 1;
            else if (b != UNKNOWN) {
                switch (op) {
                    case 4:
                        v = a + b;
                        break;
                    case 5:
                        v = a - b;
                        break;
                    case 6:
                        v = a * b;
                        break;
                    case 7:
                        if (b)
                            v = a / b;
                        break;
                    case 8:
                        if (b)
                            v = a % b;
                        break;
                    case 9:
                        v = a < b;
                        break;
                    case 10:
                        v = a <= b;
                        break;
                    case 11:
                        v = a > b;
                        break;
                    case 12:
                        v = a >= b;
                        break;
                    case 13:
                        v = a == b;
                        break;
                    case 14:
                        v = a != b;
                        break;
                    case 16:
                    case 17:
                    case 18:
                        v = !!b;
                        break;
                    default:
                        break;
                }
            }
        }
        reg[i] = v < -32000 || v > 32000 ? UNKNOWN : v;
    }
    unsigned missing = 0;
    for (unsigned i = 0; i < code[2]; ++i) {
        const int p = reg[code[4 + i]];
        if (p == UNKNOWN)
            return 4u;
        if (!p)
            missing |= 8u << i;
    }
    const int goal = reg[code[3]];
    if (goal == UNKNOWN)
        return 4u;
    if (!missing)
        return goal ? 1u : 2u;
    return !goal && !(missing & (missing - 1u)) ? missing : 0u;
}
