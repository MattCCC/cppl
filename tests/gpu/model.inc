// Integer-only source shared by GLSL, Metal and the timed CPU model.
// U is an unsigned 64-bit word. Each result is checked independently by oracle.cpp.
struct Answer {
    U v0, v1, v2, v3, v4, v5, v6, v7, v8;
};

U bitAt(int n) {
    return U(1) << n;
}
U flag(bool b) {
    return b ? U(1) : U(0);
}
U highProduct(U a, U b) {
    U mask = bitAt(32) - U(1);
    U x = a & mask, y = b & mask;
    U h = a >> 32, k = b >> 32;
    U t = h * y + ((x * y) >> 32);
    return h * k + (t >> 32) + (((t & mask) + x * k) >> 32);
}

struct Pair {
    U lo, hi;
};
Pair pairOf(U lo, U hi) {
    return PAIR(lo, hi);
}
Pair opposite(Pair x) {
    return pairOf(U(0) - x.lo, ~x.hi + flag(x.lo == U(0)));
}

// Signed 128-bit truncating division. Magnitudes are at most 2^127,
// so doubling a partial remainder never loses a bit.
Answer wideDivide(Pair n, Pair d) {
    bool sn = (n.hi >> 63) != U(0), sd = (d.hi >> 63) != U(0);
    if (sn)
        n = opposite(n);
    if (sd)
        d = opposite(d);
    Pair q = pairOf(U(0), U(0)), r = q;
    bool overflow = sn && sd && n.hi == bitAt(63) && n.lo == U(0) && d.lo == U(1) && d.hi == U(0);
    bool valid = (d.lo | d.hi) != U(0) && !overflow;
    if (valid) {
        for (int i = 0; i < 128; ++i) {
            r = pairOf((r.lo << 1) | (n.hi >> 63), (r.hi << 1) | (r.lo >> 63));
            n = pairOf(n.lo << 1, (n.hi << 1) | (n.lo >> 63));
            bool take = r.hi > d.hi || (r.hi == d.hi && r.lo >= d.lo);
            q = pairOf((q.lo << 1) | flag(take), (q.hi << 1) | (q.lo >> 63));
            if (take)
                r = pairOf(r.lo - d.lo, r.hi - d.hi - flag(r.lo < d.lo));
        }
    }
    if (sn != sd)
        q = opposite(q);
    if (sn)
        r = opposite(r);
    return ANSWER(q.lo, q.hi, r.lo, r.hi, flag(valid), U(0), U(0), U(0), U(0));
}

Answer machine(U x, U y, U width, U isSigned) {
    U signMask = bitAt(int(width) - 1);
    U mask = signMask + (signMask - U(1));
    U bias = isSigned != U(0) ? signMask : U(0);
    bool sx = (x & bias) != U(0), sy = (y & bias) != U(0);
    U a = sx ? (U(0) - x) & mask : x;
    U b = sy ? (U(0) - y) & mask : y;
    U sum = (x + y) & mask, diff = (x - y) & mask;
    bool plusOk = bias == U(0) ? sum >= x : sx != sy || ((sum & bias) != U(0)) == sx;
    bool minusOk = bias == U(0) ? x >= y : sx == sy || ((diff & bias) != U(0)) == sx;
    U limit = bias == U(0) ? mask : bias - flag(sx == sy);
    bool timesOk = highProduct(a, b) == U(0) && a * b <= limit;
    U q = U(0), r = a;
    if (b != U(0)) {
        q = a / b;
        r = a - q * b;
    }
    if (sx != sy)
        q = U(0) - q;
    if (sx)
        r = U(0) - r;
    return ANSWER(sum, diff, (x * y) & mask, flag(plusOk), flag(minusOk), flag(timesOk), q & mask, r & mask,
                  flag((x ^ bias) < (y ^ bias)));
}

// Finite values are (-1)^neg * mant * 2^(power-62). Alignment preserves
// all discarded nonzero bits in bit zero until the single final rounding.
struct Real {
    U mant;
    int power;
    bool neg, inf, nanValue;
};
U jam(U x, int n) {
    if (n <= 0)
        return x;
    if (n >= 64)
        return flag(x != U(0));
    return (x >> n) | flag((x & (bitAt(n) - U(1))) != U(0));
}
Real normalized(Real x) {
    if (x.mant == U(0))
        return x;
    if (x.mant >= bitAt(63)) {
        x.mant = jam(x.mant, 1);
        ++x.power;
    }
    for (int s = 32; s > 0; s >>= 1) {
        if (x.mant < bitAt(63 - s)) {
            x.mant <<= s;
            x.power -= s;
        }
    }
    return x;
}
Real decodeReal(U bits, int f, int bias) {
    Real x = REAL(U(0), 0, false, false, false);
    int e = int((bits >> f) & U(2 * bias + 1));
    x.neg = (bits & bitAt(f == 23 ? 31 : 63)) != U(0);
    x.mant = bits & (bitAt(f) - U(1));
    x.nanValue = e == 2 * bias + 1 && x.mant != U(0);
    x.inf = e == 2 * bias + 1 && !x.nanValue;
    if (e != 0)
        x.mant |= bitAt(f);
    x.power = (e == 0 ? 1 : e) - bias + 62 - f;
    return normalized(x);
}
U encodeReal(Real x, int f, int bias) {
    U s = x.neg ? bitAt(f == 23 ? 31 : 63) : U(0);
    U infinityBits = U(2 * bias + 1) << f;
    if (x.nanValue)
        return infinityBits | bitAt(f - 1);
    if (x.inf || x.power > bias)
        return s | infinityBits;
    if (x.mant == U(0))
        return s;
    int e = x.power + bias;
    int shift = 62 - f + (e < 1 ? 1 - e : 0);
    U extended = jam(x.mant, shift - 2);
    U rounded = (extended >> 2) + flag((extended & U(3)) == U(3) || (extended & U(7)) == U(6));
    // Addition carries a rounded mantissa into the next binade, even at overflow.
    return s | ((U(e < 1 ? 0 : e - 1) << f) + rounded);
}
Real plusReal(Real x, Real y) {
    if (x.nanValue || y.nanValue || (x.inf && y.inf && x.neg != y.neg)) {
        x.nanValue = true;
        return x;
    }
    if (x.inf)
        return x;
    if (y.inf)
        return y;
    if (x.mant == U(0)) {
        if (y.mant == U(0))
            y.neg = x.neg && y.neg;
        return y;
    }
    if (y.mant == U(0))
        return x;
    if (x.power < y.power || (x.power == y.power && x.mant < y.mant)) {
        Real t = x;
        x = y;
        y = t;
    }
    U b = jam(y.mant, x.power - y.power);
    x.mant = x.neg == y.neg ? x.mant + b : x.mant - b;
    if (x.mant == U(0))
        x.neg = false;
    return normalized(x);
}
Real productReal(Real x, Real y, bool divideValues) {
    bool zx = x.mant == U(0), zy = y.mant == U(0);
    x.neg = x.neg != y.neg;
    x.nanValue =
        x.nanValue || y.nanValue || (divideValues ? (zx && zy) || (x.inf && y.inf) : (zx && y.inf) || (zy && x.inf));
    x.inf = x.inf || (divideValues ? zy : y.inf);
    if (x.nanValue || x.inf)
        return x;
    if (zx || (divideValues ? y.inf : zy)) {
        x.mant = U(0);
        x.power = 0;
        return x;
    }
    if (divideValues) {
        U rem = x.mant, q = U(0);
        for (int i = 0; i < 63; ++i) {
            bool take = rem >= y.mant;
            q = (q << 1) | flag(take);
            rem = (rem - (take ? y.mant : U(0))) << 1;
        }
        x.mant = q | flag(rem != U(0));
        x.power -= y.power;
    } else {
        x.mant = highProduct(x.mant, y.mant) | flag(x.mant * y.mant != U(0));
        x.power += y.power + 2;
    }
    return normalized(x);
}
Answer floatingPoint(U a, U b, Pair integerBits, int f) {
    int bias = f == 23 ? 127 : 1023;
    Real x = decodeReal(a, f, bias), y = decodeReal(b, f, bias);
    Real negative = x, subtrahend = y;
    negative.neg = !x.neg;
    subtrahend.neg = !y.neg;
    bool unordered = x.nanValue || y.nanValue;
    bool eq = !unordered && (a == b || (x.mant == U(0) && y.mant == U(0)));
    bool lt = !unordered && !eq && (x.neg != y.neg ? x.neg : (x.neg ? a > b : a < b));
    U predicates = flag(eq) | (flag(lt) << 1) | (flag(lt || eq) << 2) | (flag(unordered) << 3) |
                   (flag(x.nanValue) << 4) | (flag(x.inf) << 5) | (flag(!x.inf && !x.nanValue) << 6) |
                   (flag(!x.nanValue && x.neg) << 7);
    U truncated = U(0);
    if (!x.nanValue && !x.inf && x.power >= 0 && x.power < 126) {
        if (x.power <= 62)
            truncated = x.mant >> (62 - x.power);
        else
            truncated = x.mant << (x.power - 62);
        if (x.neg)
            truncated = U(0) - truncated;
    }
    Real fromInt = REAL(U(0), 0, false, false, false);
    fromInt.neg = (integerBits.hi >> 63) != U(0);
    if (fromInt.neg)
        integerBits = opposite(integerBits);
    fromInt.mant = integerBits.lo;
    fromInt.power = 62;
    if (integerBits.hi != U(0)) {
        // Shift until the high limb is empty, keeping the sticky bit.
        for (int j = 0; j < 64 && integerBits.hi != U(0); ++j) {
            fromInt.mant = jam(fromInt.mant, 1) | (integerBits.hi << 63);
            integerBits.hi >>= 1;
            ++fromInt.power;
        }
    }
    return ANSWER(encodeReal(plusReal(x, y), f, bias), encodeReal(plusReal(x, subtrahend), f, bias),
                  encodeReal(productReal(x, y, false), f, bias), encodeReal(productReal(x, y, true), f, bias),
                  encodeReal(negative, f, bias), predicates, truncated,
                  encodeReal(x, f == 23 ? 52 : 23, f == 23 ? 1023 : 127), encodeReal(normalized(fromInt), f, bias));
}

// Substitute z = x + a*y into (z+b)*(z-c) over Z/16. Compare the
// expanded polynomial at every assignment and return all predicate bits.
Answer finiteRing(U a, U b, U c, U threshold) {
    U masks[4];
    U errors = U(0);
    for (int yBlock = 0; yBlock < 4; ++yBlock) {
        U bits = U(0);
        for (int i = 0; i < 64; ++i) {
            U x = U(i & 15), y = U(yBlock) * U(4) + U(i >> 4);
            U z = (x + a * y) & U(15);
            U p = ((z + b) * (z - c)) & U(15);
            U expanded = x * x + U(2) * a * x * y + a * a * y * y + (b - c) * x + (b - c) * a * y - b * c;
            errors += flag((expanded & U(15)) != p);
            bits |= flag(p < threshold) << i;
        }
        masks[yBlock] = bits;
    }
    return ANSWER(masks[0], masks[1], masks[2], masks[3], errors, U(0), U(0), U(0), U(0));
}

// Two ordered rows x-a <= 0 and b-x <= 0 of arithmetic_test's Farkas sum.
// Return the residual and enumerate the counterexamples on u8.
Answer certificate(U a, U b, U m, U n) {
    U witnesses = U(0);
    for (int x = 0; x < 256; ++x)
        witnesses += flag(U(x) <= a && U(x) >= b);
    U coeff = m - n, constantTerm = b * n - a * m;
    bool contradiction = m > U(0) && n > U(0) && coeff == U(0) && b * n > a * m;
    return ANSWER(coeff, constantTerm, flag(contradiction), witnesses, U(0), U(0), U(0), U(0), U(0));
}
Answer computeCase(uint kind, U a, U b, U c, U d) {
    if (kind == 0u)
        return machine(a, b, c, d);
    if (kind == 1u)
        return wideDivide(pairOf(a, b), pairOf(c, d));
    if (kind == 2u || kind == 3u)
        return floatingPoint(a, b, pairOf(c, d), kind == 2u ? 23 : 52);
    if (kind == 4u)
        return finiteRing(a, b, c, d);
    return certificate(a, b, c, d);
}
