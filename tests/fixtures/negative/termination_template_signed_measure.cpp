// SPEC: TERMINATION-005, TEMPLATE-001
// The specialization at `unsigned` measures a value with a least one; the one
// at `int` does not, and is refused.
template <typename T>
verified T drain(T amount)
    expects (amount >= 0)
    ensures (result == 0)
    decreases (amount)
{
    if (amount == 0) {
        return amount;
    }
    return drain<T>(amount / 2);
}

int main() {
    return drain<int>(4) + static_cast<int>(drain<unsigned>(4u));
}
