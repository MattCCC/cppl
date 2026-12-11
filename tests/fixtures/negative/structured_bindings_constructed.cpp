class Made {
  public:
    unsigned low;
    unsigned high;

    verified Made(unsigned x)
        expects (x < 100u)
        ensures (low == x && high == x + 1u) : low(x),
          high(x + 1u) {}
};

verified unsigned made_sum(unsigned x)
    expects (x < 50u)
    ensures (result == x + x)
{
    auto [a, b] = Made(x);
    return a + b;
}

int main() {
    return 0;
}
