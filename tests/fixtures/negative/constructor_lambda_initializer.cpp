// A lambda called in a mem-initializer stands outside the constructor's body,
// where the calls of lambdas are followed, so it is refused by name
// (SPEC.md CLASS-004, CONSTRUCT-078).
class Counter {
  public:
    verified explicit Counter(unsigned start)
        expects (start < 100u)
        ensures (count_ == start + 1u)
        : count_([start] {
              return start + 1u;
          }())
    {}

    unsigned count_;
};

int main() {
    Counter counter(1u);
    return counter.count_ == 2u ? 0 : 1;
}
