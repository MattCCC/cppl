// SPEC: CONSTRUCT-004
#include <string>

verified std::size_t probe()
    ensures (result == 3ul)
{
    const std::string text = "abc";
    return text.size();
}

int main() {
    return probe() == 3ul ? 0 : 1;
}
