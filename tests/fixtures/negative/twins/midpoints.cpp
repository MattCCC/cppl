// The refused twin of fixtures/midpoints.cpp: a midpoint is claimed to be
// below the greater of the two values also where they are equal.
#include <numeric>

verified int middle(int low, int high)
    expects (low <= high)
    ensures (result >= low && result < high)
{
    return std::midpoint(low, high);
}

int main() {
    return middle(1, 3) == 2 ? 0 : 1;
}
