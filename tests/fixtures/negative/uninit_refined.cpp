// A refined local owes its predicate at each write.

type Small = unsigned where (self < 10u);

verified unsigned refined(unsigned y)
    ensures (result < 10u)
{
    Small s;
    s = y;
    return s;
}

int main() {
    return static_cast<int>(refined(3u)) - 3;
}
