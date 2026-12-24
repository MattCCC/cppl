// SPEC: TUBOUND-003, TUBOUND-004
// IMPORTS: provider.unit.cpp
// This unit declares `Point` with its members exchanged, so the code of
// `moved` changes here what this unit calls `y`.

struct Point {
    unsigned y;
    unsigned x;
};

verified Point moved(const Point& p, unsigned by)
    ensures (result.x == p.x + by && result.y == p.y);

verified unsigned false_members_exchanged()
    ensures (result == 1u)
{
    const Point p{3u, 1u};
    const Point q = moved(p, 1u);
    return q.x - p.x;
}
