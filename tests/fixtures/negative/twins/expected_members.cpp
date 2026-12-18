// SPEC: STDMODEL-005. Read both alternatives and replace an error with a value.
#include <cstdio>
#include <expected>

struct Response {
    std::expected<int, unsigned> status;
    int count;
};

verified int read_status(const Response& r)
    ensures (result == (r.status.has_value() ? *r.status : r.count))
{
    if (r.status.has_value())
        return *r.status;
    return r.count;
}

verified int replace_status(Response& r)
    ensures (result == 7)
{
    r.status = 6;
    if (r.status.has_value())
        return *r.status;
    return r.count;
}

int main() {
    Response failed{std::unexpected(2u), 9};
    Response ok{4, 6};
    const int fallback = read_status(failed);
    const int replaced = replace_status(failed);
    std::printf("%d %d %d %d\n", fallback, replaced, read_status(failed), read_status(ok));
}
