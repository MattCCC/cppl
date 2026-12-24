// `std::pair` and `std::tuple` hold their parts apart and compare them in order;
// `std::expected` holds a value or an error, and reading the one that is not
// there is undefined.
//
// SPEC: STDMODEL-005, STDOBL-022, STDOBL-023, DEFINEDBEHAVIOR-027
#include <expected>
#include <tuple>
#include <utility>

namespace products_and_results {

using Checked = std::expected<unsigned, int>;

verified unsigned true_parts_of_a_pair(unsigned a, unsigned b)
    expects (a < 100u && b < 100u)
    ensures (result == a + b)
{
    const std::pair<unsigned, unsigned> p(a, b);
    return p.first + p.second;
}

verified unsigned false_parts_exchanged(unsigned a, unsigned b)
    ensures (result == b)
{
    const std::pair<unsigned, unsigned> p(a, b);
    return p.first;
}

verified bool true_first_part_decides_the_order()
    ensures (result)
{
    const std::pair<unsigned, unsigned> a(1u, 9u);
    const std::pair<unsigned, unsigned> b(2u, 0u);
    return a < b;
}

verified bool true_second_part_decides_among_equals()
    ensures (!result)
{
    const std::pair<unsigned, unsigned> a(1u, 9u);
    const std::pair<unsigned, unsigned> b(1u, 0u);
    return a < b;
}

verified bool false_every_part_must_be_smaller()
    ensures (!result)
{
    const std::pair<unsigned, unsigned> a(1u, 9u);
    const std::pair<unsigned, unsigned> b(2u, 0u);
    return a < b;
}

verified unsigned true_third_part_of_a_tuple(unsigned n)
    ensures (result == n)
{
    const std::tuple<int, bool, unsigned> t(-1, true, n);
    return std::get<2>(t);
}

verified unsigned true_part_by_its_type(unsigned n)
    ensures (result == n)
{
    const std::tuple<int, bool, unsigned> t(-1, true, n);
    return std::get<unsigned>(t);
}

verified unsigned true_writes_one_part(unsigned n)
    ensures (result == 1u)
{
    std::tuple<unsigned, unsigned> t(n, 1u);
    std::get<0>(t) = 7u;
    return std::get<1>(t);
}

verified unsigned true_value_is_there(unsigned n)
    ensures (result == n)
{
    const Checked r(n);
    return *r;
}

verified int true_error_is_there(int e)
    ensures (result == e)
{
    const Checked r = std::unexpected(e);
    return r.error();
}

verified unsigned false_reads_the_value_of_an_error(int e)
    ensures (result == result)
{
    const Checked r = std::unexpected(e);
    return *r;
}

verified int false_reads_the_error_of_a_value(unsigned n)
    ensures (result == result)
{
    const Checked r(n);
    return r.error();
}

verified unsigned true_asks_which(Checked r)
    ensures (r.has_value() || result == 0u)
{
    if (r.has_value()) {
        return *r;
    }
    return 0u;
}

verified unsigned false_asks_the_wrong_way(Checked r)
    ensures (result == result)
{
    if (!r.has_value()) {
        return *r;
    }
    return 0u;
}

verified unsigned true_value_or(int e)
    ensures (result == 3u)
{
    const Checked r = std::unexpected(e);
    return r.value_or(3u);
}

verified bool true_error_replaced_by_a_value(int e)
    ensures (result)
{
    Checked r = std::unexpected(e);
    r = 5u;
    return r.has_value();
}

} // namespace products_and_results
