// SPEC: STDMODEL-012, STDMODEL-013, STDMODEL-015, STDMODEL-018, STDMODEL-025
#include <vector>

verified unsigned wrote_after_push()
    ensures (result == 3u)
{
    std::vector<unsigned> values;
    values.push_back(3u);
    values[0] = 9u;
    return values[0];
}

verified unsigned different_generation()
    ensures (result == 3u)
{
    std::vector<unsigned> values;
    values.push_back(3u);
    values.clear();
    values.push_back(9u);
    return values[0];
}

verified unsigned past_end()
    ensures (result == 3u)
{
    std::vector<unsigned> values;
    values.push_back(3u);
    return values[1];
}

verified unsigned stale_reference()
    ensures (result == 3u)
{
    std::vector<unsigned> values;
    values.push_back(3u);
    const unsigned& first = values[0];
    values.push_back(5u);
    return first;
}

verified void extend(std::vector<unsigned>& values)
    ensures (values.size() == old(values.size()) + 1u)
{
    values.push_back(3u);
}

verified unsigned changed_by_call()
    ensures (result == 9u)
{
    std::vector<unsigned> values;
    extend(values);
    values.push_back(9u);
    return values[0];
}
