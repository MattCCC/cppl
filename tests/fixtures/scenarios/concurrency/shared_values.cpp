// An atomic or volatile object may change between two reads of it, by another
// thread or by the machine, so two reads need not agree and a value read back
// need not be the one written.
//
// SPEC: CONCUR-001, CONCUR-002, DEFINEDBEHAVIOR-021, STDOBL-030
#include <atomic>

namespace shared_values {

verified bool false_two_loads_agree(const std::atomic<unsigned>& shared)
    ensures (result)
{
    return shared.load() == shared.load();
}

verified unsigned false_reads_back_what_it_stored(std::atomic<unsigned>& shared)
    ensures (result == 5u)
{
    shared.store(5u);
    return shared.load();
}

verified bool false_two_volatile_reads_agree(const volatile unsigned& port)
    ensures (result)
{
    const unsigned first = port;
    const unsigned second = port;
    return first == second;
}

verified unsigned false_volatile_keeps_what_is_written(volatile unsigned& port)
    ensures (result == 5u)
{
    port = 5u;
    return port;
}

// The value one read gave is an ordinary value.
verified bool true_one_read_is_one_value(const volatile unsigned& port)
    ensures (result)
{
    const unsigned once = port;
    return once == once;
}

} // namespace shared_values
