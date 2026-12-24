// A verified function of a third party's that writes what it is handed.
#ifndef CPPL_FIXTURE_COUNTER_HPP
#define CPPL_FIXTURE_COUNTER_HPP

#ifdef CPPL_FIXTURE_SYSTEM_HEADER
#pragma GCC system_header
#endif

namespace library {

verified unsigned next_index(unsigned& index)
    expects (index < 2u)
    ensures (index == old(index) + 1u && result == old(index))
{
    const unsigned was = index;
    ++index;
    return was;
}

} // namespace library

#endif
