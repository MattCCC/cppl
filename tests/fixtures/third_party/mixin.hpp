// A class template of a third party's that overrides what its argument declares.
#ifndef CPPL_FIXTURE_MIXIN_HPP
#define CPPL_FIXTURE_MIXIN_HPP

#ifdef CPPL_FIXTURE_SYSTEM_HEADER
#pragma GCC system_header
#endif

namespace library {

template <class Base> struct Wrapped : Base {
    unsigned kind() const override {
        return 50u;
    }
};

} // namespace library

#endif
