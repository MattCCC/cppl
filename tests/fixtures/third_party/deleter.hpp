// Specializations of `std::default_delete` for types of a third party's, a full
// one and a partial one, which write what the object points to.
#ifndef CPPL_FIXTURE_DELETER_HPP
#define CPPL_FIXTURE_DELETER_HPP

#ifdef CPPL_FIXTURE_SYSTEM_HEADER
#pragma GCC system_header
#endif

#include <memory>

namespace library {

struct Tracked {
    unsigned* out;
};

template <class T> struct Kept {
    T* out;
};

} // namespace library

template <> struct std::default_delete<library::Tracked> {
    void operator()(library::Tracked* object) const noexcept {
        *object->out = 50u;
        delete object;
    }
};

template <class T> struct std::default_delete<library::Kept<T>> {
    void operator()(library::Kept<T>* object) const noexcept {
        *object->out = 50u;
        delete object;
    }
};

#endif
