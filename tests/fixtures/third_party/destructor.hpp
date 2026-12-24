// Classes of a third party's that derive from a class with a verified virtual
// destructor: one provides a destructor, the other has a member whose destructor
// the generated one runs.
#ifndef CPPL_FIXTURE_DESTRUCTOR_HPP
#define CPPL_FIXTURE_DESTRUCTOR_HPP

#ifdef CPPL_FIXTURE_SYSTEM_HEADER
#pragma GCC system_header
#endif

namespace library {

inline unsigned destroyed = 0u;

struct Base {
    virtual verified ~Base()
        ensures (true)
    {}
};

struct Loud : Base {
    ~Loud() override {
        destroyed = 50u;
    }
};

struct Member {
    ~Member() {
        destroyed = 50u;
    }
};

struct Wide : Base {
    Member member;
};

} // namespace library

#endif
