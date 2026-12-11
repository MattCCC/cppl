#include "dispatch.hpp"

#include "places.hpp"
#include "signature.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

// Virtual member functions: what each overrides, and which functions a call
// dispatched on the object's dynamic type may run (SPEC.md CONTRACT-014,
// CLASS-006, CLASS-016). Everything here is Clang's resolution: which function
// is virtual, which it overrides, whether a class or a function is `final` and
// which linkage a class has. Nothing is read from how a declaration is spelled.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::qualified_name_of;
using bridge::take;

namespace {

// More overrides than any class hierarchy a unit verifies holds. A hierarchy
// past it is refused rather than followed without bound.
constexpr std::size_t kMaxOverriders = 4096;

// Whether `cursor`, a class or a member function, is declared `final`.
bool declared_final(CXCursor cursor) {
    for (const CXCursor child : children_of(cursor)) {
        if (clang_getCursorKind(child) == CXCursor_CXXFinalAttr) {
            return true;
        }
    }
    return false;
}

std::string usr_of(CXCursor cursor) {
    return take(clang_getCursorUSR(cursor));
}

} // namespace

std::vector<CXCursor> overridden_of(CXCursor method) {
    std::vector<CXCursor> found;
    CXCursor* overridden = nullptr;
    unsigned count = 0;
    clang_getOverriddenCursors(method, &overridden, &count);
    for (unsigned index = 0; index < count; ++index) {
        found.push_back(clang_getCanonicalCursor(overridden[index]));
    }
    clang_disposeOverriddenCursors(overridden);
    return found;
}

// Each virtual member function the unit declares is recorded once, by its
// canonical declaration, under every function it directly overrides. A
// definition outside the class is the same function as its declaration and
// adds nothing.
DispatchIndex::DispatchIndex(const std::vector<CXCursor>& functions) {
    std::unordered_set<std::string> seen;
    for (const CXCursor function : functions) {
        if (clang_getCursorKind(function) != CXCursor_CXXMethod || clang_CXXMethod_isVirtual(function) == 0) {
            continue;
        }
        const CXCursor canonical = clang_getCanonicalCursor(function);
        const std::string usr = usr_of(canonical);
        if (usr.empty() || !seen.insert(usr).second) {
            continue;
        }
        order_.emplace(usr, order_.size());
        for (const CXCursor overridden : overridden_of(canonical)) {
            overriders_[usr_of(overridden)].push_back(canonical);
        }
    }
}

std::optional<std::vector<CXCursor>> DispatchIndex::overriders_of(CXCursor method) const {
    std::vector<CXCursor> found;
    std::unordered_set<std::string> reached{usr_of(clang_getCanonicalCursor(method))};
    std::vector<std::string> pending{*reached.begin()};
    while (!pending.empty()) {
        if (found.size() > kMaxOverriders) {
            return std::nullopt;
        }
        const std::string at = pending.back();
        pending.pop_back();
        const auto direct = overriders_.find(at);
        if (direct == overriders_.end()) {
            continue;
        }
        for (const CXCursor overrider : direct->second) {
            std::string usr = usr_of(overrider);
            if (reached.insert(usr).second) {
                found.push_back(overrider);
                pending.push_back(std::move(usr));
            }
        }
    }
    // The order the unit declares them in, whatever order they were reached.
    std::ranges::sort(found, [this](CXCursor lhs, CXCursor rhs) {
        const auto left = order_.find(usr_of(lhs));
        const auto right = order_.find(usr_of(rhs));
        return (left == order_.end() ? 0 : left->second) < (right == order_.end() ? 0 : right->second);
    });
    return found;
}

// A call dispatched on `method` may run any override of it in any class that
// derives from the method's class. Every such class is declared in this unit
// only when none can be declared elsewhere: the method is `final`, so nothing
// overrides it; its class is `final`, so nothing derives from it; or its class
// has internal linkage, as a class of an unnamed namespace does, so a class of
// another unit cannot name it as a base. Otherwise another unit may override
// it in a class this one never sees, whose substitutability nothing here can
// check (SPEC.md TUBOUND-001, CLASS-016).
std::optional<std::string> open_dispatch(CXCursor method) {
    if (declared_final(method)) {
        return std::nullopt;
    }
    const CXCursor record = clang_getCursorSemanticParent(method);
    if (declared_final(record)) {
        return std::nullopt;
    }
    const CXLinkageKind linkage = clang_getCursorLinkage(record);
    if (linkage == CXLinkage_Internal || linkage == CXLinkage_UniqueExternal) {
        return std::nullopt;
    }
    return "'" + qualified_name_of(method) +
           "' may be overridden in a class another translation unit declares, "
           "since '" +
           qualified_name_of(record) +
           "' has external linkage and neither it nor the function is final; a call dispatched on the object's "
           "dynamic type could run that override, which this unit cannot check against the contract (SPEC.md "
           "TUBOUND-001, CLASS-016)";
}

bool abstract_member(CXCursor method) {
    return clang_getCursorKind(method) == CXCursor_CXXMethod && clang_CXXMethod_isPureVirtual(method) != 0 &&
           clang_Cursor_isNull(clang_getCursorDefinition(method)) != 0;
}

std::expected<std::vector<std::string>, std::string> dispatch_of(CXCursor call, CXCursor callee,
                                                                 const Signature& signature) {
    // `b.Base::f()` names its target: the body of the function it names runs,
    // and the call is that function's like any statically bound member call
    // (SPEC.md CLASS-008). A function with no body has nothing to run.
    if (clang_Cursor_isDynamicCall(call) == 0) {
        if (abstract_member(callee)) {
            return std::unexpected("the call names pure virtual function '" + qualified_name_of(callee) +
                                   "' by qualification, and it has no body in this unit to run; its contract "
                                   "describes its overrides (SPEC.md CLASS-014, CLASS-016)");
        }
        return std::vector<std::string>{};
    }
    if (signature.dispatch == nullptr) {
        return std::unexpected("a virtual call is not modeled here: it runs whichever override the object's "
                               "dynamic type selects (SPEC.md CLASS-016)");
    }
    if (auto open = open_dispatch(callee)) {
        return std::unexpected(*open);
    }
    const std::optional<std::vector<CXCursor>> overriders = signature.dispatch->overriders_of(callee);
    if (!overriders.has_value()) {
        return std::unexpected("'" + qualified_name_of(callee) +
                               "' has more overrides than the proof resource limit allows a call to follow");
    }
    // A function whose unsafe code may write what it is handed may write the
    // whole object it runs on, and storage of a derived class is no place a
    // caller through the base holds: what such a call leaves would be followed
    // only for the base's places (TRUST.md TCB-UNSAFE-004).
    std::vector<CXCursor> runs = *overriders;
    runs.insert(runs.begin(), callee);
    for (const CXCursor target : runs) {
        if (writes_unsafely(signature.unsafe_effects, target)) {
            return std::unexpected("a call dispatched on the object's dynamic type may run '" +
                                   qualified_name_of(target) +
                                   "', which has unsafe code that may write the object it runs on, storage of a "
                                   "derived class included; such a call is verified only where its target is "
                                   "statically determined (TRUST.md TCB-UNSAFE-004, SPEC.md CLASS-016)");
        }
    }
    std::vector<std::string> targets;
    targets.reserve(overriders->size());
    for (const CXCursor overrider : *overriders) {
        targets.push_back(usr_of(overrider));
    }
    return targets;
}

} // namespace cppl::clangbridge::detail
