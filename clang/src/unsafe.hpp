#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "places.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// Unsafe blocks, and the calls that run one (unsafe.cpp, unsafe_effects.cpp,
// unsafe_calls.cpp, where each is documented).
namespace cppl::clangbridge::detail {

struct CapturedCopy;
struct Signature;

// Which functions may run an unsafe block: one whose body holds one, or that
// runs such a function, to a fixed point over what the bodies this unit defines
// run -- the functions they call, the constructors and destructors of the
// objects they make and the default arguments and member initializers they leave
// to C++ -- and one of another unit unless its verification interface records its
// contract resting on none. A caller models a call to one as unsafe code of its
// own at that point: whatever such code reaches there may have changed, beside
// what the call hands over (TRUST.md TCB-UNSAFE-002, TCB-UNSAFE-004).
class UnsafeEffects {
  public:
    UnsafeEffects(CXIndex index, std::string prefix, const std::vector<Selection::RecordedFunction>& recorded);

    // A recovering allocation can run program code before returning storage.
    [[nodiscard]] bool may_install_new_handler(CXCursor at);

    [[nodiscard]] bool of(CXCursor function);

    // A call at `at` of `function`, as a diagnostic names it, and why it runs an
    // unsafe block.
    [[nodiscard]] UnsafeRun run_of(CXCursor at, CXCursor function);

    // The first unsafe code that runs where the statements and expressions of
    // `root` do, or nothing where none does.
    [[nodiscard]] std::optional<UnsafeRun> run_in(CXCursor root);

    // The calls running unsafe code that evaluating `expression` makes beside
    // those its operands do: its own, and those of the default arguments and
    // default member initializers it relies on, which it does not write.
    struct Call {
        CXCursor at = clang_getNullCursor();
        CXCursor function = clang_getNullCursor();
        bool written = true;
    };
    [[nodiscard]] std::vector<Call> calls_at(CXCursor expression);

    // Whether unsafe code `function` runs may hold, once it has returned, the
    // address of the object it returns, or of storage that object owns: a
    // constructor is handed the object it makes, and C++ may make a function's
    // result in place of the local it returns ([class.copy.elision]).
    [[nodiscard]] bool holds_result(CXCursor function);

    // Whether unsafe code may hold the address of the object `declaration`
    // declares, or of storage it owns, from where `initializer` makes it: a call
    // that makes such an object constructs it in its place ([dcl.init.general]),
    // and a container takes over the storage of one it is moved from. `held`
    // lists the declarations, by hash, whose address such code may hold.
    [[nodiscard]] bool holds_declared(CXCursor declaration, CXCursor initializer,
                                      const std::unordered_set<unsigned>& held);
    [[nodiscard]] bool holds_made(CXCursor initializer);

    // Whether a `return` in `root` hands on an object whose address such code may
    // hold, or that a call making it does. `held` grows by what `root` makes of
    // those it lists.
    bool returns_held(CXCursor root, std::unordered_set<unsigned>& held, unsigned depth = 0);

    // The storage the calls in `root` that run unsafe code are handed by
    // reference, by pointer, as a view or as the object they are made on: such
    // code may keep its address.
    void kept_by(CXCursor root, HeldStorage& kept, unsigned depth = 0);

    // Records that the contract written at `offset` of the analysis text states
    // a memory capability of its parameter `position`; and whether a call of
    // `function` owes one of its argument there. One whose contract does not
    // stand among those `verified` lists by offset is taken to.
    void states_capability(std::size_t offset, std::uint32_t position);
    [[nodiscard]] bool owes_capability(CXCursor function, std::uint32_t position,
                                       const std::vector<std::size_t>* verified) const;

  private:
    struct Known {
        bool effects = false;
        std::string holder; // the function that says so itself
        std::string clause; // what it says
    };
    const Known& known(CXCursor function);
    static std::string key_of(CXCursor function);
    void hand_over(CXCursor argument, bool by_reference, HeldStorage& kept, unsigned depth);

    CXIndex index_;
    std::optional<bool> new_handler_;
    std::string prefix_;
    std::unordered_map<std::string, std::optional<source::SourceLocation>> recorded_;
    std::unordered_map<std::string, Known> known_;
    std::unordered_map<std::string, bool> holds_result_;
    std::unordered_map<std::size_t, std::unordered_set<std::uint32_t>> capabilities_;
};

std::optional<CXCursor> unsafe_marker_of(CXCursor statement, const std::string& prefix);

std::vector<CXCursor> unsafe_blocks_in(CXCursor root, const std::string& prefix, unsigned depth = 0);

// The unsafe block `marker` marks, as a diagnostic names it.
UnsafeRun unsafe_block(CXCursor marker);

std::unordered_set<unsigned> named_declarations(CXCursor root);
std::unordered_set<unsigned> unsafe_storage_names(CXCursor block);

bool may_rebind(CXCursor root, CXCursor declaration, UnsafeEffects* effects);

// Whether a call of `callee` may write, through unsafe code, storage it is handed
// by a `const` access path: a reference or a pointer parameter, a view, or its
// implicit object (TRUST.md TCB-UNSAFE-004). Defined beside `UnsafeEffects`,
// which decides which callees hold such code.
bool writes_unsafely(UnsafeEffects* effects, CXCursor callee);

// Why a capability of the contract holds nothing any more once `run` ran, and
// why nothing stated earlier of what it reached does, which `changed` names.
std::string revocation(const UnsafeRun& run);
std::string change_by(const UnsafeRun& run, const std::string& changed);

// Why a call of `callee` that no step of its own lowers is refused where
// `locals` stand, for the unsafe code it runs, if it is.
std::optional<std::string> unsafe_call_refusal(const Signature& signature, const Locals& locals, CXCursor callee);

// Why `call`, of `callee` where `locals` stand, is refused for a memory
// capability it owes: the one the contract of this body states ended where an
// earlier call ran unsafe code (SPEC.md VERIFIED-043). Where a block of this
// body did, the obligation layer says so (`owe_capabilities`). A constructor
// owes none, for it takes neither a pointer nor a view (`constructor_refusal`).
std::optional<std::string> ended_capability(const Signature& signature, const Locals& locals, const Call& call,
                                            CXCursor callee);

// Whether `entry` is storage no code may change while it lives: a complete
// `const` object this body declares, or a part of one ([dcl.type.cv]). One a
// reference or a pointer to `const` designates may be no such object, a
// `mutable` member of one may be written, and the elements a `const` container
// owns are no parts of it.
bool constant_storage(const Local& entry);

// What a kept reference names is kept (`Locals::kept`).
void keep_referents(Locals& state);

// Counts a variable a lambda copies and its copy as held together, where unsafe
// code may hold the address of one: each goes by the other's name while the
// lambda's body runs (closure_lowering.cpp).
void keep_copies(const std::vector<CapturedCopy>& copies, Locals& state);

// The state in which C++ reads the operands of `call`, where that is not
// `locals`: `call` is the innermost of the calls running unsafe code a
// full-expression makes, so its operands are read before any of them runs.
std::optional<Locals> operands_before(const Locals& locals, CXCursor call);

} // namespace cppl::clangbridge::detail
