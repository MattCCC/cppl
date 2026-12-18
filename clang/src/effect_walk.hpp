#pragma once

#include "closures.hpp"
#include "effect_events.hpp"
#include "places.hpp"
#include "statements.hpp"
#include "unsafe.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail::effects {

// The storage an access reaches: a local of this body by its declaration, or
// storage the caller owns. The implicit object and every reference parameter
// may share that storage, so all of it is one key.
struct Key {
    bool external = false;
    unsigned storage = 0;
    bool operator==(const Key&) const = default;
};

// The side effects and the commas or braced lists enclosing a read or a
// write, and which operand or element of each it stands in.
struct Position {
    std::vector<std::size_t> effects;
    std::vector<std::pair<std::size_t, std::size_t>> commas;
    std::vector<std::size_t> calls; // the calls whose arguments it stands in
};

// A call the expression makes, where it stands.
struct CallSite {
    Position at;
    std::size_t effect = 0; // the effect its writes are, for one that writes
};

struct Touch {
    Key key;
    Position at;
    CXCursor cursor = clang_getNullCursor();
    CXCursor declaration = clang_getNullCursor();   // the storage's, for a local
    std::optional<std::size_t> write;               // the effect, for a write
    bool statement = false;                         // the write the statement itself makes
    bool before = false;                            // read by a condition the route was split on, before every effect
    std::optional<std::size_t> call = std::nullopt; // the call site, for a write a call makes
};

// Whether an operand is evaluated wherever the expression is, only on some
// paths, or in a way this walk does not model.
enum class Evaluation : std::uint8_t { Always, Conditional, Unknown };

// How the value of an operand is used: read as a value, discarded, or
// anything else, such as an object an operator or a reference designates.
enum class Use : std::uint8_t { Value, Discarded, Other };

class Walk {
  public:
    Walk(const Locals& locals, const std::vector<ChosenArm>& chosen, const std::unordered_set<unsigned>& escaped,
         const std::unordered_set<unsigned>& unconfined, bool ordered_assignment, UnsafeEffects* unsafe)
        : locals_(locals),
          chosen_(chosen),
          escaped_(escaped),
          unconfined_(unconfined),
          ordered_assignment_(ordered_assignment),
          unsafe_(unsafe) {}

    std::vector<EffectEvent> events;
    std::optional<std::string> refusal;
    // The call the statement evaluates as a whole, a call statement, an
    // initializer, a returned value or a condition, which its lowering
    // evaluates after everything inside it.
    CXCursor whole = clang_getNullCursor();
    // The constructions that initialize the objects a declaration declares,
    // each lowered as that object's (constructed_objects.cpp), and the
    // declarations marked verified.
    std::vector<CXCursor> declared;
    const std::vector<std::size_t>* verified = nullptr;

    void visit(CXCursor cursor, Use use, Evaluation evaluation, bool early, unsigned depth);

    // The write a statement makes itself, after everything in it is evaluated.
    void statement(CXCursor effect);

    void finish();

    // An assignment's operands where the mode sequences its right operand
    // before its left: on the two sides of one sequencing point, right first.
    void ordered_operands(CXCursor assignment, const std::vector<CXCursor>& operands, bool early, unsigned depth);

    // A call of a lambda this body follows: its arguments, then its body,
    // which touches what it reaches where the call stands.
    void lambda_call(const ClosureCall& call, Evaluation evaluation, bool early, unsigned depth);

  private:
    struct Target {
        std::optional<Key> key;
        CXCursor declaration = clang_getNullCursor();
        bool through_pointer = false;
    };

    std::optional<Target> storage_of(CXCursor declaration) const;
    Target target_of(CXCursor place, unsigned depth) const;
    void refuse(std::string why) {
        if (!refusal) {
            refusal = std::move(why);
        }
    }
    bool confined(const Touch& write) const;
    // Whether `cursor` makes a temporary by a verified constructor, a step of
    // its own, and whether the value of `element` is one already made.
    bool makes_temporary(CXCursor cursor) const;
    bool made_already(CXCursor element) const;
    bool reaches_other_calls(std::size_t own) const;
    void call(CXCursor cursor, const std::vector<CXCursor>& children, Evaluation evaluation, bool early,
              unsigned depth);
    bool indexed(CXCursor cursor, const std::vector<CXCursor>& children, Evaluation evaluation, bool early,
                 unsigned depth);

    const Locals& locals_;
    const std::vector<ChosenArm>& chosen_;
    const std::unordered_set<unsigned>& escaped_;
    const std::unordered_set<unsigned>& unconfined_;
    bool ordered_assignment_ = false;
    UnsafeEffects* unsafe_ = nullptr;
    std::vector<Touch> touches_;
    std::vector<CallSite> call_sites_;
    // The lambda calls whose bodies may reach storage they do not name.
    std::vector<std::size_t> unbounded_;
    Position here_;
    std::size_t effects_ = 0;
    std::size_t commas_ = 0;
    bool calls_ = false;
    bool pointers_ = false;
    bool opaque_ = false;
    bool unresolved_ = false;
    bool truncated_ = false;
    std::optional<std::string> call_refusal_;
};

} // namespace cppl::clangbridge::detail::effects
