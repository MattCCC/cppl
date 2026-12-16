#pragma once

#include "aggregate_values.hpp"
#include "closures.hpp"
#include "constructors.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "effect_events.hpp"
#include "places.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "sum_types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <limits>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

// The lowering of a verified body (SPEC.md 12.8): what remains to be executed
// after the statement being lowered, and the state the lowering threads through
// the body. Each member function is documented where it is defined.
namespace cppl::clangbridge::detail {

// What remains to be executed after the statement being lowered: the rest of
// its block, and whatever follows the blocks enclosing it. A branch lowers this
// continuation once per arm, under the versions that arm established, which is
// what makes a local's value path-sensitive without any merge rule.
struct LoopFrame;

struct LoopHeader;

struct SwitchHeader;

struct SwitchFrame;

struct IfHeader;

struct LoopDecision;

struct InlineFrame;

// A range-based `for` being lowered: what the loop machinery advances in place
// of a written condition and increment (SPEC.md LOOP-004, STMT-005).
//
// C++ iterates the range from its beginning to its end, both taken once before
// the first iteration ([stmt.ranged]). Over a range this implementation models
// -- a vector, a string or a span this body names, or an array local -- that is
// one element per position from 0 to the length, in order, so the iteration is
// lowered as a position this body names nowhere: 0 before the loop, below the
// length at every head that runs an iteration, one more at each iteration's end.
struct RangeIteration {
    CXCursor statement = clang_getNullCursor();
    CXCursor variable = clang_getNullCursor(); // the loop variable's declaration
    std::string range;                         // how the range is written, for diagnostics
    std::size_t position = 0;                  // the hidden position's entry in the locals
    Type position_type;
    // A vector, a string or a span, whose elements a region names; otherwise an
    // array, whose element at the position is the place `path` leads to in the
    // object `array` declares, its steps before the last that select at a term
    // selecting at `terms`.
    bool sequence = false;
    ElementRegion region;
    CXCursor array = clang_getNullCursor();
    std::vector<PlaceStep> path;
    std::vector<Expr> terms;
    std::int64_t extent = 0;
    // The loop variable is declared as a local is, from the element the hidden
    // variable walking the array is at: where the element is a record or an
    // array, or storage a pointer designates (range_elements.cpp).
    bool declared = false;
    Type element;       // with the refinements the element type names
    Type variable_type; // the loop variable's, or its referent's, with its refinements
    bool reference = false;
    bool writable = false; // a reference to non-const
    // The sequence roots whose storage generation the iteration stands on: the
    // container the elements belong to, and a span ranged over.
    std::vector<std::size_t> watched;
};

struct Continuation {
    const Continuation* outer = nullptr;
    const std::vector<CXCursor>* statements = nullptr;
    std::size_t index = 0;

    // In place of statements: the end of one iteration of a loop, before or
    // after its increment, or a `for` loop whose initialization is done.
    const LoopFrame* iteration = nullptr;
    bool after_increment = false;
    const LoopHeader* header = nullptr;

    // In place of statements: a `switch` whose condition variable is declared
    // and which now dispatches, or the end of a switch's body, which goes on
    // with what follows the switch, outside it.
    const SwitchHeader* dispatch = nullptr;
    const SwitchFrame* left = nullptr;

    // In place of statements: an `if` whose init-statement and condition
    // variable have run, which now decides between its branches.
    const IfHeader* branch = nullptr;

    // In place of statements: a loop's head whose condition variable is
    // declared, which now decides whether an iteration runs.
    const LoopDecision* decision = nullptr;

    // With `statements`, the body of a switch: the positions a `case` or
    // `default` label leads into, which a jump reaches whatever stands before
    // them.
    const std::vector<std::size_t>* labels = nullptr;

    // In place of statements: the end of a lambda's body lowered where a call
    // of it stands, from which the caller resumes.
    InlineFrame* inlined = nullptr;

    // Where the function ends after a handler of a constructor's or a
    // destructor's function-try-block: the statements of that handler, whose
    // end throws the exception it caught again (function_try.hpp).
    const std::vector<CXCursor>* rethrows = nullptr;
};

// A lambda's body being lowered where a call of it stands (SPEC.md EXPR-029,
// F.13): what follows the call in the caller, which the lambda's return
// resumes with the value it returns, and the caller's own state that the
// body's lowering sets aside while it runs (closure_lowering.cpp).
struct InlineFrame {
    CXCursor call = clang_getNullCursor();
    CXCursor lambda = clang_getNullCursor();
    CXCursor call_operator = clang_getNullCursor();
    Type result;      // what the call operator returns, with its refinements
    Type caller_type; // the result type of what the call stands in
    const std::function<std::optional<Expr>(const Locals&, Expr)>* resume = nullptr;
    // The lambda's copies, which the names of the variables they copy mean
    // while its body runs, and whether they mean them where the lowering
    // stands; and the lambdas whose bodies are being lowered around this one
    // that it is not written in, whose copies its names do not mean.
    std::vector<CapturedCopy> copies;
    bool in_view = false;
    std::vector<InlineFrame*> set_aside;
    // The arms chosen on the other side: the caller's while the body runs,
    // the body's while the caller resumes.
    std::vector<ChosenArm> arms;
    // The entries, the loops and the switches the call stands in: those past
    // them are the body's own, which the caller resumes outside of.
    std::size_t locals_outside = 0;
    std::size_t loops_outside = 0;
    std::size_t switches_outside = 0;
};

// A loop about to be entered.
struct LoopHeader {
    CXCursor statement = clang_getNullCursor();
    CXCursor condition = clang_getNullCursor(); // null for a `for` without one
    CXCursor body = clang_getNullCursor();
    std::optional<CXCursor> increment;
    const Continuation* exit = nullptr; // what follows the loop
    // A `do` loop: the body runs first, and the condition decides at the end
    // of each iteration whether another begins (SPEC.md LOOP-003).
    bool condition_last = false;
    // A range-based `for`, iterated in place of a condition and an increment.
    const RangeIteration* range = nullptr;
    // The variable a `while` or `for` condition declares, declared anew at each
    // iteration's head, before the condition tests it (C++ [stmt.while]).
    CXCursor variable = clang_getNullCursor();
};

// What a loop's head decides once its condition variable is declared: the
// condition, an iteration from that state, and what follows the loop.
struct LoopDecision {
    CXCursor condition = clang_getNullCursor();
    const std::function<std::optional<Expr>(const Locals&)>* iterate = nullptr;
    const std::function<std::optional<Expr>(const Locals&)>* leave = nullptr;
};

// A loop whose body is being lowered.
struct LoopFrame {
    std::uint32_t id = 0;
    CXCursor statement = clang_getNullCursor();
    Locals head;                      // the locals at the head, each carried one at its head version
    std::vector<std::size_t> carried; // positions in `head` that the loop writes
    std::optional<CXCursor> increment;
    const Continuation* exit = nullptr;
    std::size_t frames_outside = 0; // the enclosing loops, for a `break` into what follows
    CXCursor condition = clang_getNullCursor();
    bool condition_last = false;
    const RangeIteration* range = nullptr;
};

// A `switch` about to dispatch on its condition (C++ [stmt.switch]).
struct SwitchHeader {
    CXCursor statement = clang_getNullCursor();
    CXCursor condition = clang_getNullCursor();
    CXCursor body = clang_getNullCursor();
    const Continuation* exit = nullptr; // what follows the switch
};

// An `if` about to decide between its branches (C++ [stmt.if]).
struct IfHeader {
    CXCursor statement = clang_getNullCursor();
    std::vector<CXCursor> parts; // the condition, the branch it selects, and the other branch if written
    const Continuation* exit = nullptr;
    bool constant = false; // `if constexpr`
};

// A switch whose body is being lowered: where a `break` belonging to it goes.
// A `break` belongs to the innermost loop or switch enclosing it, and a switch
// is innermost when no loop was entered after it.
struct SwitchFrame {
    const Continuation* exit = nullptr;
    std::size_t loops_outside = 0;    // the loops enclosing the switch
    std::size_t switches_outside = 0; // the switches enclosing it
};

// A memory capability the contract of the body being lowered states, resolved
// to the parameter whose pointee it describes (SPEC.md 12.10).
//
// This is what makes a dereference legal inside the body. It is not evidence
// the body produces: the caller owes it at the call, and here it is a
// hypothesis with a stated origin.
struct StatedCapability {
    std::uint32_t parameter = 0;
    Capability::Kind kind = Capability::Kind::Readable;

    // The element count of the sized form, `readable(p, n)`, as the term the
    // contract stated. Empty for the one-object abbreviation `readable(p)`.
    //
    // The term is kept rather than a flag: a subscript through this capability
    // owes `index < n`, and `n` is a value no literal is available for
    // (SPEC.md 12.10, VERIFIED-038).
    std::vector<Expr> extent;

    // Held only on a route where the pointer was tested not null (SPEC.md
    // VERIFIED-046).
    bool nullable = false;
    std::string spelling;
};

// Whether an initializer element names what it initializes, `.m = v` or `[i] =
// v` (value_initialization.cpp).
[[nodiscard]] bool designated_element(CXCursor element);

// Whether `initializer` value-initializes an object of a class declaring no
// constructor by the one C++ declares for it, `T x = T()`, or `T x{}` where the
// class is no aggregate (value_initialization.cpp).
[[nodiscard]] bool implicitly_value_initializes(CXCursor initializer);

// Whether `type` states a refinement over an object rather than over one scalar
// (refined_objects.cpp).
[[nodiscard]] bool refines_an_object(const Type& type, unsigned depth = 0);
[[nodiscard]] std::expected<Type, std::string> receiver_object(CXCursor record,
                                                               const std::vector<Selection::Refinement>* known);
[[nodiscard]] std::expected<std::vector<Expr>, std::string> receiver_premises(
    const Receiver& receiver, const std::vector<Selection::Refinement>* known, CXCursor at);

struct BoundObject;

// Lowers a resolved function body into the value it returns.
//
// Statements are taken in program order, threading the logical version of each
// local. A declaration or an assignment binds the next version and the rest of
// the body is lowered under it; a read of a local denotes the version current
// where the read stands. Nothing here rewrites the program: the versions are a
// model of the body Clang resolved (SPEC.md 12.8).
struct BodyLowering {
    // The body's signature, and the parameters Clang resolved for it, which are
    // its written parameters. A member function's implicit object is not among
    // them: its leaves are tracked as storage rooted in its class (SPEC.md
    // CLASS-008).
    const Signature& signature;
    const std::vector<CXCursor>& parameters;
    Type result_type;
    CXCursor function = clang_getNullCursor(); // the declaration whose body this is
    // The projector's generated prefix, which every declaration it puts in a
    // body carries: loop clauses, contradiction blocks, instantiation markers.
    std::string invariant_prefix;
    const std::vector<Selection::Refinement>* refinements = nullptr;
    // Each local, parameter and implicit object, and each object a pointer
    // parameter designates that the body writes a part of, whose type, or a
    // member's at some depth, states a refinement over a whole object rather
    // than over one scalar, with that type and its refinements, and the
    // statement being lowered, where what it wrote owes them
    // (refined_objects.cpp, refined_pointees.cpp).
    struct RefinedObject {
        CXCursor declaration = clang_getNullCursor();
        Type type;
        bool pointee = false; // what the pointer `declaration` designates
    };
    std::vector<RefinedObject> refined_objects;
    CXCursor current_statement = clang_getNullCursor();
    // Which callees may write through a `const` access path they are handed,
    // through an unsafe block (TRUST.md TCB-UNSAFE-004).
    UnsafeEffects* unsafe_effects = nullptr;
    std::uint32_t next_version = 0;
    std::uint32_t next_loop = 0;
    std::vector<const LoopFrame*> frames;
    std::vector<const SwitchFrame*> switch_frames;
    std::vector<std::string> consumed_invariants;
    std::vector<std::string> consumed_contradictions;
    std::vector<Function::SplitSubject> consumed_splits;
    std::vector<std::string> consumed_unsafe;

    // Where the path being lowered passed through an unsafe block, if it has.
    // From there on the path holds none of the capabilities its contract stated:
    // the block may have ended a lifetime, released storage or moved a pointer's
    // target, and nothing checked that it did not (SPEC.md UNSAFE-003,
    // ARCHITECTURE.md ARCH-UNSAFE-002). A loop that holds an unsafe block is
    // such a point for its every iteration and for what follows it.
    std::optional<source::SourceLocation> revoked_by;
    // The pointer parameters, by callable position, that the route being
    // lowered tested not null. None can be reassigned in a verified body.
    std::vector<std::uint32_t> tested_not_null;
    std::string rejection;
    bool executable_state = true;
    source::SourceLocation completion_location = {};

    // Locals whose address is taken somewhere in this body, by Clang's
    // resolution of `&x`. A local not in this set cannot be the pointee of any
    // pointer, so a write through a pointer cannot reach it. Escape is
    // permanent and computed for the whole body, never per program point: a
    // pointer formed on one path may be written through on another.
    std::unordered_set<unsigned> escaped;

    // Locals some unmodeled write could reach, which is a stricter question
    // than `escaped` answers. See `unconfined_locals`.
    std::unordered_set<unsigned> unconfined;

    // The versions whose refinement validity is established (SPEC.md
    // REFINE-060, CLASS-010): the version a place entered the body with, which
    // the caller established, one a write established while being charged the
    // place's refinement, one a call left after the caller was charged it, and
    // one an aliasing write left in a place whose previous version was valid,
    // the write having been charged that place's refinement too. Any other
    // version -- left by an unsafe block, a loop head, a write this lowering
    // could not charge -- is absent, so its validity is never derived: a
    // normal return is charged the refinement of such a version, and of no
    // other (REFINE-061, REFINE-062). Absence is the default, so a version
    // established by a route not listed here fails closed.
    std::unordered_set<std::uint32_t> valid_versions;

    // Dereference places formed while lowering the statement in hand, awaiting
    // the binding that gives each one an entry value.
    //
    // A pointee is caller storage: this body did not write it, so its value is
    // opaque and inherits no fact, exactly as a havocked place does. Binding it
    // is what makes a read of it well formed, and the binding must wrap the
    // continuation, which only the statement lowering can do.
    // The entries themselves rather than indices into a `Locals`: each
    // statement form lowers over its own copy of the locals, so an index would
    // not survive back to where the binding is emitted.
    std::vector<Local> formed_derefs;
    std::vector<ChosenArm> chosen_arms; // the arm each route evaluates of a selection a statement computes

    // The value each leaf of a struct a call may have written takes afterwards,
    // by the leaf's post-call version: its member of the struct's post-state
    // value, which the callee's contract describes (TRUST.md TCB-AGGREGATE-001).
    // Such a leaf is reported changed the way any other place a call may have
    // written is, and `unknown` binds it to this value instead of leaving it
    // unknown. Versions are unique within a body, so a version names exactly
    // one such leaf.
    std::unordered_map<std::uint32_t, Expr> rebound_leaves;

    // The memory capabilities this body may rely on, by the parameter index of
    // the pointer each one names. These come from the contract's `expects`
    // clauses and from nothing else: a capability is established by a proven
    // obligation or a recorded trusted boundary, never because an access needed
    // it (AGENTS.md storage invariants, SPEC.md VERIFIED-043).
    const std::vector<StatedCapability>* capabilities = nullptr;

    // The loop invariants of the unit that state an implication, an
    // equivalence, or a conjunction or disjunction of them, with their forms
    // (bridge.hpp `Selection::invariant_forms`).
    const std::vector<Selection::InvariantForm>* invariant_forms = nullptr;

    // For a constructor's body, whether its construction initializes each
    // place of its object, by receiver leaf: each such place is owed assigned
    // where the constructor returns, and every other is handed back holding
    // the indeterminate value it entered with (SPEC.md CONTRACT-011,
    // DEFINEDBEHAVIOR-010).
    const std::vector<bool>* initialized_members = nullptr;

    // The reference parameters of a constructor whose objects share no storage
    // with the one it constructs (`designates_apart`).
    std::unordered_set<unsigned> apart_parameters;

    // The standard-library models this body's lowering used (RFC 0020 §10).
    std::set<source::RepresentationKind> library_models;

    // The storage an argument hands a callee without passing the container:
    // the root of the tracked container a span or a data pointer is over, or
    // the span parameter it passes on (RFC 0020 §7).
    struct HandedStorage {
        std::optional<std::size_t> root;
        std::optional<CXCursor> span_parameter;
        source::RepresentationKind family = source::RepresentationKind::None;
    };

    // This lowering as the lowering of whole struct values asks it
    // (aggregate_values.hpp): each operation is this lowering's own.
    struct StructHooks final : aggregates::Lowering {
        explicit StructHooks(BodyLowering& body) : lowering(body) {}
        std::uint32_t fresh_version() override {
            return lowering.next_version++;
        }
        void establish(std::uint32_t version) override {
            lowering.valid_versions.insert(version);
        }
        void rebind(std::uint32_t version, Expr value) override {
            lowering.rebound_leaves.emplace(version, std::move(value));
        }
        std::nullopt_t reject(std::string reason) override {
            return lowering.reject(std::move(reason));
        }
        std::optional<Expr> evaluate(CXCursor cursor, Locals& state, std::vector<std::size_t>& invalidated) override {
            return lowering.evaluate(cursor, state, invalidated);
        }
        bool materialize(CXCursor cursor, Locals& state) override {
            return lowering.materialize(cursor, state);
        }
        std::optional<std::size_t> written_local(CXCursor target, Locals& state) override {
            return lowering.written_local(target, state);
        }
        Expr bind(std::uint32_t version, Place place, Expr value, Expr body, CXCursor at, Type declared) override {
            return lowering.bind(version, std::move(place), std::move(value), std::move(body), at, std::move(declared));
        }
        Expr unknown(const Locals& state, std::size_t entry, Expr body, CXCursor at) override {
            return lowering.unknown(state, entry, std::move(body), at);
        }
        std::optional<Expr> write_then(std::size_t local, Expr value, CXCursor statement, const Locals& state,
                                       const aggregates::Rest& rest) override {
            return lowering.write_then(local, std::move(value), statement, state, rest);
        }
        std::optional<Expr> owing_objects(const Locals& state, CXCursor at, const aggregates::Rest& rest) override {
            return lowering.owing_objects(state, at, rest);
        }
        std::optional<std::string> type_leaves(const Type& type, const std::string& name,
                                               std::vector<aggregates::TypeLeaf>& leaves) override {
            std::vector<AggregateLeaf> found;
            std::optional<std::string> refusal = lowering.collect_type_leaves(type, name, {}, found);
            for (AggregateLeaf& leaf : found) {
                leaves.push_back(
                    aggregates::TypeLeaf{std::move(leaf.path), std::move(leaf.type), std::move(leaf.spelling)});
            }
            return refusal;
        }

      private:
        BodyLowering& lowering;
    };

    // A loop clause the projector declared at the head of the body: an
    // `invariant_` condition or a `measure_` expression (SPEC.md 24.1, 24.3).
    struct LoopMarker {
        CXCursor cursor = clang_getNullCursor();
        bool measure = false;
    };

    // A branch of the body: what the program does when the condition holds, and
    // what it does when it does not. Each is built on demand because condition
    // elaboration places it on more than one route, and every route needs its
    // own subtree rather than a shared one.
    using Branch = std::function<std::optional<Expr>(const Locals&)>;

    // One storage leaf of an aggregate's initialization: the path reaching it
    // from the object, the type it was declared with, and the initializer
    // element supplying its first value.
    struct AggregateLeaf {
        std::vector<PlaceStep> path;
        Type type;
        CXCursor initializer;
        std::string spelling;
        // Left out of its aggregate initializer, so C++ value-initializes it:
        // its first value is the zero of its type (C++ [dcl.init.aggr]).
        bool value_initialized = false;
        // Of an aggregate default-initialized, so it holds an indeterminate
        // value until a write assigns it (C++ [dcl.init], SPEC.md STORAGE-004).
        bool indeterminate = false;
        // The constant its default member initializer gives it, which C++ uses
        // in place of either of the above (C++ [class.base.init],
        // [dcl.init.aggr]).
        std::optional<std::int64_t> member_initializer;
        // Where `initializer` gives a member around this leaf whole, the steps
        // from that value to the leaf's own.
        std::vector<PlaceStep> selected = {};
        // The type that value has before it converts to the leaf's, where a pair
        // or a tuple is constructed from one of other components.
        std::optional<Type> through = std::nullopt;
        CXType written{CXType_Invalid, {nullptr, nullptr}}; // of a leaf held whole: its C++ type
    };

    // The lowering's own state: the capabilities it may rely on, the one write, a
    // version nothing describes, and the post-state a normal return hands back
    // (lowering.cpp).
    [[nodiscard]] bool confined_element(const Local& entry) const;
    Expr bind_formed_derefs(Expr body, CXCursor at);
    // Records that this statement owes `index < extent`; `owe_extent`, where
    // `stated` states an extent, of the first object when no index is given.
    void owe_bound(Expr index, Expr extent);
    void owe_extent(const StatedCapability& stated, std::optional<Expr> index = std::nullopt);
    [[nodiscard]] const StatedCapability* granted_capability(std::uint32_t parameter, Capability::Kind kind) const;
    [[nodiscard]] bool granted(std::uint32_t parameter, Capability::Kind kind) const;
    // The callable position of the pointer parameter `condition` compares with
    // `nullptr`, and whether its being true means the pointer is not null.
    [[nodiscard]] std::optional<std::pair<std::uint32_t, bool>> null_test(CXCursor condition) const;
    [[nodiscard]] std::string capability_refusal(const std::string& spelling, Capability::Kind required) const;
    bool has_post_state() const;
    Expr completed(Expr value, const Locals& locals, CXCursor at);
    Expr void_value(CXCursor at) const;
    Expr unknown(const Locals& state, std::size_t entry, Expr body, CXCursor at, bool confined = false);
    std::nullopt_t reject(std::string reason);
    Expr bind(std::uint32_t version, Place place, Expr value, Expr body, CXCursor at, Type declared = {});
    static Place anonymous_place(std::string spelling);

    // The places a statement forms: a dereference under its capability, an element
    // selected at a term, a container's element at its generation
    // (formed_places.cpp).
    std::optional<std::size_t> resolve_storage(CXCursor cursor, Locals& state, Capability::Kind required);
    Type declared_place_type(CXCursor declaration, const std::vector<PlaceStep>& prefix, const Locals& state) const;
    static Type walk_components(Type current, const std::vector<PlaceStep>& path);
    // The index values the subscripts of an access through a pointer select at,
    // one on the pointer itself first, and the extent each owes to lie below.
    struct PointeeBounds {
        std::vector<Expr> indices;
        std::vector<Expr> extents;
    };
    std::optional<PointeeBounds> pointee_bounds(const ResolvedAccess& access, const StatedCapability& stated,
                                                Capability::Kind required, const std::vector<Expr>& terms);
    std::optional<PointeeBounds> reach_pointee(const ResolvedAccess& access, Capability::Kind required,
                                               const std::vector<Expr>& terms);
    [[nodiscard]] std::uint64_t tracked_extent(const Locals& state, CXCursor declaration,
                                               const std::vector<PlaceStep>& path, std::size_t step) const;
    std::optional<std::size_t> resolve_symbolic_element(Locals& state, const ResolvedAccess& access);
    bool form_elements(CXCursor cursor, Locals& state, const ResolvedAccess& access);
    bool form_indices(const ResolvedAccess& access, Locals& state, unsigned depth);
    std::optional<std::size_t> symbolic_element_at(Locals& state, CXCursor declaration,
                                                   const std::vector<PlaceStep>& path, std::vector<Expr> terms);
    static std::optional<std::size_t> find_symbolic(const Locals& locals, CXCursor declaration,
                                                    const std::vector<PlaceStep>& path, const std::vector<Expr>& terms);
    std::optional<std::size_t> resolve_sequence_element(CXCursor cursor, Locals& state, Capability::Kind required);
    bool element_capability(const ElementRegion& region, Capability::Kind required);
    std::optional<std::size_t> sequence_element_at(Locals& state, const ElementRegion& region,
                                                   const std::vector<PlaceStep>& path, Expr index, Expr length,
                                                   std::string spelling);
    bool materialize(CXCursor cursor, Locals& state);
    bool materialize_indices(CXCursor target, Locals& state);
    [[nodiscard]] static bool is_sequence_subscript(CXCursor cursor);
    std::optional<bool> form_pointee_receiver(CXCursor call, Locals& state, unsigned depth);
    bool materialize_derefs(CXCursor cursor, Locals& state, unsigned depth = 0);
    bool form_places(CXCursor cursor, Locals& state);

    // Which places a write may reach (aliasing.cpp).
    [[nodiscard]] bool may_alias(const Local& target, const Local& other) const;
    [[nodiscard]] bool may_be_pointee(const Local& place) const;
    // What replacing a payload reads after it is gone (payload_lifetimes.cpp).
    [[nodiscard]] bool may_share(CXCursor first, CXCursor second, const Locals& locals) const;
    [[nodiscard]] std::optional<std::string> destroyed_operand(const SumCall& call, const Locals& locals) const;
    CallEffect new_generation(Local& root, std::string reason);
    std::vector<std::size_t> invalidate_aliases(std::size_t storage, Locals& state);
    std::vector<std::size_t> invalidate_pointee_aliases(Locals& state, const std::vector<std::size_t>& handed,
                                                        const std::vector<std::size_t>& invalidated);
    void mark_sequence_writes(CXCursor root, const Locals& locals, std::vector<bool>& written, unsigned depth = 0);

    // A call: the storage it hands its callee, and the versions it leaves
    // (calls.cpp).
    [[nodiscard]] std::optional<HandedStorage> handed_storage(CXCursor argument, const Locals& state) const;
    std::optional<std::string> view_arguments(CXCursor call, const std::vector<CXCursor>& formals, Locals& state,
                                              std::vector<std::size_t>& invalidated,
                                              std::vector<std::size_t>& written_roots, bool unsafe_callee);
    // What `lower` returns, with the places it formed bound around it: a bound or
    // a capability such a place owes is owed on the routes reaching it and nowhere
    // else.
    template <typename Lower> std::optional<Expr> forming(CXCursor at, Lower&& lower) {
        std::vector<Local> enclosing;
        enclosing.swap(formed_derefs);
        std::optional<Expr> result = std::forward<Lower>(lower)();
        if (result) {
            result = bind_formed_derefs(std::move(*result), at);
        }
        formed_derefs = std::move(enclosing);
        return result;
    }
    std::optional<Expr> evaluate(CXCursor cursor, Locals& state, std::vector<std::size_t>& invalidated);
    std::optional<Expr> lower_call(CXCursor statement, const Continuation& next, const Locals& locals, unsigned depth);

    // A modeled sequence's statements: a mutator, and a local's construction
    // (sequence_statements.cpp).
    std::optional<Expr> lower_sequence_statement(const SequenceCall& call, CXCursor statement, const Continuation& next,
                                                 const Locals& locals, unsigned depth);
    // A write of a std::optional, std::variant or std::expected (sum_types.cpp).
    std::optional<Expr> lower_sum_statement(const SumCall& call, CXCursor statement, const Continuation& next,
                                            const Locals& locals, unsigned depth);
    std::optional<Expr> lower_sum_swap(const SumCall& call, CXCursor statement, const Continuation& next,
                                       const Locals& locals, unsigned depth);
    [[nodiscard]] static std::optional<CXCursor> moved_operand(CXCursor cursor);
    [[nodiscard]] static std::optional<std::string> refinement_gap(const Local& target, const Local& source);
    [[nodiscard]] Expr read_root(const Locals& state, std::size_t root, CXCursor at) const;
    std::optional<Expr> lower_sequence_declaration(CXCursor declaration, const std::string& name, const Type& type,
                                                   const std::vector<CXCursor>& declared, std::size_t index,
                                                   const Continuation& next, const Locals& locals, unsigned depth);

    // Statements, conditions and `if` (control.cpp), and a returned, declared or
    // assigned selection (selections.cpp).
    std::optional<Expr> lower_statements(const Continuation& from, const Locals& locals, unsigned depth);
    std::optional<Expr> lower_statement(CXCursor statement, const Continuation& next, const Locals& locals,
                                        unsigned depth);
    std::optional<Expr> lower_statement_form(CXCursor statement, const Continuation& next, const Locals& locals,
                                             unsigned depth);
    std::optional<Expr> lower_returned(CXCursor value, CXCursor statement, const Locals& locals, unsigned depth);
    [[nodiscard]] std::optional<SelectedValue> selection_to_split(CXCursor statement) const;
    std::optional<Expr> lower_selected_statement(CXCursor statement, const SelectedValue& selected,
                                                 const Continuation& next, const Locals& locals, unsigned depth);
    std::optional<Expr> lower_for(CXCursor statement, const Continuation& next, const Locals& locals, unsigned depth);
    // `if_condition`: the condition is an `if` statement's, which may be,
    // whole or under `!`, a call that writes, evaluated as a step of its own.
    // `route_effects`: each leaf's side effects are lowered on its own route,
    // not before the whole condition (an `if` whose condition `splits_routes`).
    std::optional<Expr> lower_condition(CXCursor condition, const Branch& when_true, const Branch& when_false,
                                        const Locals& locals, unsigned depth, bool if_condition = false,
                                        bool route_effects = false);
    std::optional<Expr> lower_writing_leaf(CXCursor leaf, const Branch& when_true, const Branch& when_false,
                                           const Locals& locals);
    std::optional<Expr> lower_if(CXCursor statement, const Continuation& next, const Locals& locals, unsigned depth);
    std::optional<Expr> lower_branch(const IfHeader& header, const Locals& locals, unsigned depth);
    std::optional<Expr> lower_branch(CXCursor statement, const std::vector<CXCursor>& parts, const Continuation& next,
                                     const Locals& locals, unsigned depth);

    // A range-based `for` (range_for.cpp).
    std::optional<Expr> lower_range_for(CXCursor statement, const Continuation& next, const Locals& locals,
                                        unsigned depth);
    Expr range_length(const RangeIteration& range, const Locals& locals) const;
    Expr range_condition(const RangeIteration& range, const Locals& locals) const;
    Expr range_measure(const RangeIteration& range, const Locals& locals) const;
    void mark_range_writes(const RangeIteration& range, const Locals& locals, std::vector<bool>& written) const;
    std::optional<Expr> lower_range_iteration(const RangeIteration& range, const Continuation& body, const Locals& head,
                                              unsigned depth);
    std::optional<Expr> initialize_range_variable(const RangeIteration& range, const Continuation& body,
                                                  const Locals& head, unsigned depth);
    // Arrays, and the elements of one that are objects (range_elements.cpp).
    bool iterate_array(CXCursor named, const Locals& locals, RangeIteration& range);
    std::optional<Expr> declare_range_variable(const RangeIteration& range, const Continuation& body,
                                               const Locals& head, unsigned depth);
    std::optional<Expr> advance_range(const LoopFrame& frame, const Locals& locals, unsigned depth);

    // An unsafe block on the path (unsafe.cpp).
    [[nodiscard]] std::vector<std::size_t> unsafe_reach(const Locals& locals) const;
    std::optional<Expr> lower_unsafe(CXCursor block, CXCursor marker, const Continuation& next, const Locals& locals,
                                     unsigned depth);

    // `throw` on the path (exceptions.cpp).
    std::optional<Expr> lower_throw(CXCursor thrown, const Continuation& next, const Locals& locals, unsigned depth);

    // A claim that a path cannot occur, and a case split on it (path_markers.cpp).
    [[nodiscard]] std::optional<std::string> contradiction_marker(CXCursor statement) const;
    std::optional<Expr> lower_contradiction(const std::string& marker, const std::vector<CXCursor>& statements,
                                            std::size_t index, const Locals& locals);
    [[nodiscard]] static std::optional<CXCursor> declared_as(CXCursor statement, std::string_view name);
    [[nodiscard]] std::optional<std::string> split_marker(const std::vector<CXCursor>& statements,
                                                          std::size_t index) const;
    std::optional<Expr> lower_split(const std::string& marker, const Continuation& from, const Locals& locals,
                                    unsigned depth);
    // How a split reads its subject: as it is, or, for a value the body
    // assembles from the leaves it tracks, through a version bound to that
    // value where the split stands.
    struct ReadSubject {
        Expr read;
        std::optional<std::uint32_t> version;
        Expr assembled;
    };
    ReadSubject read_subject(Expr value);
    Expr split_value(CaseSplit split, CXCursor at, ReadSubject subject);

    // Loops (loops.cpp).
    [[nodiscard]] bool is_instantiation_marker(CXCursor statement) const;
    [[nodiscard]] std::optional<LoopMarker> invariant_marker(CXCursor statement) const;
    std::optional<Expr> lower_loop(const LoopHeader& header, const Locals& locals, unsigned depth);
    std::optional<Expr> end_iteration(const LoopFrame& frame, bool after_increment, const Locals& locals,
                                      unsigned depth);
    std::optional<Expr> lower_break(CXCursor statement, const Locals& locals, unsigned depth);
    std::optional<Expr> lower_goto(CXCursor statement, const Continuation& next, const Locals& locals, unsigned depth);
    void leave_switches_inside(const LoopFrame& frame);

    // `switch` (switches.cpp).
    std::optional<Expr> lower_switch(CXCursor statement, const Continuation& next, const Locals& locals,
                                     unsigned depth);
    std::optional<Expr> case_value(CXCursor value, const Type& type);
    std::optional<Expr> lower_switch_dispatch(const SwitchHeader& header, const Locals& locals, unsigned depth);
    std::optional<Expr> dispatch_switch(const SwitchHeader& header, const Locals& locals, unsigned depth,
                                        const Continuation& decided);
    std::optional<Expr> leave_switch(const SwitchFrame& frame, const Locals& locals, unsigned depth);

    // Local declarations, aggregate ones included (declarations.cpp).
    std::optional<std::string> collect_leaves(const Type& type, CXCursor initializer, const std::string& written,
                                              const std::vector<PlaceStep>& prefix, std::vector<AggregateLeaf>& leaves,
                                              CXType object = CXType{CXType_Invalid, {nullptr, nullptr}});
    // Those of a pair or a tuple, and of one made from another (product_types.cpp).
    std::optional<std::string> product_leaves(const Type& type, CXType object, CXCursor initializer,
                                              const std::string& written, const std::vector<PlaceStep>& prefix,
                                              std::vector<AggregateLeaf>& leaves);
    std::optional<std::string> converted_leaves(const Type& type, CXCursor source, const std::string& written,
                                                const std::vector<PlaceStep>& prefix,
                                                std::vector<AggregateLeaf>& leaves);
    std::optional<std::string> collect_type_leaves(const Type& type, const std::string& written,
                                                   const std::vector<PlaceStep>& prefix,
                                                   std::vector<AggregateLeaf>& leaves);
    // The members an aggregate initializer gives, by position or by name, and
    // those it leaves out, which C++ value-initializes (value_initialization.cpp),
    // and the first value of a leaf.
    std::optional<std::string> untracked_aggregate(const Type& type, const std::string& written,
                                                   const std::vector<PlaceStep>& prefix);
    std::optional<std::string> positional_leaves(const Type& type, CXType object, const std::vector<CXCursor>& elements,
                                                 std::size_t& next, std::size_t from, const std::string& written,
                                                 const std::vector<PlaceStep>& prefix,
                                                 std::vector<AggregateLeaf>& leaves);
    // A member of class type given whole: the value that gives it, an object of
    // its type this body names or one a step already made, and its leaves, each
    // the value's own (value_initialization.cpp).
    [[nodiscard]] std::optional<CXCursor> given_whole(const Type& type, CXCursor initializer) const;
    [[nodiscard]] std::optional<CXCursor> whole_source(const Type& type, CXCursor initializer,
                                                       unsigned depth = 0) const;
    std::optional<std::string> whole_leaves(const Type& type, CXCursor source, const std::string& written,
                                            const std::vector<PlaceStep>& prefix, std::vector<AggregateLeaf>& leaves);
    std::optional<std::string> designated_leaves(CXCursor list, const Type& type, const std::string& written,
                                                 const std::vector<PlaceStep>& prefix,
                                                 std::vector<AggregateLeaf>& leaves);
    std::optional<std::string> default_initialized(CXType declared, const Type& type, const std::string& written,
                                                   std::vector<AggregateLeaf>& leaves);
    std::optional<std::string> value_initialized(CXType declared, const Type& type, const std::string& written,
                                                 std::vector<AggregateLeaf>& leaves);
    std::optional<std::string> left_out(CXType aggregate, const Type& type, const std::string& written,
                                        const std::vector<PlaceStep>& prefix, std::size_t from, bool indeterminate,
                                        const std::string& refused, std::vector<AggregateLeaf>& leaves,
                                        std::size_t until = std::numeric_limits<std::size_t>::max());
    std::optional<Expr> initial_value(const AggregateLeaf& leaf, Locals& state, std::vector<std::size_t>& invalidated,
                                      CXCursor at);
    // A braced list of a record or an array as the value it forms: each member
    // bound at its declared type, in order, then `rest` of the value assembled
    // from them (braced_values.cpp).
    std::optional<Expr> lower_braced(CXCursor list, const std::string& written, const Locals& locals, CXCursor at,
                                     const std::function<std::optional<Expr>(Expr, const Locals&)>& rest,
                                     DestructorModel destructors = DestructorModel::Refused);
    std::optional<Expr> lower_aggregate(CXCursor declaration, const std::string& name, const Type& type,
                                        const std::vector<CXCursor>& declared, std::size_t index,
                                        const Continuation& next, const Locals& locals, unsigned depth);
    // `given` is what initializes an object whose declaration does not say so:
    // the argument of a parameter passed by value.
    std::optional<Expr> lower_object(CXCursor declaration, const std::string& name, const Type& type,
                                     const Locals& locals, const Branch& rest, unsigned depth,
                                     std::optional<CXCursor> given = std::nullopt);
    // A reference local of class or array type: another name for the object it
    // is bound to, or an object of its own where that is a temporary.
    std::optional<Expr> lower_object_reference(CXCursor declaration, const std::string& name, const Type& type,
                                               const Locals& locals, const Branch& rest, unsigned depth);
    // References bound to storage a value selects (selected_references.cpp).
    std::optional<Expr> lower_selected_reference(CXCursor declaration, const std::string& name,
                                                 const BoundObject& bound, const Locals& locals, const Branch& rest);
    bool form_referent(CXCursor named, bool constant, Locals& state);
    [[nodiscard]] std::optional<std::string> unreadable_referent(const Local& entry) const;
    void revoke_references(Locals& state) const;

    // Objects whose type states a refinement over the whole (refined_objects.cpp):
    // each one a write left at a version its refinement was not owed of owes it
    // there, of the value it then holds (SPEC.md REFINEOBL-002, Annex I.6).
    struct ObjectLevel {
        CXCursor declaration = clang_getNullCursor();
        std::vector<PlaceStep> path;
        Type type;
        std::vector<Expr> terms; // what the steps of `path` that select at a term select at
        // For an object a pointer designates, the pointer and its version.
        std::optional<std::pair<std::size_t, std::uint32_t>> pointee = std::nullopt;
    };
    void register_refined_object(CXCursor declaration, Type type);
    [[nodiscard]] std::expected<std::vector<ObjectLevel>, std::string> unowed_objects(const Locals& locals) const;
    // An element selected at a term: the outermost object its type refines that
    // a path leads into past its last such step, and the places it is tracked as.
    struct RefinedElement {
        std::vector<PlaceStep> prefix;
        Type type;
        std::vector<std::vector<PlaceStep>> leaves;
    };
    [[nodiscard]] std::optional<RefinedElement> refined_element(CXCursor declaration,
                                                                const std::vector<PlaceStep>& path) const;
    void hold_refinement(const RefinedElement& element, Local whole, const Locals& state,
                         const std::vector<Local>& leaves);
    // The value of each such element whose refinement is known to hold, by the
    // version the first of its places was formed at.
    std::unordered_map<std::uint32_t, Local> held_elements;
    void settle_reached(const std::vector<const Local*>& writers, Local& reached, std::uint32_t before) const;
    [[nodiscard]] std::expected<std::vector<Refinement>, std::string> selected_refinements(
        const ResolvedAccess& access) const;
    // Such an object a pointer parameter designates (refined_pointees.cpp).
    [[nodiscard]] std::expected<std::optional<Type>, std::string> refined_pointee(CXCursor pointer) const;
    bool register_refined_pointee(CXCursor pointer);
    bool form_refined_pointee(const ResolvedAccess& access, const std::vector<Expr>& terms, std::size_t root,
                              std::uint32_t version, const std::vector<Expr>& indices, Locals& state);
    [[nodiscard]] static Expr pointee_at(const Locals& locals, const ObjectLevel& level, CXCursor at);
    std::optional<Expr> owing_objects(const Locals& locals, CXCursor at, const Branch& rest);
    std::optional<Expr> owing_in_turn(const Locals& before, const Locals& after, CXCursor at, const Branch& rest);
    std::optional<Expr> lower_declaration(const std::vector<CXCursor>& declared, std::size_t index,
                                          const Continuation& next, const Locals& locals, unsigned depth);

    // Structured bindings (decompositions.cpp).
    std::optional<Expr> lower_decomposition(const std::vector<CXCursor>& declared, std::size_t index,
                                            const Continuation& next, const Locals& locals, unsigned depth);
    std::optional<Expr> lower_bindings(const std::vector<CXCursor>& bindings, std::size_t position, CXCursor root,
                                       const std::vector<PlaceStep>& prefix, const std::vector<PlaceStep>& steps,
                                       const Locals& locals, const Branch& rest);
    std::optional<Expr> lower_array_copy(CXCursor declaration, const std::string& name, CXCursor source,
                                         const Locals& locals, const Branch& rest);
    std::optional<Expr> lower_unassigned(CXCursor declaration, const std::string& name, const Type& type,
                                         const Locals& locals, const Branch& rest);
    // A function-local `thread_local` variable (thread_locals.cpp).
    std::optional<Expr> lower_thread_local(CXCursor declaration, const std::string& name,
                                           const std::vector<CXCursor>& declared, std::size_t index,
                                           const Continuation& next, const Locals& locals, unsigned depth);

    // Constructors (constructions.cpp): what a constructor's definition
    // initializes before its body, in the order C++ runs it, and which places
    // of its object its construction initializes; that initialization lowered;
    // and a local a constructor call initializes, which the call's summary
    // gives its value (SPEC.md CONTRACT-011, CLASS-004).
    std::expected<ConstructionPlan, std::string> plan_construction(CXCursor definition, const Receiver& receiver,
                                                                   unsigned delegation_depth = 0);
    std::optional<Expr> lower_subobject_construction(const ConstructionStep& step, const Locals& locals,
                                                     const Branch& rest);
    std::optional<Expr> lower_whole_member(const ConstructionStep& member, const Locals& locals, const Branch& rest);
    [[nodiscard]] std::optional<std::string> default_initialized_member(const ConstructionPlan& plan,
                                                                        const Locals& locals) const;
    std::optional<Expr> lower_construction(const ConstructionPlan& plan, std::size_t step, const Continuation& body,
                                           const Locals& locals);
    std::optional<Expr> lower_construction_step(const ConstructionPlan& plan, std::size_t step,
                                                const Continuation& body, const Locals& locals);
    std::optional<Expr> lower_initialization(const ConstructionPlan& plan, std::size_t step, const Locals& locals,
                                             const Branch& rest);
    std::optional<Expr> lower_initial_value(const ConstructionPlan& plan, std::size_t step, const Locals& locals,
                                            const Branch& rest);
    // The side effects inside what a step evaluates, then `finish`, which reads
    // what each yielded (initializer_effects.cpp).
    std::optional<Expr> lower_initializer_effects(const ConstructionStep& step, const Locals& locals,
                                                  const Branch& finish);
    std::optional<Expr> lower_constructed(CXCursor declaration, const std::string& name, CXCursor construction,
                                          const Locals& locals, const Branch& rest, unsigned depth);
    std::optional<Expr> lower_temporary(CXCursor construction, const Locals& locals, unsigned depth,
                                        const std::function<std::optional<Expr>(const Locals&, Expr)>& rest);

    // Destructors (destructions.cpp): a local whose verified destructor runs
    // where its lifetime ends, at the end of the block declaring it and at
    // each jump out of that block, the latest declared first, after a
    // returned value is computed (SPEC.md CLASS-005, CONTRACT-012, STMT-008).
    struct DestructionStep {
        CXCursor destructor = clang_getNullCursor();
        // Each leaf in the callee's receiver, mapped into the complete
        // object's storage. No positional correspondence is assumed.
        std::vector<ReceiverLeaf> embedded;
        // Where the plan destroys the bases and members of a class: the
        // specifier or the field declaring the direct one this is or is part
        // of, and the path of the member or element whose destructor runs.
        CXCursor declared = clang_getNullCursor();
        std::vector<PlaceStep> object;
    };
    struct Destruction {
        CXCursor declaration = clang_getNullCursor();
        std::vector<DestructionStep> steps;
        const std::vector<CXCursor>* scope = nullptr; // the statement list that declares it
        std::string name;
    };
    std::vector<Destruction> destructions;
    std::vector<Function::ExposedCall> exposed_calls;
    // A parameter passed by value whose destruction runs a destructor of the
    // program's, alive until the function ends (passed_objects.cpp).
    std::optional<std::string> schedule_parameter(CXCursor parameter, const Type& type, const std::string& name,
                                                  const std::vector<CXCursor>& body);
    [[nodiscard]] bool scheduled(CXCursor declaration) const;
    [[nodiscard]] static std::optional<std::string> untracked_receiver(CXType written, const Type& type,
                                                                       const std::vector<DestructionStep>& steps);
    [[nodiscard]] std::vector<Function::ExposedCall> argument_sites(CXCursor definition) const;
    [[nodiscard]] bool needs_destruction_plan(CXType declared) const;
    [[nodiscard]] std::expected<std::vector<DestructionStep>, std::string> destruction_plan(
        CXType declared, bool include_self = true) const;
    std::optional<std::string> schedule_destruction(CXCursor declaration, std::vector<DestructionStep> steps,
                                                    const std::string& name, const Continuation& next);
    std::optional<Expr> run_destruction(const std::vector<DestructionStep>& steps, std::size_t index, CXCursor root,
                                        const Locals& locals, CXCursor at, const Branch& then);
    std::optional<Expr> finish_return(Expr value, const Locals& locals, CXCursor at);
    // What C++ destroys of the object a constructor constructs where an
    // exception leaves the construction (construction_unwinding.cpp): the
    // bases, members and elements constructed so far or, where it delegated
    // and its target returned, the whole object ([except.ctor], SPEC.md
    // CLASS-004, CLASS-020); or why that destruction is not modeled. From a
    // destructor whose handlers may catch the exception, the bases and members
    // it has yet to destroy. Empty for any other function.
    struct Unwinding {
        std::vector<DestructionStep> subobjects;
        std::optional<std::string> refusal;
        bool ended = false; // an exception has destroyed the object already
    };
    Unwinding unwinding;      // from where lowering stands
    Unwinding body_unwinding; // from the body, every initialization done
    void plan_unwinding(bool whole);
    [[nodiscard]] Unwinding unwinding_at(const ConstructionPlan& plan, std::size_t step) const;
    [[nodiscard]] bool unwinds_object() const;
    std::optional<Expr> unwind_object(const Locals& locals, CXCursor at, const Branch& then);
    void expose_initializer(const ConstructionStep& step, const Continuation& body, const Locals& locals);
    [[nodiscard]] std::vector<Function::ExposedCall> initializer_sites(const ConstructionStep& step) const;
    [[nodiscard]] std::vector<Function::ExposedCall> unwritten_sites(const ConstructionPlan& plan) const;
    [[nodiscard]] std::vector<Function::ExposedCall> terminating_initializers(const ConstructionPlan& plan) const;
    [[nodiscard]] std::optional<std::string> alive_destroyed(const Locals& locals) const;
    void expose_calls(CXCursor statement, const Continuation& next, const Locals& locals);
    static constexpr std::string_view kThrowSite = "a 'throw'";
    void throwing_sites(CXCursor root, bool throws, bool closed, std::vector<Function::ExposedCall>& sites,
                        unsigned depth) const;
    CXChildVisitResult throwing_at(CXCursor cursor, bool throws, bool closed, std::vector<Function::ExposedCall>& sites,
                                   unsigned depth) const;
    [[nodiscard]] std::vector<Function::ExposedCall> unsafe_throwing(const std::vector<CXCursor>& blocks,
                                                                     bool leaving) const;
    [[nodiscard]] std::vector<Function::ExposedCall> body_throwing_sites(CXCursor root) const;
    [[nodiscard]] std::vector<Function::ExposedCall> terminating_sites(CXCursor root) const;
    std::optional<Expr> leave_scopes(const Continuation* to, const Locals& locals, CXCursor at, const Branch& then);
    std::optional<Expr> destroy_each(const std::vector<Destruction>& leaving, std::size_t index, const Locals& locals,
                                     CXCursor at, const Branch& then);
    std::optional<Expr> returning(Expr value, const Locals& locals, CXCursor at);

    // Unwinding (unwinding.cpp): a statement that may end by an exception
    // while a local whose destructor this body runs is alive, or inside a
    // `try` block, has a second continuation, the exception leaving it
    // (SPEC.md Annex K.2, K.3). A watch
    // records which entries the statement writes on its way to `next`; it is
    // paused while what follows the statement is lowered.
    struct Watch {
        const Continuation* next = nullptr;
        std::vector<std::uint32_t> before; // each entry's version where the statement begins
        std::vector<bool> written;
        bool active = true;
        bool observed = false;
        bool lost = false; // a state with fewer entries was seen
        // The first unsafe block the statement runs: its marker, and where it stands.
        std::optional<std::pair<std::string, source::SourceLocation>> unsafe = std::nullopt;
    };
    struct Paused {
        std::vector<Watch*> held;
        Paused() = default;
        Paused(const Paused&) = delete;
        Paused& operator=(const Paused&) = delete;
        ~Paused();
    };
    std::vector<Watch*> watches;
    std::vector<ThrowingSite> covered_sites;
    CXCursor excepting_declarator = clang_getNullCursor(); // whose normal continuation is being lowered
    void observe(const Continuation* reached, const Locals& state, Paused& paused);
    [[nodiscard]] std::vector<Function::ExposedCall> statement_throwing_sites(CXCursor statement) const;
    [[nodiscard]] std::vector<Function::ExposedCall> declarator_throwing_sites(CXCursor declaration) const;
    std::optional<Expr> lower_excepting(CXCursor at, const Continuation& next, const Locals& locals,
                                        const std::vector<Function::ExposedCall>& sites, unsigned depth,
                                        const std::function<std::optional<Expr>()>& normal,
                                        const Continuation* completes = nullptr);
    // The condition of an `if` or a loop, with the exception it may end by.
    using Decide = std::function<std::optional<Expr>(const Branch&, const Branch&)>;
    std::optional<Expr> lower_deciding(CXCursor condition, const Continuation& next, const Locals& locals,
                                       unsigned depth, const Branch& when_true, const Branch& when_false,
                                       const Decide& decide);
    [[nodiscard]] std::vector<Function::ExposedCall> uncovered(std::vector<Function::ExposedCall> exposed) const;

    // Handlers (handlers.cpp): an exception thrown where a `try` block is
    // open goes to its handlers, each tried in turn, the first that catches
    // it entered with the locals the block declared destroyed; one none of
    // them catches leaves the `try` (SPEC.md Annex K.3). `type` is the
    // exception object's, where a `throw` states it, and `value` its value,
    // where the bridge models it; a handler being lowered is what a rethrow
    // `throw;` in it rethrows.
    struct Thrown {
        std::optional<CXType> type;
        std::vector<Expr> value;
        bool allocates = false; // `std::bad_alloc` may be thrown in its place (thrown_objects.hpp)
    };
    struct TryFrame {
        CXCursor statement = clang_getNullCursor();
        const std::vector<CXCursor>* block = nullptr; // the statements of the `try` block
        const Continuation* next = nullptr;           // what follows the `try` statement
        std::vector<CXCursor> handlers;
        std::size_t loops = 0; // the loops, switches and lambdas being lowered around it
        std::size_t switches = 0;
        std::size_t lambdas = 0;
        unsigned entered = 0; // the routes into its handlers lowered so far
        // The body of a constructor or a destructor: an exception destroys the
        // object before a handler is entered, and one that runs to its end
        // throws it again (function_try.hpp).
        bool whole_function = false;
    };
    struct Handling {
        const std::vector<CXCursor>* body = nullptr;
        const Thrown* thrown = nullptr;
        CXCursor handler = clang_getNullCursor();
    };
    std::vector<TryFrame*> tries;
    std::vector<Handling> handling;
    [[nodiscard]] TryFrame* catching(const Continuation* from) const;
    [[nodiscard]] const Thrown* rethrown(const Continuation* from) const;
    [[nodiscard]] bool excepting(const Continuation& next, const Locals& locals) const;
    std::optional<Expr> unwind(const Locals& locals, CXCursor at, const Continuation* from, const Thrown& thrown,
                               unsigned depth);
    // Opens `frame` for the `try` statement `statement`, whose block holds the
    // statements `block` and which `next` follows; or why it is not modeled.
    [[nodiscard]] std::optional<std::string> open_try(TryFrame& frame, CXCursor statement,
                                                      const std::vector<CXCursor>& block, const Continuation& next);
    std::optional<Expr> lower_try(CXCursor statement, const Continuation& next, const Locals& locals, unsigned depth);
    std::optional<Expr> end_handler(const Continuation& from, const Locals& locals, unsigned depth);
    std::optional<Expr> dispatch(TryFrame& frame, std::size_t index, const Locals& locals, CXCursor at,
                                 const Thrown& thrown, unsigned depth);
    std::optional<Expr> enter_handler(TryFrame& frame, std::size_t index, const Locals& locals, const Thrown& thrown,
                                      unsigned depth);
    [[nodiscard]] std::expected<std::optional<Type>, std::string> caught_parameter(CXCursor handler,
                                                                                   CXCursor parameter) const;

    // Lambdas (closure_lowering.cpp): a closure local and its copies, a call
    // whose lambda's body is lowered where it stands, and a return, which
    // leaves that body for its caller or returns from the function.
    std::vector<InlineFrame*> inlines;
    using Resume = std::function<std::optional<Expr>(const Locals&, Expr)>;
    std::optional<Expr> lower_closure(const std::vector<CXCursor>& declared, std::size_t index,
                                      const Continuation& next, const Locals& locals, unsigned depth);
    std::optional<Expr> lower_closure_call(CXCursor cursor, const Locals& locals, unsigned depth, const Resume& resume);
    std::optional<Expr> leave_closure(Expr value, const Locals& locals, CXCursor at);
    std::optional<Expr> give_back(Expr value, const Locals& locals, CXCursor at);
    [[nodiscard]] CXCursor returning_from() const;
    // The type of what every path of the function leads to, which is not the
    // type a lambda's body being lowered returns: a path through that body goes
    // on in the caller.
    [[nodiscard]] const Type& outcome_type() const;
    std::optional<std::string> make_copies(CXCursor lambda, const Captures& captures, Locals& declaring);
    std::optional<Expr> make_initialized(CXCursor lambda, const std::vector<CXCursor>& variables, std::size_t index,
                                         const Locals& locals, const Branch& rest, unsigned depth);
    std::optional<Expr> make_reference(CXCursor lambda, CXCursor variable, const Locals& locals, const Branch& rest,
                                       unsigned depth);
    std::optional<Expr> bind_arguments(const ClosureCall& call, unsigned position, const Locals& locals,
                                       const Branch& rest, unsigned depth);
    std::optional<Expr> bind_object(CXCursor parameter, CXCursor argument, const Type& type, const std::string& called,
                                    const Locals& locals, const Branch& rest, unsigned depth);

    // Ghost state (ghost.cpp).
    std::optional<Expr> lower_ghost(const Continuation& from, const Locals& locals, unsigned depth);
    std::optional<Expr> lower_ghost_declaration(const std::vector<CXCursor>& declared, std::size_t index,
                                                const Continuation& next, const Locals& locals, unsigned depth);
    std::optional<Expr> lower_ghost_variable(CXCursor declaration, const Locals& locals, const Branch& rest,
                                             unsigned depth);

    // Writes: the place a write targets, assignments and updates (writes.cpp).
    std::optional<std::optional<std::size_t>> read_reference(CXCursor argument, Locals& locals, CXCursor callee,
                                                             bool unsafe_callee);
    std::optional<std::size_t> written_local(CXCursor target, Locals& locals);
    std::optional<std::size_t> updated_local(CXCursor target, Locals& state);
    std::optional<Expr> write(std::size_t local, Expr value, CXCursor statement, const Continuation& next,
                              const Locals& locals, unsigned depth);
    std::optional<Expr> write_then(std::size_t local, Expr value, CXCursor statement, const Locals& locals,
                                   const std::function<std::optional<Expr>(const Locals&)>& rest);
    std::optional<Expr> lower_assignment(CXCursor statement, const Continuation& next, const Locals& locals,
                                         unsigned depth);
    std::optional<Expr> lower_update(CXCursor statement, const Continuation& next, const Locals& locals,
                                     unsigned depth);
    // What follows a write an assignment or an update makes: the state it
    // leaves, and the value the expression yields there, the one the place now
    // holds or, for `x++` and `x--`, the one it held before.
    using AfterWrite = std::function<std::optional<Expr>(const Locals&, const Expr&)>;
    // What follows a step that yields a value, read where the step stood.
    using Yield = std::function<std::optional<Expr>(const Locals&, Expr)>;
    // `__builtin_add_overflow(a, b, &r)` and its kin: `r` written, then `rest`
    // with whether the result overflowed (overflow_builtins.cpp).
    std::optional<Expr> overflow_then(CXCursor call, const Locals& locals, const Yield& rest);
    std::optional<Expr> assign_then(CXCursor statement, const Locals& locals, const AfterWrite& rest);
    std::optional<Expr> update_then(CXCursor statement, const Locals& locals, const AfterWrite& rest);
    // The operation a compound assignment, `++` or `--` applies, and the value
    // it leaves in the place it updates, of type `stored` and named `name`,
    // which held `previous`.
    std::optional<BinaryOp> update_operation(CXCursor statement);
    std::optional<Expr> updated_value(CXCursor statement, BinaryOp op, const Type& stored, const std::string& name,
                                      const Expr& previous, Locals& state);

    // A write of the payload a std::optional, a std::variant or a std::expected
    // holds, or of a member or an element of it (payload_writes.cpp).
    std::optional<Expr> assign_payload(const PayloadAccess& target, CXCursor statement, CXCursor given,
                                       const Locals& locals, const AfterWrite& rest);
    std::optional<Expr> update_payload(const PayloadAccess& target, CXCursor statement, const Locals& locals,
                                       const AfterWrite& rest);
    std::optional<Expr> write_payload(const PayloadAccess& target, CXCursor statement, Expr value, const Locals& before,
                                      const AfterWrite& rest);
    std::optional<Expr> store_payload(const PayloadAccess& target, std::size_t object, Expr payload, CXCursor statement,
                                      const Locals& state, const Branch& rest);

    // Side effects inside a full-expression (nested_effects.cpp).
    [[nodiscard]] std::optional<std::vector<EffectEvent>> nested_effects(CXCursor statement, const Locals& locals);
    [[nodiscard]] std::optional<std::vector<EffectEvent>> condition_effects(CXCursor condition, const Locals& locals);
    [[nodiscard]] std::optional<std::vector<EffectEvent>> value_effects(CXCursor value, CXCursor whole,
                                                                        const Locals& locals);
    // Each effect from `index` on, in order, then `finish`, which reads the
    // value each yielded where it stands.
    std::optional<Expr> lower_effects(const std::vector<EffectEvent>& events, std::size_t index, const Locals& locals,
                                      unsigned depth, const Branch& finish);
    // A loop's condition, its side effects lowered first; `next` follows the loop.
    std::optional<Expr> lower_loop_condition(CXCursor condition, const Continuation& next, const Branch& when_true,
                                             const Branch& when_false, const Locals& locals, unsigned depth);
};

std::size_t return_paths(const Expr& expression);

void extract_body(Function& function, CXCursor cursor, const Signature& signature, const std::string& invariant_prefix,
                  const std::vector<Selection::Refinement>& refinements, bool executable_state,
                  const std::vector<StatedCapability>* capabilities, UnsafeEffects& unsafe_effects,
                  const std::vector<Selection::InvariantForm>& invariant_forms);

constexpr std::size_t kMaxReturnPaths = 128;

std::string unmodeled_statement(const std::string& found);

// The statement lists still open at `to`, the innermost first (destructions.cpp).
std::vector<const std::vector<CXCursor>*> open_scopes(const Continuation* to);

} // namespace cppl::clangbridge::detail
