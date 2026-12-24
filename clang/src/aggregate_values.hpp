#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <optional>
#include <string>
#include <vector>

// Whole struct values in a verified body (TRUST.md TCB-AGGREGATE-001,
// TCB-AGGREGATE-002): a struct the body tracks as one place per scalar leaf,
// read whole, copied, assigned and handed to a reference parameter. The body
// lowering (lowering.hpp) calls these where such a value flows, and lends them
// what of its own state they need through `Lowering`.
namespace cppl::clangbridge::detail::aggregates {

// What of a body's signature the lowering of struct values reads: where each
// written parameter stands among the verified callable's parameters, after
// the implicit object's leaves, and the class of that object, if there is one.
struct Frame {
    const std::vector<CXCursor>* parameters = nullptr;
    std::uint32_t leaves = 0;
    CXCursor receiver = clang_getNullCursor();
    const Signature* signature = nullptr;

    // The callable position of the written parameter `declaration` names.
    [[nodiscard]] std::optional<std::uint32_t> position_of(CXCursor declaration) const;

    // The value each index of `access` that is a term has in `locals`.
    [[nodiscard]] std::vector<Expr> terms_of(const ResolvedAccess& access, const Locals& locals) const;
};

// Whether this body tracks a place strictly inside the object `declaration`
// designates at `prefix`: the object is then storage of one place per scalar
// leaf rather than one place of its own.
[[nodiscard]] bool tracked_inside(const Locals& locals, CXCursor declaration, const std::vector<PlaceStep>& prefix);

// Where an object lies: within the storage `declaration` roots, at `path`.
struct BoundStorage {
    CXCursor declaration = clang_getNullCursor();
    std::vector<PlaceStep> path;
};

// The storage that `path` within the object the reference `declaration` is
// bound to lies in, where the body tracks the reference as one name per leaf of
// the object: a lambda's reference parameter, whose argument only the call says.
[[nodiscard]] std::optional<BoundStorage> bound_storage(const Locals& locals, CXCursor declaration,
                                                        const std::vector<PlaceStep>& path);

// Whether a value of `type` is one a body tracks as one place per scalar leaf: a
// record, a `std::pair` or a `std::tuple`, or an array, built in or
// `std::array`, whose members are all modeled
// (SPEC.md 12.10).
[[nodiscard]] bool structural(const Type& type);

// The step from a value of `type` to its component at `member`, and how that
// component of one spelled `whole` is written: `whole.name`, `whole[2]` or
// `std::get<2>(whole)`.
[[nodiscard]] PlaceStep component_step(const Type& type, std::size_t member);
[[nodiscard]] std::string component_spelling(const std::string& whole, const Type& type, std::size_t member);

// Whether a member of `type` is followed as one place although it has
// projections: a std::optional, a std::variant or a std::expected of modeled
// payloads, which every write replaces whole. `nests` is whether a member is
// followed into members of its own instead.
[[nodiscard]] bool held_whole(const Type& type);
[[nodiscard]] bool nests(const Type& type);

// The path of every leaf of a value of `type` below `prefix`, a scalar or a
// member held whole, in
// component order, appended to `paths`. False when some member is one this
// implementation does not track.
bool leaf_paths(const Type& type, const std::vector<PlaceStep>& prefix, std::vector<std::vector<PlaceStep>>& paths);

// The member of the value `whole` at `path`: an assembled value's operand where
// `whole` is one, its projection otherwise. Nothing when a step selects no
// component of the value's type. The member of a value a condition chooses is the
// one of the value it chooses, under the same condition.
[[nodiscard]] std::optional<Expr> member_at(Expr whole, const std::vector<PlaceStep>& path);

// Whether reading `value` once for each member of it reads one value: it makes
// no call, and this body states all of it.
[[nodiscard]] bool repeatable(const Expr& value);

// The value the object `declaration` designates at `path`, of `type`, holds
// where `at` stands, assembled from the places this body tracks it as, those
// selected at `terms` where steps of `path` select at a term; an
// `Unsupported` expression naming the member it cannot state where it cannot.
[[nodiscard]] Expr object_at(const Locals& locals, const Frame& frame, CXCursor declaration,
                             const std::vector<PlaceStep>& path, const Type& type, CXCursor at,
                             const std::vector<Expr>& terms = {});

// How the storage `declaration` designates at `path` is written, for a
// diagnostic.
[[nodiscard]] std::string spelled_access(CXCursor declaration, const std::vector<PlaceStep>& path);

// The value of an object a body tracks member by member, read whole where
// `cursor` stands, assembled from its leaves: the object `declaration` names
// (`object_value`), a member or an element of one that is itself a record or
// an array (`member_value`), and the implicit object or such a member of it
// (`receiver_value`). Nothing when the expression names no such object; an
// `Unsupported` expression when it names one this body cannot state whole.
// Where the value initializes an object whose destruction its function runs,
// `destructors` lets its class have a destructor (passed_objects.cpp).
[[nodiscard]] std::optional<Expr> object_value(CXCursor cursor, CXCursor declaration, const Locals& locals,
                                               const Frame& frame,
                                               DestructorModel destructors = DestructorModel::Refused);
[[nodiscard]] std::optional<Expr> member_value(CXCursor cursor, const Locals& locals, const Frame& frame,
                                               DestructorModel destructors = DestructorModel::Refused);
[[nodiscard]] std::optional<Expr> receiver_value(CXCursor cursor, const ResolvedAccess& access, const Locals& locals,
                                                 const Frame& frame);

// The value of the object reference parameter `parameter` designates, where
// `at` stands, assembled from the leaves the body tracks it as. Nothing when the
// body tracks it as one place, or not at all.
[[nodiscard]] std::optional<Expr> designated_value(CXCursor parameter, const Locals& locals, const Frame& frame,
                                                   CXCursor at);

// The two ways one object takes another's value: by being constructed from it,
// or by being assigned it.
enum class Copying : std::uint8_t { Construction, Assignment };

// Why copying or moving a value of `type` may run code of the program, if it
// may: a copy or move constructor or assignment operator of its class, or of
// the class of a member or an element of it at any depth, that the program
// provides.
[[nodiscard]] std::optional<std::string> user_provided_copy(CXType type, Copying copying = Copying::Construction,
                                                            unsigned depth = 0);

// The braced list an initializer is, written alone or as the operand of a
// functional cast to the very type it initializes. Where it constructs a
// `std::pair` or a `std::tuple` from its components, the call that does, which
// gives each component its value as a list does (product_types.cpp). A null
// cursor otherwise, and where the object the list initializes is converted to a
// base of its class.
[[nodiscard]] CXCursor braced_list(CXCursor initializer);

[[nodiscard]] std::optional<CXCursor> active_union_initializer(CXCursor object, CXCursor field);

// Why a braced list of `type`, a record or an array, is not a value where it
// stands: the object it forms is of a class not modeled there, or the list is
// not where its members are bound.
[[nodiscard]] std::string braced_value_refusal(const Type& type);

// The operand of `construction`, a constructor call, when the constructor copies
// or moves a value C++ defines memberwise; otherwise why it is not modeled. One
// of a class deriving from the constructed one is its conversion to that base.
[[nodiscard]] std::expected<CXCursor, std::string> copied_operand(
    CXCursor construction, DestructorModel destructors = DestructorModel::Refused);

// The value a copy or move expression copies, through every copy or move C++
// defines memberwise that wraps it, up to a conversion of it to a base of its
// class; `cursor` itself when it is no such copy.
[[nodiscard]] CXCursor copied_value(CXCursor cursor);

// Whether `initializer`, of a struct local, is a whole value of its type
// rather than an aggregate initializer: a copy, a move or a call's result.
[[nodiscard]] bool initializes_whole(CXCursor initializer);

// Whether `statement` is `a = b` between two objects of one record or array
// type, whichever assignment operator Clang selected.
[[nodiscard]] bool assigns_whole(CXCursor statement);

// A struct argument this body tracks as one place per scalar leaf: the object
// the argument designates, which one reference parameter binds, and the places
// it is tracked as.
struct ArgumentGroup {
    std::uint32_t argument = 0; // the callee's position, past its implicit object's leaves
    CXCursor declaration = clang_getNullCursor();
    std::vector<PlaceStep> prefix;   // where the object lies within its declaration's storage
    std::vector<Expr> terms;         // what the steps of `prefix` that select at a term select at
    std::vector<std::size_t> leaves; // its leaf places, each reached from `prefix` by constant steps
    std::vector<std::size_t> others; // element places inside it formed at a term
    // Where each member of `type` stands among the members of the object, when
    // the argument hands it on as a base of its class (`bridge::base_positions`).
    std::optional<std::vector<std::size_t>> base;
    Type type;             // the struct's, as the parameter is declared at
    bool writable = false; // bound by a reference the callee may write through
    bool constant = false; // part of a complete `const` object, which no code may write
};

// The group of places a struct expression designates, when this body tracks
// that object member by member and it is bound as a `bound`, as it is or as a
// base of its class. Nothing when it designates no such object.
[[nodiscard]] std::optional<ArgumentGroup> argument_group(CXCursor argument, CXType bound, const Locals& state,
                                                          const Frame& frame);

// Adds to `written_storage` every place of each group the callee may write.
void reach_written(const std::vector<ArgumentGroup>& groups, bool unsafe_callee,
                   std::vector<std::size_t>& written_storage);

// What follows a write or a declaration, lowered in the state it leaves.
using Rest = std::function<std::optional<Expr>(const Locals&)>;

// A leaf of a struct type, as a local of that type is tracked.
struct TypeLeaf {
    std::vector<PlaceStep> path;
    Type type; // with the refinement the member declared
    std::string spelling;
};

// What the lowering of struct values asks of the body lowering it is part of:
// each is that lowering's own operation (lowering.hpp, `BodyLowering`).
class Lowering {
  public:
    Lowering() = default;
    Lowering(const Lowering&) = delete;
    Lowering& operator=(const Lowering&) = delete;
    Lowering(Lowering&&) = delete;
    Lowering& operator=(Lowering&&) = delete;

    virtual std::uint32_t fresh_version() = 0;
    // The version holds its place's refinement (SPEC.md REFINE-060).
    virtual void establish(std::uint32_t version) = 0;
    // The leaf at `version` takes `value`, its member of a post-state value.
    virtual void rebind(std::uint32_t version, Expr value) = 0;
    virtual std::nullopt_t reject(std::string reason) = 0;
    virtual std::optional<Expr> evaluate(CXCursor cursor, Locals& state, std::vector<std::size_t>& invalidated) = 0;
    // Forms the places the expression `cursor` names or reads.
    virtual bool materialize(CXCursor cursor, Locals& state) = 0;
    virtual std::optional<std::size_t> written_local(CXCursor target, Locals& state) = 0;
    virtual Expr bind(std::uint32_t version, Place place, Expr value, Expr body, CXCursor at, Type declared) = 0;
    virtual Expr unknown(const Locals& state, std::size_t entry, Expr body, CXCursor at) = 0;
    virtual std::optional<Expr> write_then(std::size_t local, Expr value, CXCursor statement, const Locals& state,
                                           const Rest& rest) = 0;
    // `rest` in `state`, once every object an earlier write left unowed owes
    // its refinement at `at` (refined_objects.cpp).
    virtual std::optional<Expr> owing_objects(const Locals& state, CXCursor at, const Rest& rest) = 0;
    virtual std::optional<std::string> type_leaves(const Type& type, const std::string& name,
                                                   std::vector<TypeLeaf>& leaves) = 0;

  protected:
    ~Lowering() = default;
};

// A call's struct arguments, and what the rest of its lowering decided: the
// places it gave post-call versions and whether a place may be one it writes.
struct GroupCall {
    CXCursor cursor = clang_getNullCursor();
    CXCursor callee = clang_getNullCursor();
    bool unsafe_callee = false;
    const std::vector<ArgumentGroup>* groups = nullptr;
    const std::vector<std::size_t>* targets = nullptr;
    std::function<bool(std::size_t)> reached_by_a_write;
};

// The post-state each struct argument of a call takes, appended to `effects`,
// and its leaves rebound to their members of it. False when the call is
// refused, through `body`.
bool post_states(Lowering& body, const GroupCall& call, Locals& state, std::vector<std::size_t>& invalidated,
                 std::vector<CallEffect>& effects);

// `a = b` between two values of a struct type whose assignment C++ defines
// memberwise, then `rest`; `b` is `assigned_value` where that is given, a value
// already formed from it.
std::optional<Expr> lower_whole_assignment(Lowering& body, CXCursor statement, const Locals& locals, const Frame& frame,
                                           const Rest& rest, const Expr* assigned_value = nullptr);

// A struct local `name` declared by `declaration`, initialized from a whole
// value of its type, then `rest` with its leaves tracked.
std::optional<Expr> lower_initialization(Lowering& body, CXCursor declaration, const std::string& name,
                                         const Type& type, CXCursor initializer, const Locals& locals,
                                         const Rest& rest);

// The member `name`, of `type`, of the object a constructor initializes, whose
// places are `leaves`, each `depth` steps below the object it is a member of,
// initialized from a whole value of its type where `at` stands, then `rest`.
std::optional<Expr> lower_member_initialization(Lowering& body, const std::string& name, const Type& type,
                                                const std::vector<std::size_t>& leaves, std::size_t depth,
                                                CXCursor initializer, CXCursor at, const Locals& locals,
                                                const Rest& rest);

} // namespace cppl::clangbridge::detail::aggregates
