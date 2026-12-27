#pragma once

#include "math_schema.hpp"

#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <vector>

namespace cppl::driver::math::detail {

enum class Kind : std::uint8_t {
    Natural,
    Integer,
    Boolean,
    Sequence,
    Set,
    Map,
    Sized,
    Finite,
    Chain,
    Proposition,
    Level,
    Universe,
    Function,
    Family,
    Dictionary,
    Pair,
    Subtype,
    Dependent,
    Lifted,
    Quotient,
    Evidence,
    Rigid,
    Graph
};

struct Type {
    Kind kind;
    std::string name{};
    std::vector<Type> parts{};
    unsigned level{};
    bool operator==(const Type&) const = default;
    [[nodiscard]] bool dynamic() const;
    [[nodiscard]] std::string carrier() const;
};

struct Value;
using Ptr = std::shared_ptr<const Value>;
using Scope = std::map<std::string, Ptr>;
struct Value {
    Type type;
    std::string text{};
    const Node* body{};
    Scope capture{};
    // Only universe inhabitants carry a represented type.
    std::shared_ptr<const Type> represented{};
    const Node* signature{};
};

[[noreturn]] void reject(const Node& node, const std::string& reason);
void check(bool valid, const Node& node, const std::string& reason);
// SCOPE-001. Refuses a text that names a declaration which it does not see, or
// binds the name of one. `hidden` holds the names of these declarations.
void check_scope(const Node& node, const Names& hidden);
// SCHEMA-087. The name of the claim that a definition is independent of the
// representative of its `ordinal`-th quotient parameter, counted from one.
std::string independence_name(const std::string& definition, std::size_t ordinal);
bool intrinsic_name(const std::string& name);
bool model_operation(const std::string& name);
void bind_name(Scope& scope, const Node& name, Ptr value);
Ptr term(Type type, std::string text);
Ptr require_type(Ptr value, const Type& type, const Node& node);
Ptr value_equality(const Value& left, const Value& right, const Node& node, bool negated);
std::string combine(const std::vector<std::string>& values, const std::string& separator);

class Elaborator {
    std::map<std::string, const Node*> declarations_;
    std::map<std::string, const Node*> constructors_;
    std::set<std::string> used_;
    std::set<std::string> reserved_;
    // Membership of each observation is required exactly once in dependency order.
    std::vector<std::string> observations_;
    std::set<std::string> observed_;
    bool universal_{};
    std::size_t next_{};
    std::size_t fuel_{1000000};
    std::size_t depth_{};
    struct Frame {
        Elaborator& context;
        Frame(Elaborator& owner, const Node& node);
        ~Frame();
    };

    std::string fresh();
    void reserve(const Node& node);
    void general_parameters(const Node& decl, Scope& scope, std::vector<std::string>& parameters,
                            std::vector<std::string>& domains);
    void check_definition(const Node& decl);
    void general_value(const Node& binder, Type type, Scope& scope, std::vector<std::string>& parameters,
                       std::vector<std::string>& domains);
    Type resolve(const Node& node, const Scope& scope);
    Ptr supplied(const Node& node, const Type& type, const Scope& scope);
    Ptr evaluate(const Node& node, const Scope& scope);
    Ptr expression(const Node& node, const Scope& scope);
    Ptr apply(const Ptr& fn, const Node& args, const Scope& scope);
    Ptr definition(const Node& decl, const Node& args, const Scope& scope);
    Ptr quantified(const Node& node, const Scope& scope);
    Ptr construct(const Node& node, const Node& parent, const Scope& scope);
    Ptr match_value(const Node& node, const Scope& scope);
    Ptr abstraction(const Node& node, const Type& type, const Scope& scope);
    Ptr dictionary(const Node& node, const Type& type, const Scope& scope);
    Ptr observation(const Node& node, const Scope& scope);
    Ptr intrinsic(const Node& node, const Scope& scope);
    Ptr dependent_call(const Value& fn, const Node* args, const Scope& scope);
    bool dependent_binder(const Node& binder, Scope& scope, std::vector<std::string>& params,
                          std::vector<std::string>& guards, const Node& actuals, std::size_t& index);
    Ptr relation(const Node& decl, const Ptr& lhs, const Ptr& rhs);
    Ptr lifted(const Node& decl, const Ptr& arg);
    std::string quotient_obligations(const Node& decl);
    std::string specialize(const Node& node);
    void introduce(const Node& binder, const Type& type, Scope& scope, std::vector<std::string>& params,
                   std::vector<std::string>& guards);

  public:
    // A non-null projection receives one fragment per source declaration.
    // The offline expander instead emits only requested concrete instances.
    // `concrete` says that the source has Laws which are read as C++ and are no
    // declarations of this unit (SCHEMA-008).
    std::string run(const Node& unit, std::vector<std::string>* projection = nullptr,
                    const std::set<std::size_t>& typed = {}, bool concrete = false);
    std::string general(const Node& law);
};

} // namespace cppl::driver::math::detail
