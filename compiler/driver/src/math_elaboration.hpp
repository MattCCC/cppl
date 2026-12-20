#pragma once

#include "math_schema.hpp"

#include <cstddef>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <vector>

namespace cppl::driver::math::detail {

enum class Kind {
    Natural,
    Integer,
    Boolean,
    Sequence,
    Sized,
    Finite,
    Chain,
    Proposition,
    Level,
    Universe,
    Function,
    Family,
    Dictionary,
    Evidence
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
};

[[noreturn]] void reject(const Node& node, const std::string& reason);
void check(bool valid, const Node& node, const std::string& reason);
void bind_name(Scope& scope, const Node& name, Ptr value);
Ptr term(Type type, std::string text);
Ptr require_type(Ptr value, const Type& type, const Node& node);
std::string combine(const std::vector<std::string>& values, const std::string& separator);

class Elaborator {
    std::map<std::string, const Node*> declarations_;
    std::map<std::string, const Node*> constructors_;
    std::set<std::string> used_;
    std::set<std::string> reserved_;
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
    Type resolve(const Node& node, const Scope& scope);
    Ptr supplied(const Node& node, const Type& type, const Scope& scope);
    Ptr evaluate(const Node& node, const Scope& scope);
    Ptr expression(const Node& node, const Scope& scope);
    Ptr apply(Ptr fn, const Node& args, const Scope& scope);
    Ptr definition(const Node& decl, const Node& args, const Scope& scope);
    Ptr quantified(const Node& node, const Scope& scope);
    Ptr construct(const Node& node, const Node& parent, const Scope& scope);
    Ptr match_value(const Node& node, const Scope& scope);
    Ptr abstraction(const Node& node, const Type& type, const Scope& scope);
    Ptr dictionary(const Node& node, const Type& type, const Scope& scope);
    Ptr observation(const Node& node, const Scope& scope);
    std::string specialize(const Node& node);
    void introduce(const Node& binder, const Type& type, Scope& scope, std::vector<std::string>& params,
                   std::vector<std::string>& guards);

  public:
    std::string run(const Node& unit);
};

} // namespace cppl::driver::math::detail
