// SPEC: SCHEMA-001, SCHEMA-002, SCHEMA-003, SCHEMA-004, SCHEMA-008
#include "math_elaboration.hpp"

#include "math_schema.hpp"

#include <charconv>
#include <cstddef>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::math::detail {
namespace {
constexpr std::size_t maximum_text = 65536;

// Whether the text of a node names a declaration or a binding.
bool refers(const Node& node) {
    return node.form == Form::Name || node.form == Form::Apply || node.form == Form::Arm || node.form == Form::Member;
}

void check_order(const Node& node, const std::set<std::string>& later, const std::set<std::string>& earlier) {
    if (refers(node))
        check(!later.contains(node.text), node, "forward or recursive reference");
    if (node.form == Form::Binder)
        check(!later.contains(node.text) && !earlier.contains(node.text), node, "ambiguous binder");
    for (const auto& child : node.parts)
        check_order(child, later, earlier);
}
std::size_t size_of(const Type& type) {
    std::size_t size = 1 + type.name.size();
    for (const auto& child : type.parts)
        size += size_of(child);
    return size;
}
unsigned level(const Node& node, const Scope& scope) {
    if (node.form == Form::Name) {
        const auto it = scope.find(node.text);
        check(it != scope.end() && it->second->type.kind == Kind::Level, node, "expected a level parameter");
        return it->second->type.level;
    }
    unsigned n = 0;
    const auto* end = node.text.data() + node.text.size();
    const auto parsed = std::from_chars(node.text.data(), end, n);
    check(node.form == Form::Number && parsed.ec == std::errc{} && parsed.ptr == end && n <= 255, node,
          "level must be in 0..255");
    return n;
}

// A diagnostic names the construct it refuses: its spelling, or for a
// construct without one (a list, an index, a computed receiver) its kind.
std::string construct(const Node& node) {
    if (!node.text.empty())
        return "'" + node.text + "'";
    switch (node.form) {
        case Form::List:
            return "the list";
        case Form::Binder:
            return "the unnamed premise";
        case Form::Conditional:
            return "the conditional expression";
        case Form::Member:
            return "the member access";
        case Form::Index:
            return "the index expression";
        default:
            return "the expression";
    }
}
} // namespace

[[noreturn]] void reject(const Node& node, const std::string& reason) {
    throw Error(node.line, reason + " at " + construct(node));
}
void check(bool valid, const Node& node, const std::string& reason) {
    if (!valid)
        reject(node, reason);
}
void check_scope(const Node& node, const Names& hidden) {
    if (hidden.contains(node.text)) {
        if (node.form == Form::Binder)
            reject(node, "ambiguous binder");
        if (refers(node))
            reject(node, "a declaration of a namespace is found only in it and in those within it (SCOPE-001)");
    }
    for (const auto& child : node.parts)
        check_scope(child, hidden);
}
std::string independence_name(const std::string& definition, std::size_t ordinal) {
    return definition + "Independent" + (ordinal > 1 ? std::to_string(ordinal) : std::string{});
}
void bind_name(Scope& scope, const Node& name, Ptr value) {
    check(!model_operation(name.text), name, "reserved math operation");
    check(!keyword(name.text), name, "reserved binder");
    check(scope.size() < 128, name, "scope limit");
    // SCHEMA-018. No binding in scope is shadowed, whatever binds the name.
    if (!scope.emplace(name.text, std::move(value)).second)
        throw Error(name.line, "binder '" + name.text + "' shadows a binding in scope (SPEC.md SCHEMA-018)",
                    name.offset);
}
Ptr term(Type type, std::string text) {
    if (text.size() > maximum_text)
        throw Error(1, "expanded math expression exceeds limit");
    return std::make_shared<Value>(Value{std::move(type), std::move(text)});
}
Ptr require_type(Ptr value, const Type& type, const Node& node) {
    check(value->type == type, node, "math type mismatch");
    return value;
}
std::string combine(const std::vector<std::string>& values, const std::string& separator) {
    std::string result;
    for (const auto& value : values) {
        if (!result.empty())
            result += separator;
        result += value;
        if (result.size() > maximum_text)
            throw Error(1, "expanded Law exceeds limit");
    }
    return result;
}
bool Type::dynamic() const {
    return kind == Kind::Rigid || kind == Kind::Natural || kind == Kind::Integer || kind == Kind::Boolean ||
           kind == Kind::Sequence || kind == Kind::Sized || kind == Kind::Finite || kind == Kind::Chain ||
           kind == Kind::Set || kind == Kind::Map;
}
std::string Type::carrier() const {
    switch (kind) {
        case Kind::Natural:
        case Kind::Finite:
        case Kind::Chain:
            return "@N";
        case Kind::Rigid: // SCHEMA-069. Labels are never exposed to source arithmetic.
        case Kind::Integer:
            return "@Z";
        case Kind::Boolean:
            return "bool";
        case Kind::Set:
            return "@Set<" + parts.at(0).carrier() + ">";
        case Kind::Graph:
        case Kind::Map:
            return "@Map<" + parts.at(0).carrier() + ", " + parts.at(1).carrier() + ">";
        case Kind::Sequence:
        case Kind::Sized:
            return "@Seq<" + parts.at(0).carrier() + ">";
        default:
            throw Error(1, "static type escaped into concrete Law");
    }
}
Elaborator::Frame::Frame(Elaborator& owner, const Node& node) : context(owner) {
    if (++owner.depth_ > 96 || owner.fuel_-- == 0)
        reject(node, "math expansion limit");
}
Elaborator::Frame::~Frame() {
    --context.depth_;
}
std::string Elaborator::fresh() {
    return "schemaV" + std::to_string(next_++);
}

Type Elaborator::resolve(const Node& node, const Scope& scope) {
    Frame frame(*this, node);
    if (node.form == Form::Name) {
        if (node.text == "bool")
            return {Kind::Boolean};
        if (const auto it = scope.find(node.text); it != scope.end()) {
            check(it->second->represented != nullptr, node, "expected a type argument");
            return *it->second->represented;
        }
        const auto d = declarations_.find(node.text);
        check(d == declarations_.end() || d->second->form != Form::Quotient, node,
              "a quotient of one scalar is the type of a Law or lift parameter and stands nowhere else (SCHEMA-012)");
        check(d != declarations_.end() && d->second->form == Form::Inductive, node, "unknown type");
        used_.insert(node.text);
        return {d->second->parts.back().parts.empty() ? Kind::Finite : Kind::Chain, node.text};
    }
    if (node.form == Form::Apply) {
        const auto it = scope.find(node.text);
        check(it != scope.end() && it->second->type.kind == Kind::Family, node, "unknown type family");
        const auto& family = *it->second;
        auto local = family.capture;
        if (node[0].form == Form::List)
            check(node[0].parts.size() == 1, node, "family arity");
        const Node& index = node[0].form == Form::List ? node[0][0] : node[0];
        bind_name(local, (*family.body)[0][0], supplied(index, family.type.parts[0], scope));
        return resolve((*family.body)[1], local);
    }
    check(node.form == Form::Type, node, "expected a mathematical type");
    if (node.text == "@N")
        return {Kind::Natural};
    if (node.text == "@Z")
        return {Kind::Integer};
    if (node.text == "@Prop")
        return {Kind::Proposition};
    if (node.text == "@Level")
        return {Kind::Level};
    if (node.text == "@Type") {
        unsigned n = node.parts.empty() ? 0 : level(node[0], scope);
        if (node.parts.size() == 2)
            n += level(node[1], scope);
        check(n <= 255, node, "universe level overflow");
        return {Kind::Universe, {}, {}, n};
    }
    if (node.text == "@Fn") {
        Type result{Kind::Function};
        check(node.parts.size() <= 17, node, "function arity limit");
        for (const auto& t : node.parts) {
            auto part = resolve(t, scope);
            check(part.dynamic() || part.kind == Kind::Proposition || part.kind == Kind::Function, t,
                  "invalid function type");
            result.parts.push_back(std::move(part));
            check(size_of(result) <= 512, node, "function type too large");
        }
        return result;
    }
    if (node.text == "@Family") {
        check(node.parts.size() == 1, node, "ordered family requires typed Law checking");
        auto index = resolve(node[0], scope);
        check(index.kind == Kind::Natural || index.kind == Kind::Universe, node, "invalid family index");
        return {Kind::Family, {}, {index}};
    }
    if (node.text == "@Instance") {
        const auto d = declarations_.find(node[0].text);
        check(d != declarations_.end() && d->second->form == Form::Structure, node, "missing structure declaration");
        check(node.parts.size() == 2 && (*d->second)[0].form == Form::Name, node,
              "ordered structure requires typed Law checking");
        auto carrier = resolve(node[1], scope);
        check(carrier.dynamic(), node, "invalid structure carrier");
        return {Kind::Dictionary, node[0].text, {carrier}};
    }
    if (node.text == "@Set" || node.text == "@Map") {
        Type collection{node.text == "@Set" ? Kind::Set : Kind::Map};
        for (const auto& arg : node.parts) {
            auto t = resolve(arg, scope);
            check(t.kind == Kind::Natural || t.kind == Kind::Integer || t.kind == Kind::Boolean, arg,
                  "collection requires an unrestricted scalar");
            collection.parts.push_back(std::move(t));
        }
        return collection;
    }
    check(node.text == "@Seq" || node.text == "@Sized", node, "unknown type constructor");
    auto element = resolve(node[0], scope);
    check(element.kind == Kind::Natural || element.kind == Kind::Integer || element.kind == Kind::Boolean ||
              element.kind == Kind::Sequence,
          node, "sequence element requires an unrestricted carrier");
    check(size_of(element) < 32, node, "sequence nesting limit");
    if (node.text == "@Seq")
        return {Kind::Sequence, {}, {element}};
    auto length = require_type(evaluate(node[1], scope), {Kind::Natural}, node[1]);
    check(length->text.size() <= 256, node, "size index too large");
    return {Kind::Sized, length->text, {element}};
}

Ptr Elaborator::supplied(const Node& node, const Type& type, const Scope& scope) {
    Frame frame(*this, node);
    if (type.kind == Kind::Level) {
        const auto value = level(node, scope);
        return term({Kind::Level, {}, {}, value}, {});
    }
    if (type.kind == Kind::Universe) {
        auto arg = resolve(node, scope);
        check((arg.dynamic() && type.level == 0) || (arg.kind == Kind::Universe && arg.level + 1 == type.level), node,
              "wrong universe level");
        return std::make_shared<Value>(Value{type, {}, nullptr, {}, std::make_shared<Type>(std::move(arg))});
    }
    if (node.form == Form::Family || node.form == Form::Lambda)
        return abstraction(node, type, scope);
    if (type.kind == Kind::Dictionary && node.form == Form::Apply)
        return dictionary(node, type, scope);
    auto actual = evaluate(node, scope);
    // A definition parameter can name a function from the caller. Keep the
    // original graph so its observations share the caller's membership guards.
    if (type.kind == Kind::Function && actual->type.kind == Kind::Graph) {
        check(type.parts == actual->type.parts, node, "incompatible function argument");
        return actual;
    }
    return require_type(std::move(actual), type, node);
}

void Elaborator::introduce(const Node& binder, const Type& type, Scope& scope, std::vector<std::string>& params,
                           std::vector<std::string>& guards) {
    check(type.dynamic(), binder, "expected a value parameter");
    auto id = fresh();
    params.push_back(type.carrier() + " " + id);
    bind_name(scope, binder, term(type, id));
    if (type.kind == Kind::Finite)
        guards.push_back("(" + id + " < @N(" + std::to_string(declarations_.at(type.name)->parts.size()) + "))");
    if (type.kind == Kind::Sized)
        guards.push_back("(size(" + id + ") == " + type.name + ")");
}

std::string Elaborator::specialize(const Node& node) {
    const auto it = declarations_.find(node.text);
    check(it != declarations_.end() && it->second->form == Form::Schema, node, "unknown Law schema");
    const auto& decl = *it->second;
    used_.insert(node.text);
    reserve(node[1]);
    next_ = 0;
    Scope scope;
    std::vector<std::string> params, guards;
    std::size_t index = 0;
    for (const auto& binder : decl[0].parts) {
        if (dependent_binder(binder, scope, params, guards, node[0], index))
            continue;
        const auto type = resolve(binder[0], scope);
        if (type.dynamic())
            introduce(binder, type, scope, params, guards);
        else {
            check((params.empty() || type.kind == Kind::Function) && index < node[0].parts.size(), binder,
                  "expected leading static argument");
            bind_name(scope, binder, supplied(node[0][index++], type, {}));
        }
    }
    check(index == node[0].parts.size(), node, "extra static argument");
    for (const auto& premise : decl[1].parts) {
        auto p = require_type(evaluate(premise[0], scope), {Kind::Proposition}, premise);
        if (!premise.text.empty())
            bind_name(scope, premise, term({Kind::Evidence}, p->text));
        guards.push_back("(" + p->text + ")");
    }
    const auto goal = require_type(evaluate(decl[2], scope), {Kind::Proposition}, decl[2]);
    std::string out = "law " + node[1].text + "(" + combine(params, ", ") + ")";
    if (!guards.empty())
        out += " expects (" + combine(guards, " && ") + ")";
    return out + " proves (" + goal->text + ");\n";
}

void Elaborator::reserve(const Node& node) {
    check(!intrinsic_name(node.text), node, "reserved math operation");
    check(reserved_.insert(node.text).second, node, "duplicate declaration");
    check(!keyword(node.text) && node.text.find("__") == std::string::npos, node, "reserved mathematical name");
}

namespace {
// SCHEMA-018. The places of the Laws of a unit, of the declarations in `typed`,
// which their claims have read, and of every definition that one of these
// names. A declaration names earlier ones alone (check_order).
std::set<std::size_t> reached(const Node& unit, const std::set<std::size_t>& typed) {
    std::set<std::size_t> places;
    std::set<std::string_view> names;
    const auto read = [&](const auto& self, const Node& node) -> void {
        names.insert(node.text);
        for (const auto& part : node.parts)
            self(self, part);
    };
    for (auto place = unit.parts.size(); place-- > 0;) {
        const auto& node = unit[place];
        if (node.form != Form::Schema && !typed.contains(place) && !names.contains(node.text))
            continue;
        places.insert(place);
        for (const auto& part : node.parts)
            read(read, part);
    }
    return places;
}
} // namespace

std::string Elaborator::run(const Node& unit, std::vector<std::string>* projection, const std::set<std::size_t>& typed,
                            bool concrete) {
    std::string output;
    bool instantiated = false;
    std::set<std::string> later;
    for (const auto& node : unit.parts) {
        if (node.form == Form::Instantiate || node.form == Form::List)
            continue;
        later.insert(node.text);
        if (node.form == Form::Inductive)
            for (const auto& ctor : node.parts)
                later.insert(ctor.text);
    }
    std::size_t remaining = std::size_t{16} * 1024 * 1024;
    std::optional<std::set<std::size_t>> laws_reach;
    for (const auto& node : unit.parts) {
        auto& fragment = projection ? projection->emplace_back() : output;
        // A Law that stays as it is written (SCHEMA-008).
        if (node.form == Form::List)
            continue;
        if (node.form == Form::Instantiate) {
            check(!projection, node, "offline instantiation in public source");
            instantiated = true;
            output += specialize(node);
            check(output.size() <= 4194304, node, "expanded unit exceeds 4 MiB");
            continue;
        }
        if (node.form != Form::Inductive)
            for (const auto& part : node.parts)
                check_order(part, later, reserved_);
        later.erase(node.text);
        if (projection && node.form == Form::Schema) {
            if (typed.contains(projection->size() - 1)) {
                reserve(node);
                for (const auto& binder : node[0].parts)
                    if (binder[0].text == "@Instance")
                        used_.insert(binder[0][0].text);
            } else
                fragment = general(node);
            check(fragment.size() <= remaining, node, "expanded unit exceeds 16 MiB");
            remaining -= fragment.size();
            instantiated = true;
            continue;
        }
        reserve(node);
        if (projection && node.form == Form::Definition) {
            // Typed declarations were checked over their complete telescope
            // in the certificate, including every referenced definition.
            if (typed.contains(projection->size() - 1))
                used_.insert(node.text);
            else {
                // SCHEMA-018. This reading knows no type and no term that only
                // typed Laws state, so it judges no definition that is unused.
                if (!laws_reach)
                    laws_reach = reached(unit, typed);
                if (laws_reach->contains(projection->size() - 1))
                    check_definition(node);
            }
        }
        if (node.form == Form::Inductive) {
            if (projection && typed.contains(projection->size() - 1))
                used_.insert(node.text);
            check(node.parts.size() <= 128, node, "inductive constructor limit");
            for (const auto& ctor : node.parts) {
                later.erase(ctor.text);
                reserve(ctor);
                if (!ctor.parts.empty())
                    check(node.parts.size() == 2 && &ctor == &node[1] && ctor[0].text == node.text, ctor,
                          "expected a nullary base and unary self successor");
                constructors_.emplace(ctor.text, &node);
            }
        }
        // SCHEMA-040, SCHEMA-087. The unit also declares the independence
        // claims of a definition or lift over typed quotients.
        if (projection && typed.contains(projection->size() - 1) &&
            (node.form == Form::Definition || node.form == Form::Lift)) {
            std::size_t ordinal = 0;
            for (const auto& parameter : node[0].parts)
                if (const auto type = declarations_.find(parameter[0].text);
                    type != declarations_.end() && type->second->form == Form::Quotient)
                    reserve({Form::Name, independence_name(node.text, ++ordinal), node.line});
        }
        if (node.form == Form::Quotient || node.form == Form::Lift) {
            if (projection && typed.contains(projection->size() - 1)) {
                used_.insert(node.text);
                if (node.form == Form::Quotient) {
                    reserve({Form::Name, node.text + "Reflexive", node.line});
                    reserve({Form::Name, node.text + "Symmetric", node.line});
                    reserve({Form::Name, node.text + "Transitive", node.line});
                }
            } else
                fragment += quotient_obligations(node);
            if (projection) {
                check(fragment.size() <= remaining, node, "expanded unit exceeds 16 MiB");
                remaining -= fragment.size();
            } else
                check(output.size() <= 4194304, node, "expanded unit exceeds 4 MiB");
        }
        declarations_.emplace(node.text, &node);
    }
    check(instantiated || concrete, unit,
          projection ? "at least one Law is required" : "at least one concrete Law is required");
    // SCHEMA-018. The last unused declaration is one that no other names. The
    // refusal is about the declaration that has the last fragment. A Law that
    // is read as C++ reaches none.
    for (auto place = unit.parts.size(); place-- > 0;) {
        const auto& node = unit[place];
        if (!declarations_.contains(node.text) || (instantiated && used_.contains(node.text)))
            continue;
        if (projection)
            projection->resize(place + 1);
        reject(node, "unused declaration (SCHEMA-018)");
    }
    return output;
}
} // namespace cppl::driver::math::detail

namespace cppl::driver::math {
std::string elaborate(const Node& unit) {
    return detail::Elaborator{}.run(unit);
}
} // namespace cppl::driver::math
