#pragma once
#include "general.hpp"
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <exception>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace math::general {
struct Bound {
    string name, role;
    string model{};
    std::optional<size_t> domain{};
};

// D1 nodes are interned across binder contexts. Compare the resolved slots,
// never a de Bruijn offset from two different contexts.
class Collections {
    class Predicate;
    class Sequence;
    const Law& law;
    const std::vector<Bound>& scope;
    using Render = std::function<string(size_t)>;
    using Level = std::function<string(const string&)>;
    struct Carrier {
        string type, level;
        bool operator==(const Carrier&) const = default;
        string up() const;
        string at(string_view name) const;
        string many(string_view name, size_t count) const;
    };
    struct Unsupported : std::exception {};
    static size_t domainOf(const Bound& slot);
    static void need(bool condition);
    size_t position(size_t ref, size_t depth) const;
    Carrier carrier(size_t i, size_t depth) const;
    Carrier relationCarrier(size_t domain, size_t depth) const;
    string relationAt(size_t i, const Carrier& a, const string& x, const string& y) const;
    string value(size_t i, const Carrier& expected) const;
    string natural(size_t i, size_t depth) const;
    bool app(size_t i, const string& head, size_t arity) const;
    bool instance(size_t i, const Carrier& a, string_view head) const;
    string decision(size_t i, const Carrier& a) const;
    string decisionSubject(size_t i, size_t depth) const;
    string choiceArm(size_t i, const Carrier& a) const;
    string decisionCall(size_t proposition, size_t proof) const;
    string naturalArm(size_t i) const;
    size_t predicateOf(size_t domain, size_t depth, const Carrier& a) const;
    string field(size_t i, const Carrier& a, string_view member) const;
    string projection(const Node& n) const;
    string vector(size_t i, Strings* bounds) const;
    string vectorValue(size_t i, const Carrier& a, const string& length, size_t depth) const;
    string vectorSource(size_t i, size_t type, size_t length, string& map) const;
    string finiteIndex(size_t i, const string& length) const;
    string indexBound(size_t i, size_t proof, size_t length) const;
    string vectorMember(const Node& n) const;
    string comparison(size_t dictionary, const Carrier& a) const;
    string comparisonUse(const Node& n) const;
    string vectorTest(size_t i) const;
    string unary(size_t i, const Carrier& from, const Carrier& to) const;
    string bag(size_t i, const Carrier& a, const string& key, size_t depth, size_t& budget,
               const string& equality = {}) const;
    string observe(size_t i) const;
    string orderField(size_t i, const Carrier& a, string expected, const string& field) const;
    string orderCall(size_t i, const Carrier& a, bool relation, size_t& budget) const;

  public:
    Collections(const Law& l, const std::vector<Bound>& s) : law(l), scope(s) {}
    // Only the declaration pass can assign a representation to a binder.
    string domain(const Binder& b, const Render& dependency, const Level& level, Strings& conditions,
                  string& model) const;
    void requireKeys(const Render& dependency) const;
    string predicateObservation(size_t i) const;
    string sequenceType(size_t i) const;
    string sequenceObservation(size_t i) const;
    string relationCall(size_t i, const Render& term) const;
    string orderBinder(const Binder& b, Strings& parameters, Strings& conditions) const;
    string orderObservation(size_t i) const;
    string expression(size_t i, Set& features, const Render& term, Strings* bounds) const;
};
} // namespace math::general
