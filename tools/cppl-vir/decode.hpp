#pragma once

#include "cppl/json/json.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "wire.hpp"

#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::interchange::detail {

using json::Value;

// A local validation failure aborts one decode. No recovery or partially
// populated module is exposed. json::Error covers narrowing accessors.
void require(bool valid, std::string_view message);
void fields(const Value& object, std::initializer_list<std::string_view> names);
const Value& field(const Value& object, const std::string& name);
std::string identifier(const Value& value);
json::Value canonical(const Value& input);
json::Value parse(std::string_view text, std::size_t limit);
source::SourceLocation position(const Value& value);
std::string binary_name(vir::BinaryOp operation);
const std::set<std::string>& features();

struct Decoder {
    Submission result;
    std::string space;
    std::set<std::string> imports;
    std::set<std::string> names;
    std::set<std::string> capabilities;
    std::map<std::string, vir::Type> types;
    std::vector<vir::Parameter> scope;
    std::map<std::string, vir::Expr> locals;
    source::SourceLocation at;
    std::uint32_t expressions = 0;
    std::size_t branches = 0;
    std::size_t calls = 0;
    bool executable = false;

    void module(const Value& document, bool library);
    void declaration(const Value& entry, bool library);
    void law(const Value& entry, const std::string& name, const std::string& kind, bool library);
    void function(const Value& entry, const std::string& name, bool external, bool library);
    void needs(const std::string& feature) const;
    std::string resolve(const std::string& reference) const;
    vir::Type type(const Value& value) const;
    vir::Type sum_type(const Value& description, const std::map<std::string, vir::Type>& scalars) const;
    vir::Expr fresh(const vir::Type& type);
    vir::Expr sum_expression(const json::Array& items, std::size_t depth, bool tail);
    vir::Expr loop(const Value& body);
    vir::Expr structured_loop(const Value& body, const vir::Type& returned);
    vir::Expr bind_values(vir::Expr continuation, std::vector<vir::Expr>& values,
                          const std::vector<vir::PlaceRef>& references);
    vir::Expr expression(const Value& value, std::size_t depth = 0, bool tail = false);
    vir::Expr predicate(const Value& value);
    std::vector<vir::Parameter> parameters(const Value& value) const;
};

} // namespace cppl::interchange::detail
