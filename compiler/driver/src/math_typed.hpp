#pragma once
#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "math_schema.hpp"

#include <cstddef>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math {
std::vector<artifact::SchemaNode> witness_calls(const artifact::SchemaNode& context, const artifact::SchemaNode& goal);
artifact::SchemaNode branch_calls(const artifact::SchemaNode& context, const artifact::SchemaNode& goal,
                                  const artifact::SchemaNode& edge);
artifact::SchemaNode select_instances(const artifact::SchemaNode& statement, const artifact::SchemaNode& edge,
                                      const artifact::SchemaNode& required, bool split);

struct ProofFailure final : std::runtime_error {
    using std::runtime_error::runtime_error;
};
struct TypedLaws {
    TypedLaws(const frontend::Syntax& syntax, const obligations::Imports* imports);
    const frontend::Syntax& source_syntax;
    std::map<std::string, const obligations::ImportedLaw*> candidates;
    std::map<std::string, const Node*> structures;
    std::map<std::string, std::pair<std::size_t, const Node*>> inductives;
    std::map<std::string, std::pair<const Node*, std::size_t>> constructors;
    std::map<std::string, std::pair<std::size_t, const Node*>> definitions;
    std::set<std::size_t> used_definitions;
    void remember_definition(std::size_t index, const Node& definition);
    std::map<std::string, std::size_t> positions;
    std::map<std::string, std::pair<std::size_t, std::size_t>> quotients, lifts;
    std::map<std::string, std::size_t> scalar_laws;
    bool scalar_declaration(const Node& n, const frontend::ProofDeclaration* proof) const;
    void add_scalar(std::size_t index, const frontend::TokenStream& stream, const Node& n,
                    const frontend::ProofDeclaration* proof, const source::SourceLocation& location,
                    source::ByteSpan& span, std::vector<obligations::Obligation>& obligations);
    std::vector<artifact::SchemaClaim> claims;
    std::size_t available{std::size_t{16} * 1024 * 1024};
    bool accepts(const Node& law, const frontend::ProofDeclaration* proof) const;
    void add(const frontend::TokenStream& stream, const Node& law, const frontend::ProofDeclaration* proof,
             const source::SourceLocation& location, source::ByteSpan& span,
             std::vector<obligations::Obligation>& obligations);
};
} // namespace cppl::driver::math
