#pragma once
#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "math_schema.hpp"

#include <cstddef>
#include <deque>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::math {
std::vector<artifact::SchemaNode> witness_calls(const artifact::SchemaNode& context, const artifact::SchemaNode& goal);
artifact::SchemaNode branch_calls(const artifact::SchemaNode& context, const artifact::SchemaNode& goal,
                                  const artifact::SchemaNode& edge);
artifact::SchemaNode select_instances(const artifact::SchemaNode& statement, const artifact::SchemaNode& edge,
                                      const artifact::SchemaNode& required, bool split);
artifact::SchemaNode select_binders(const artifact::SchemaNode& statement, const artifact::SchemaNode& edge,
                                    const artifact::SchemaNode& required);

// SCHEMA-070. One sequent of a written proof: binders, premises in order and a
// goal, as source nodes. Every claim encodes them in a scope of its own.
struct Premise {
    std::string name;
    const Node* proposition{};
    // SCHEMA-077. A proposition that checked evidence established and no
    // source states: its typed form, where `scope` binders were in force.
    const artifact::SchemaNode* established{};
    std::size_t scope{};
};
struct Sequent {
    // The Law whose claim or proof states it.
    const Node* law{};
    std::vector<const Node*> binders = {};
    // How many binders the Law itself declares. The rest were introduced.
    std::size_t parameters{};
    std::vector<Premise> premises = {};
    const Node* goal{};
    // The goal in typed form, in place of `goal`, where no source states it.
    const artifact::SchemaNode* established{};
};
// An earlier Law used as evidence, with the arguments as written and read.
struct Application {
    std::string_view law;
    const std::vector<Node>* arguments{};
    // SCHEMA-097. In place of a named Law: the claim of the unit at this
    // position, used at the binders of the sequent in order.
    std::optional<std::size_t> claim{};
};
struct Encode;
// Whether the typed path can state this expression at all.
bool structural(const Node& n);
// The sequent that a Law declares. It refers to the nodes of the Law.
[[nodiscard]] Sequent declared_sequent(const Node& law);
void encode_sequent(const Sequent& sequent, Encode& encoder, artifact::SchemaNode& context, artifact::SchemaNode& given,
                    artifact::SchemaNode& goal);
// SCHEMA-077. A proposition as the reader reads it, stated again beside
// `premises`, which `facts` lists as the reader reads them: each read names
// what states its condition. A read whose condition nothing states keeps it,
// and the reader refuses a claim that carries it.
[[nodiscard]] artifact::SchemaNode stated_beside(const artifact::SchemaNode& facts,
                                                 const std::vector<Premise>& premises,
                                                 artifact::SchemaNode proposition);
// math_concrete.cpp, SCHEMA-099. A concrete Law, as parse_concrete reads it,
// as a mathematical Law states it, for a claim that its written proof or the
// automation proves.
[[nodiscard]] Node concrete_statement(const Node& law, bool written_proof);

struct ProofFailure final : std::runtime_error {
    using std::runtime_error::runtime_error;
};
// The digest that names a certificate, as the reader computes it.
[[nodiscard]] source::Digest certificate_identity(std::string_view certificate);
// LAW-007. Whether an unnamed namespace holds the declaration at an offset.
[[nodiscard]] bool unnamed(const frontend::Syntax& syntax, std::size_t offset);
// Whether a claim has no evidence and the automation finds none for its goal.
[[nodiscard]] bool unproven(const obligations::Obligation& claim);
struct TypedLaws {
    TypedLaws(const frontend::Syntax& syntax, const obligations::Imports* imports);
    const frontend::Syntax& source_syntax;
    const obligations::Imports* interfaces;
    // The records of the imported interfaces by the identity of what they
    // prove, and by the name of each Law that they are recorded for.
    std::map<std::string, const obligations::ImportedLaw*> candidates;
    std::multimap<std::string, const obligations::ImportedLaw*> recorded;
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
    // Proves one sequent and returns the position of its claim. An attempt
    // returns nothing when the named Law does not conclude the goal as written.
    std::optional<std::size_t> emit(const Node& law, const Sequent& sequent, const Application* application,
                                    bool attempt, const source::SourceRange& range,
                                    std::vector<obligations::Obligation>& obligations);
    // SCHEMA-077. What an earlier Law concludes at written arguments in the
    // scope of a sequent, as the reader states it. The sequent's goal is not read.
    artifact::SchemaNode concluded(const Node& law, const Sequent& sequent, const Application& application);
    // SCHEMA-097. Whether the reader states a sequent in the scalar
    // representation (SCHEMA-068). Nothing is claimed.
    bool observable(const Sequent& sequent);
    // SCHEMA-089, SCHEMA-091. An edge the reader checks in place of
    // `assumption` after the steps, with written terms of the sequent.
    struct Terminal {
        std::string tag;
        std::size_t slot{};
        std::vector<Node> terms{};
        // SCHEMA-097. Further terms that no source writes, as the reader
        // reads them.
        std::vector<artifact::SchemaNode> read{};
    };
    // RFC 0066. The Laws of the unit as written, by name.
    std::map<std::string, const Node*> written;
    // SCHEMA-096. The claims of typed quotients and lifts, written as Laws,
    // and the names of the claims of every quotient and lift with the place of
    // the declaration that states each (SCHEMA-040).
    std::deque<Node> stated;
    std::map<std::string, std::size_t, std::less<>> claimed;
    // Makes a proven Law citable by its name.
    void publish(const Node& law, std::size_t position);
    // SCHEMA-098. A Law of the unit that is no typed claim, as a body cites it.
    struct Untyped {
        source::SourceLocation location;
        source::ByteSpan span;
        const frontend::ProofDeclaration* proof{};
        // Its statement where it was read as a mathematical Law, else none:
        // the Law is concrete and its text is read when a body names it.
        const Node* read{};
        // Why no body cites it, where that does not depend on its statement.
        std::string refusal{};
    };
    std::multimap<std::string, Untyped, std::less<>> untyped;
    // Where the declaration begins that is being checked.
    std::size_t horizon{};
    // SCOPE-001. The names of declarations that its proof does not see and does
    // not take for its own.
    Names hidden;
    // math_citation.cpp. Whether a name is evidence as an earlier Law. One
    // that is no typed claim yet becomes one here, or is refused with the
    // reason. `citing` is the Law whose body names it.
    bool cite(const frontend::TokenStream& stream, const Node& citing, const std::string& name,
              std::vector<obligations::Obligation>& obligations);
    std::size_t conclude(const Node& law, const Sequent& sequent, std::vector<artifact::SchemaNode> steps,
                         const source::SourceRange& range, std::vector<obligations::Obligation>& obligations,
                         const Terminal* terminal = nullptr);
    std::size_t prove(const frontend::TokenStream& stream, const Node& law, const Sequent& sequent,
                      const std::vector<frontend::ProofStatement>& statements, source::SourceLocation& location,
                      const source::SourceRange& range, std::vector<obligations::Obligation>& obligations);
    // SCHEMA-007, SCHEMA-090. The proof of a Law without a body: the
    // automation, then the cases of a binder of an inductive type, then the
    // scalar reading of a match on such a binder.
    bool scalar_matches{true};
    bool opaque_matches{};
    std::size_t automatic(const frontend::TokenStream& stream, const Node& law, const Sequent& sequent,
                          source::SourceLocation& location, const source::SourceRange& range,
                          std::vector<obligations::Obligation>& obligations);
    // math_exchange.cpp, SCHEMA-100. The claim that an imported interface holds
    // of a Law which the unit states without a body, issued in this unit; or
    // nothing, and in `unused` why a claim recorded for that name is not it.
    std::optional<std::size_t> exchanged(const frontend::TokenStream& stream, const Node& law, const Sequent& sequent,
                                         source::SourceLocation& location, const source::SourceRange& range,
                                         std::vector<obligations::Obligation>& obligations, std::string& unused);
    // The claim of such a Law: that one, else what the automation proves.
    std::size_t bodiless(const frontend::TokenStream& stream, const Node& law, const Sequent& sequent,
                         source::SourceLocation& location, const source::SourceRange& range,
                         std::vector<obligations::Obligation>& obligations);
    // Whether such a Law, which this unit would state by a scalar certificate or
    // through its concrete form, is a typed claim in the unit of an interface.
    bool take(const frontend::TokenStream& stream, const Node& law, source::SourceLocation& location,
              const source::ByteSpan& span, std::vector<obligations::Obligation>& obligations);
    void add(const frontend::TokenStream& stream, const Node& law, const frontend::ProofDeclaration* proof,
             source::SourceLocation& location, source::ByteSpan& span,
             std::vector<obligations::Obligation>& obligations);
};

// An attempt at a proof: what the unit held before it. One that leads to no
// proof is undone and leaves no claim behind.
struct Attempt {
    TypedLaws& laws;
    std::vector<obligations::Obligation>& obligations;
    std::size_t claims{laws.claims.size()};
    std::size_t owed{obligations.size()};
    std::size_t budget{laws.available};
    void undo() const;
};
} // namespace cppl::driver::math
