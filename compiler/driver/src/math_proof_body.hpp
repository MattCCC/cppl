#pragma once
// The written proof of a mathematical Law (GRAMMAR.md 3.1, 5): the state that
// math_proofs.cpp and math_proof_statements.cpp share.
#include "cppl/artifact/evidence.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "math_schema.hpp"
#include "math_typed.hpp"

#include <cstddef>
#include <deque>
#include <map>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::math::proof {
using N = artifact::SchemaNode;
using Statements = std::span<const frontend::ProofStatement>;
using Definitions = std::vector<std::pair<std::string, Node>>;

Node rebuilt(const Node& n, std::vector<Node> parts);
// The same expression, wherever each stands in the source.
bool alike(const Node& a, const Node& b);
std::size_t label(const Node& n);
Node renamed(const Node& n, const std::string& from, const std::string& to);
bool uses(const Node& n, const std::string& name);
Node unfolded(const Node& n, const std::string& name, const Node& value, std::size_t& renamings);
Node joined(const char* operation, Node left, Node right);
Node bound(Form form, const char* word, Node binders, Node body);

struct Body {
    TypedLaws& laws;
    const frontend::TokenStream& stream;
    const Node& law;
    source::SourceLocation& location;
    std::vector<obligations::Obligation>& obligations;
    // Propositions the body states. Claims only hold their typed form.
    std::deque<Node> written{};
    // SCHEMA-077. Propositions that checked evidence established and no
    // source states.
    std::deque<N> established{};
    // SCHEMA-078. The definitions in scope, each already free of the others.
    Definitions definitions{};
    std::size_t renamings{};

    const Node& keep(Node n);
    Node parsed(const source::ByteSpan& span);
    std::vector<Node> actuals(const std::vector<frontend::ProofArgument>& arguments);
    bool same(const Sequent& frame, const Node& a, const Node& b);
    artifact::SchemaReading read(const Sequent& frame, const std::vector<Node>& arguments, const Node* sort = nullptr);
    N stated(const artifact::SchemaReading& reading, std::size_t index, std::size_t scope);
    std::optional<N> computed(const Sequent& frame, const artifact::SchemaReading& reading, N instance);
    std::optional<std::size_t> fact(const Sequent& frame, const std::string& name) const;
    // PROOF-012, LAW-008. Evidence names a fact or an earlier Law of the unit.
    void unqualified(const std::vector<std::string>& scope) const;
    N inferred(const Sequent& frame, const std::string& evidence, const std::vector<std::string>& scope,
               const std::vector<frontend::ProofArgument>& arguments, const std::string& example);
    void fresh(const Sequent& frame, const std::string& name);
    bool type(const Sequent& frame, const Node& annotation) const;
    void define(const Sequent& frame, const std::string& name, const Node& domain, const Node& value);
    void introduce(Sequent& frame, const Node& binder, std::vector<N>& steps);
    void open(Sequent& frame, std::vector<N>& steps);
    std::optional<std::pair<const Node*, const Node*>> antecedent(const Node& goal);
    std::optional<std::size_t> close(const Sequent& frame, const std::string& name,
                                     const std::vector<std::string>& scope, const std::vector<Node>& arguments,
                                     const source::SourceRange& range, bool attempt);
    static bool reaches(const Node& goal, const std::vector<Node>& terms);
    N lemma(std::size_t position) const;
    // A claim the automation proves: `emit` outside a trial gives a
    // position or throws. A claim it does not prove as it stands is tried
    // over a selection of its facts (SCHEMA-097).
    std::size_t proven(const Sequent& claim, const source::SourceRange& part);
    // SCHEMA-077. A proposition as the reader reads it, stated again beside
    // `premises`, which `facts` lists as the reader reads them: each read
    // names what states its condition. A read whose condition nothing
    // states keeps it, and the reader refuses a claim that carries it.
    N restated(const N& facts, const std::vector<Premise>& premises, N proposition) const;
    // math_proof_selection.cpp, SCHEMA-097. The claim of a sequent through
    // the claim over a selection of its facts, or nothing: an attempt that
    // leads to no proof leaves no claim behind.
    std::optional<std::size_t> selected(const Sequent& declared, const source::SourceRange& range);
    std::size_t finish(const Sequent& declared, std::vector<N> steps, std::size_t last,
                       const source::SourceRange& range);
    std::size_t run(const Sequent& declared, Statements statements, const source::SourceRange& range);
    // The statements of a body from `frame` on, which the steps reached from
    // `declared`. `names` names terms for these statements only.
    std::size_t proceed(const Sequent& declared, Sequent frame, std::vector<N> steps, Statements statements,
                        const source::SourceRange& range, Definitions names = {});

    // math_proof_statements.cpp: the statements that close a goal by
    // claims over the sequents they open.
    const Node& implication(const Node& premise, const Node& conclusion);
    const Node& instance(Sequent& frame, std::vector<N>& steps, std::size_t index, const std::vector<Node>& terms,
                         bool (*wanted)(const Node&), const std::string& statement, const source::SourceRange& range);
    std::size_t contradiction(const Sequent& declared, Sequent& frame, std::vector<N>& steps,
                              const frontend::ProofStatement& statement, const source::SourceRange& part,
                              const source::SourceRange& range);
    std::size_t rewrite(const Sequent& declared, Sequent& frame, std::vector<N>& steps,
                        const frontend::ProofStatement& statement, Statements rest, const source::SourceRange& part,
                        const source::SourceRange& range);
    std::size_t transport(const Sequent& frame, const Node& source, const Node& target,
                          const source::SourceRange& range);
    std::size_t split(const Sequent& declared, Sequent& frame, std::vector<N>& steps,
                      const frontend::ProofStatement& statement, const source::SourceRange& part,
                      const source::SourceRange& range);
    std::size_t decompose(const Sequent& declared, Sequent& frame, std::vector<N>& steps,
                          const frontend::ProofStatement& statement, const source::SourceRange& part,
                          const source::SourceRange& range);
    // SCHEMA-095. Whether a written term reads as a `bool` value in a
    // sequent, and the claim of a sequent by the cases of such a term: the
    // sequent generalized over the term, then its instance at the term. The
    // generalization may itself take the cases of `nested` further terms.
    bool truth_value(const Sequent& frame, const Node& term);
    std::size_t generalize(const Sequent& declared, const source::SourceRange& range, std::size_t nested);
    // Proves each claim from the obligation `from` on that the scalar reading
    // leaves to the kernel, or throws ProofFailure: what a statement tries
    // next depends on whether the claim holds.
    void settle(std::size_t from);

    // RFC 0066. SCHEMA-091: the claim of a fact at written terms through the
    // reader's `instance` edge, then of the goal it gives, when the
    // automation does not find that instance itself.
    std::size_t instantiated(const Sequent& frame, std::size_t index, const std::vector<Node>& terms, N whole,
                             bool exact, const source::SourceRange& range);
    // SCHEMA-092. The written form of a proposition that a binding inferred,
    // where it has one, and the conclusion of an earlier Law at arguments.
    std::map<const N*, const Node*> readable{};
    std::optional<Node> concluding(const std::string& name, const std::vector<Node>& arguments);
    std::optional<Node> spelled(const Sequent& frame, const std::string& evidence, const std::vector<Node>& terms);
    // math_proof_induction.cpp, SCHEMA-089, SCHEMA-090.
    std::size_t induction(const Sequent& declared, Sequent& frame, std::vector<N>& steps,
                          const frontend::ProofStatement& statement, const source::SourceRange& part,
                          const source::SourceRange& range);
};
} // namespace cppl::driver::math::proof
