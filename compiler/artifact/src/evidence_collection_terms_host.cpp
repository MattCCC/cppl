// SPEC: COLLTERM-004 to COLLTERM-012 (RFC 0068), SCHEMA-028.
// The one place the computation rules of collection terms meet the
// definitions in force: what a rule writes is charged to the expansion
// budget of the certificate and expanded by the same pass, and a predicate
// decides exactly as the guard of a choice does.
#include "cppl/artifact/evidence.hpp"
#include "evidence_collection_terms.hpp"
#include "evidence_definitions.hpp"

namespace cppl::artifact::detail {
void TypedDefinitions::collection_terms(SchemaNode& n, const Telescope& context) {
    class Host final : public TermHost {
        TypedDefinitions& definitions_;

      public:
        explicit Host(TypedDefinitions& definitions) : definitions_(definitions) {}
        void expand(SchemaNode& node, const Telescope& scope) override {
            definitions_.expand(node, scope);
        }
        void charge(const SchemaNode& node) override {
            definitions_.charge(node, 0);
        }
        void guard(SchemaNode& node, const Telescope& scope) override {
            definitions_.decision(node, scope, true);
        }
    } host{*this};
    detail::collection_terms(n, context, host);
}
} // namespace cppl::artifact::detail
