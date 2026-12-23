# Artifacts one compilation writes for others to read, each with the strict
# reader that treats it as untrusted input:
#
#   - verification interfaces: the contracts a translation unit proved, which
#     every other unit reads before believing any of it (ARCHITECTURE.md 63, 64,
#     68; SPEC.md TUBOUND-002);
#   - proof evidence: the definitions, propositions and proof terms the kernel
#     accepted, which tools/cppl-recheck puts to the kernel again with nothing
#     else of the compiler (SPEC.md FFI-003; TRUST.md "Independent
#     rechecking");
#   - resource certificates of the memory safety profile: what a producer
#     claims of a function's memory, which cppl-recheck puts to the independent
#     resource checker against the evidence it binds and the reviewed library
#     models its binding's configuration names (SPEC.md MEM-021; TRUST.md
#     15.1);
#   - proof-search cache entries: evidence an earlier search found for one
#     goal, keyed by everything its answer depends on, which the kernel checks
#     again before it is used (TRUST.md 32.4). They, and the laws a verification
#     interface records, are written as portable evidence, whose definitions are
#     numbered by content.
#
# A leaf above `source`, the kernel, the resource calculus and its library
# models: it knows the formats and nothing about what a contract means or how
# a proof was found, so each reader can be fuzzed without the rest of the
# compiler, and neither the kernel nor the resource checker depends on it.
add_library(cppl_artifact STATIC
    src/certificate_evidence.cpp
    src/certificate_read.cpp
    src/certificate_read_program.cpp
    src/certificate_read_state.cpp
    src/certificate_write.cpp
    src/evidence_claims.cpp
    src/evidence_collection_terms.cpp
    src/evidence_collection_terms_builder.cpp
    src/evidence_collection_terms_host.cpp
    src/evidence_collection_terms_rules.cpp
    src/evidence_collections.cpp
    src/evidence_definitions.cpp
    src/evidence_inductive.cpp
    src/evidence_products.cpp
    src/evidence_quantifiers.cpp
    src/evidence_quotient.cpp
    src/evidence_read.cpp
    src/evidence_read_formers.cpp
    src/evidence_reads.cpp
    src/evidence_recheck.cpp
    src/evidence_relations.cpp
    src/evidence_scalar.cpp
    src/evidence_schema.cpp
    src/evidence_schema_io.cpp
    src/evidence_schema_types.cpp
    src/evidence_telescopes.cpp
    src/evidence_terminal.cpp
    src/evidence_write.cpp
    src/interface.cpp
    src/interface_binding.cpp
    src/interface_laws.cpp
    src/interface_profile.cpp
    src/interface_text.cpp
    src/portable.cpp
    src/proof_cache.cpp)

target_include_directories(cppl_artifact PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_artifact
    PUBLIC cppl_kernel cppl_resource cppl_source
    PRIVATE cppl_resource_models cppl_project_options)

add_library(cppl::artifact ALIAS cppl_artifact)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_artifact)
