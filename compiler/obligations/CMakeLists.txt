# Proof-obligation generation.
#
# This is where VIR meets the formal core: it lowers proof-relevant values into
# core terms and states Laws as core propositions. It depends on the kernel;
# the kernel does not depend on it.
add_library(cppl_obligations STATIC
    src/aggregates.cpp
    src/available.cpp
    src/bits.cpp
    src/generate.cpp
    src/generate_written_proofs.cpp
    src/generate_cases.cpp
    src/generate_evidence.cpp
    src/generate_exact.cpp
    src/generate_identity.cpp
    src/generate_inference.cpp
    src/generate_proofs.cpp
    src/generate_propositions.cpp
    src/generate_ranges.cpp
    src/generate_rewrites.cpp
    src/generate_states.cpp
    src/generate_terms.cpp
    src/characterized.cpp
    src/contracts.cpp
    src/contracts_build.cpp
    src/contracts_membership.cpp
    src/contracts_characterized.cpp
    src/contracts_conditions.cpp
    src/contracts_evaluation.cpp
    src/contracts_overrides.cpp
    src/contracts_routes.cpp
    src/contracts_termination.cpp
    src/contradiction.cpp
    src/entry_values.cpp
    src/float_definedness.cpp
    src/float_terms.cpp
    src/interface.cpp
    src/law_evidence.cpp
    src/law_exchange.cpp
    src/definedness.cpp
    src/definedness_diagnostics.cpp
    src/specification_connectives.cpp
    src/library.cpp
    src/computed_library.cpp
    src/numeric_library.cpp
    src/readable.cpp
    src/resource_call.cpp
    src/resource_call_steps.cpp
    src/resource_certificate.cpp
    src/resource_contract.cpp
    src/resource_invariants.cpp
    src/resource_layout.cpp
    src/resource_ranges.cpp
    src/status.cpp
    src/trust.cpp
    src/value_names.cpp
    src/walks.cpp)

target_include_directories(cppl_obligations PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_obligations
    PUBLIC cppl_kernel cppl_resource cppl_vir cppl_decomposition cppl_source cppl_diagnostics
           cppl_artifact
    PRIVATE cppl_kernel_derived cppl_refutation cppl_project_options)

if(CPPL_VIR_ONLY)
    # The traversal in index_references.hpp uses only source and VIR types.
    target_include_directories(cppl_obligations PRIVATE "${PROJECT_SOURCE_DIR}/compiler/elaboration/include")
else()
    target_sources(cppl_obligations PRIVATE src/generate_cppl.cpp)
    target_link_libraries(cppl_obligations PUBLIC cppl_elaboration)
endif()

if(CPPL_BUILD_COQ_REPLAY)
    target_sources(cppl_obligations PRIVATE src/replay_capture.cpp)
    target_compile_definitions(cppl_obligations PRIVATE CPPL_CAPTURE_REPLAY=1)
    target_link_libraries(cppl_obligations PRIVATE cppl_replay_wire)
endif()

add_library(cppl::obligations ALIAS cppl_obligations)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_obligations)
