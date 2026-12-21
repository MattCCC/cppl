# Both consumers record the same claims and independently recheck the same
# evidence. This target has no source adapter or native toolchain dependency.
add_library(cppl_evidence_record STATIC src/evidence_io.cpp)
target_include_directories(cppl_evidence_record PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}/include")
target_link_libraries(cppl_evidence_record PUBLIC cppl_artifact cppl_obligations cppl_kernel
    PRIVATE cppl_project_options)

# The verifier semantics digest of the sources this compiler is built from,
# which every verification interface it writes records and every one it reads
# must match (cmake/VerifierSemanticsSources.cmake, SPEC.md TUBOUND-005, TRUST.md
# TCB-XTU-008). It is computed when the project is configured, so the header
# exists for analysis before anything is built, and again whenever a semantic
# source changes.
include("${PROJECT_SOURCE_DIR}/cmake/VerifierSemanticsSources.cmake")
cppl_component_sources("${PROJECT_SOURCE_DIR}" "${CPPL_SEMANTIC_COMPONENTS}" cppl_semantic_sources)
list(TRANSFORM cppl_semantic_sources PREPEND "${PROJECT_SOURCE_DIR}/")
set(cppl_semantics_script "${PROJECT_SOURCE_DIR}/cmake/ComputeVerifierSemantics.cmake")
set(cppl_semantics_header "${CMAKE_BINARY_DIR}/generated/cppl/verifier_semantics.hpp")
set(cppl_semantics_stamp "${CMAKE_BINARY_DIR}/generated/verifier_semantics.stamp")
execute_process(
    COMMAND "${CMAKE_COMMAND}" "-DROOT=${PROJECT_SOURCE_DIR}" "-DHEADER=${cppl_semantics_header}"
            -P "${cppl_semantics_script}"
    RESULT_VARIABLE cppl_semantics_result)
if(NOT cppl_semantics_result EQUAL 0)
    message(FATAL_ERROR "the verifier semantics digest could not be computed")
endif()
add_custom_command(
    OUTPUT "${cppl_semantics_stamp}"
    BYPRODUCTS "${cppl_semantics_header}"
    COMMAND "${CMAKE_COMMAND}" "-DROOT=${PROJECT_SOURCE_DIR}" "-DHEADER=${cppl_semantics_header}"
            "-DSTAMP=${cppl_semantics_stamp}" -P "${cppl_semantics_script}"
    DEPENDS ${cppl_semantic_sources} "${cppl_semantics_script}"
            "${PROJECT_SOURCE_DIR}/cmake/VerifierSemanticsSources.cmake"
    COMMENT "Computing the verifier semantics digest"
    VERBATIM)
add_custom_target(cppl_verifier_semantics DEPENDS "${cppl_semantics_stamp}")

if(CPPL_VIR_ONLY)
    return()
endif()

# The compiler driver and the `cppl` executable.
#
# The driver orchestrates stages and owns the exit status. The library holds
# the implementation so the command-line tool does not become the compiler
# (ARCHITECTURE.md 5).
add_library(cppl_driver STATIC
    src/archive.cpp
    src/arguments.cpp
    src/buffer_compile.cpp
    src/call_variants.cpp
    src/claims.cpp
    src/code_meaning.cpp
    src/coverage.cpp
    src/coverage_report.cpp
    src/crash.cpp
    src/dependencies.cpp
    src/domain_preprocessing.cpp
    src/driver.cpp
    src/erasure_record.cpp
    src/erasure_source.cpp
    src/explain.cpp
    src/explain_states.cpp
    src/floating_target.cpp
    src/function_code.cpp
    src/header_erasure.cpp
    src/help.cpp
    src/interface_io.cpp
    src/ir_text.cpp
    src/library_binding.cpp
    src/link_binding.cpp
    src/math_collection_values.cpp
    src/math_constructions.cpp
    src/math_dependent.cpp
    src/math_elaboration.cpp
    src/math_encode.cpp
    src/math_expressions.cpp
    src/math_general.cpp
    src/math_inductive.cpp
    src/math_instances.cpp
    src/math_mode.cpp
    src/math_scalar.cpp
    src/math_typed.cpp
    src/math_carriers.cpp
    src/math_typed_quotient.cpp
    src/math_witness.cpp
    src/math_parser.cpp
    src/math_proofs.cpp
    src/math_proof_statements.cpp
    src/math_proof_induction.cpp
    src/math_proof_selection.cpp
    src/math_citation.cpp
    src/math_exchange.cpp
    src/math_concrete.cpp
    src/math_quotient.cpp
    src/memory_safety.cpp
    src/memory_safety_report.cpp
    src/native_files.cpp
    src/one_step_link.cpp
    src/options.cpp
    src/pipeline.cpp
    src/result_json.cpp
    src/refinement_snapshot_evidence.cpp
    src/refinement_snapshot_vir.cpp
    src/refinement_snapshot_clang.cpp
    src/pipeline_diagnostics.cpp
    src/process.cpp
    src/profile_artifacts.cpp
    src/profile_domain.cpp
    src/profile_inputs.cpp
    src/library_specification.cpp
    src/proof_cache_io.cpp
    src/resource_capture.cpp
    src/resource_contracts.cpp
    src/resource_gate.cpp
    src/resource_implicit.cpp
    src/resource_isolation.cpp
    src/resource_meet_facts.cpp
    src/resource_references.cpp
    src/scratch.cpp
    src/shared_definitions.cpp
    src/target.cpp
    src/termination_evidence.cpp
    src/trust_report.cpp
    src/trust_report_text.cpp
    src/unit_code.cpp
    src/version.cpp
    src/withdrawal.cpp)

target_include_directories(cppl_driver PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_driver
    PUBLIC cppl_analysis cppl_frontend cppl_clang cppl_elaboration cppl_obligations cppl_automation
           cppl_erasure cppl_diagnostics cppl_kernel cppl_artifact
    PRIVATE cppl_evidence_record cppl_resource_models cppl_project_options)

# The symbol tables evidence is bound through are read by the llvm-nm of the
# same LLVM installation as the Clang driver (cmake/LLVMToolchain.cmake,
# TRUST.md TCB-BIND-002), recorded here rather than found on the path.
cppl_find_llvm_tool(CPPL_LLVM_NM llvm-nm)

target_compile_definitions(cppl_driver PRIVATE
    $<$<BOOL:${CPPL_BUILD_COQ_REPLAY}>:CPPL_CAPTURE_REPLAY=1>
    CPPL_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}"
    CPPL_DEFAULT_LLVM_NM="${CPPL_LLVM_NM}"
    CPPL_VERSION="${PROJECT_VERSION}")

add_dependencies(cppl_driver cppl_verifier_semantics)
target_include_directories(cppl_driver PRIVATE "${CMAKE_BINARY_DIR}/generated")

# The commit the tree is at and whether a tracked file differs from it, which
# `cppl --cppl-version` reports (cmake/SourceIdentity.cmake). Asked on every
# build, since a commit changes nothing CMake watches; the header is rewritten
# only when the answer changes, and only src/version.cpp includes it.
find_program(CPPL_GIT_EXECUTABLE NAMES git)
mark_as_advanced(CPPL_GIT_EXECUTABLE)
set(cppl_identity_header "${CMAKE_BINARY_DIR}/generated/cppl/driver/source_identity.hpp")
set(cppl_git "")
if(CPPL_GIT_EXECUTABLE)
    set(cppl_git "${CPPL_GIT_EXECUTABLE}")
endif()
add_custom_target(cppl_source_identity
    COMMAND "${CMAKE_COMMAND}"
            "-DCPPL_SOURCE_ROOT=${PROJECT_SOURCE_DIR}"
            "-DCPPL_GIT=${cppl_git}"
            "-DCPPL_OUTPUT=${cppl_identity_header}"
            -P "${PROJECT_SOURCE_DIR}/cmake/SourceIdentity.cmake"
    BYPRODUCTS "${cppl_identity_header}"
    COMMENT "Recording the source identity of this build"
    VERBATIM)
add_dependencies(cppl_driver cppl_source_identity)

add_library(cppl::driver ALIAS cppl_driver)

add_executable(cppl src/main.cpp)
target_link_libraries(cppl PRIVATE cppl_driver cppl_project_options)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_driver)
