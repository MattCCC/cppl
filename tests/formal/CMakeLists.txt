# Same disposable control and per-mutant checks locally and on the CI runner.
if(CMAKE_SYSTEM_NAME STREQUAL "Linux")
    set(proof_mutation_jobs 4)
    if(DEFINED ENV{CPPL_MUTATION_JOBS})
        if(NOT "$ENV{CPPL_MUTATION_JOBS}" MATCHES "^[1-9][0-9]*$")
            message(FATAL_ERROR "CPPL_MUTATION_JOBS must be a positive integer")
        endif()
        set(proof_mutation_jobs "$ENV{CPPL_MUTATION_JOBS}")
    endif()
    add_custom_target(proof-system-mutations
        COMMAND ${CMAKE_COMMAND} -E env "CXX=${CMAKE_CXX_COMPILER}"
                bash scripts/test-mutations.sh --proof-system --jobs "${proof_mutation_jobs}"
        WORKING_DIRECTORY "${CMAKE_SOURCE_DIR}" USES_TERMINAL VERBATIM)
endif()

add_custom_target(proof-performance
    COMMAND "${CMAKE_COMMAND}" "-Dbuild=${CMAKE_BINARY_DIR}" "-Dconfig=$<CONFIG>"
            "-Dbinary=$<TARGET_FILE:kernel_model_oracle_test>"
            "-Dplatform=${CMAKE_SYSTEM_NAME}-${CMAKE_SYSTEM_PROCESSOR}"
            "-Dcompiler=${CMAKE_CXX_COMPILER_ID}-${CMAKE_CXX_COMPILER_VERSION}"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/../kernel/proof_history.cmake"
    WORKING_DIRECTORY "${CMAKE_SOURCE_DIR}"
    DEPENDS kernel_model_oracle_test USES_TERMINAL VERBATIM)

add_test(NAME kernel_proof_history
    COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/kernel_proof_history"
            "${CMAKE_COMMAND}" "-Dwork=${CPPL_TEST_WORK}/kernel_proof_history"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/../kernel/proof_history_test.cmake")
set_tests_properties(kernel_proof_history PROPERTIES LABELS "kernel;unit" TIMEOUT ${CPPL_TEST_TIMEOUT})

add_test(NAME architecture_coq_replay_boundary
    COMMAND bash "${CPPL_BOUNDED}" bash "${CMAKE_SOURCE_DIR}/tests/architecture/coq_replay_boundary.sh"
            "${CMAKE_SOURCE_DIR}")
set_tests_properties(architecture_coq_replay_boundary PROPERTIES LABELS "architecture;formal" TIMEOUT ${CPPL_TEST_TIMEOUT})

# Opt-in is explicit: when enabled a missing tool or any disagreement fails.
add_executable(cppl-formal-samples EXCLUDE_FROM_ALL samples.cpp ../fuzz/kernel_certificate.cpp)
target_include_directories(cppl-formal-samples PRIVATE ../support/definitions
    "$<TARGET_PROPERTY:cppl_testing,INTERFACE_INCLUDE_DIRECTORIES>")
target_link_libraries(cppl-formal-samples PRIVATE cppl_replay_wire cppl_kernel_testing cppl_kernel_derived cppl_refutation cppl_project_options)
if(CPPL_BUILD_COQ_REPLAY)
    # A fuzz build's project_options carry fuzzer-no-link, exactly as with the
    # ordinary standalone test executables. The captured source has no main.
    add_test(NAME formal_coq_samples
        COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_samples"
                bash "${CMAKE_CURRENT_SOURCE_DIR}/run-samples.sh" $<TARGET_FILE:cppl-formal-samples>
                "${CPPL_REPLAY_CHECKER}" "${CMAKE_SOURCE_DIR}/tests/fuzz/corpus"
                "${CPPL_TEST_WORK}/formal_coq_samples")
    add_test(NAME formal_coq_definitions
        COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_definitions"
                bash "${CMAKE_CURRENT_SOURCE_DIR}/run-samples.sh" $<TARGET_FILE:cppl-formal-samples>
                "${CPPL_REPLAY_CHECKER}" "${CMAKE_SOURCE_DIR}/tests/fuzz/corpus"
                "${CPPL_TEST_WORK}/formal_coq_definitions" definitions)
    add_test(NAME formal_coq_evidence
        COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_evidence"
                bash "${CMAKE_SOURCE_DIR}/tests/e2e/coq_replay.sh" $<TARGET_FILE:cppl>
                "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/formal_coq_evidence"
                $<TARGET_FILE:cppl-recheck> $<TARGET_FILE:cppl-coq-replay> "${CPPL_REPLAY_CHECKER}")
    set_tests_properties(formal_coq_samples formal_coq_definitions formal_coq_evidence PROPERTIES
        LABELS "formal;kernel;differential" TIMEOUT ${CPPL_TEST_TIMEOUT})
    set_tests_properties(formal_coq_evidence PROPERTIES PROCESSORS ${CPPL_TEST_JOBS}
        ENVIRONMENT "CPPL_TEST_JOBS=${CPPL_TEST_JOBS}")
    add_test(NAME formal_coq_typed_laws
        COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_typed_laws"
                bash "${CMAKE_SOURCE_DIR}/tests/e2e/typed_laws.sh" $<TARGET_FILE:cppl>
                "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/formal_coq_typed_laws"
                "${CPPL_DEFAULT_CLANG}" "${CMAKE_CURRENT_SOURCE_DIR}/compare-evidence.sh")
    # SCHEMA-089, SCHEMA-091. The induction and instance corpus, each
    # certificate decided by the native reader and the reference checker.
    add_test(NAME formal_coq_math_proof_induction
        COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_math_proof_induction"
                bash "${CMAKE_SOURCE_DIR}/tests/e2e/math_proof_induction.sh" $<TARGET_FILE:cppl>
                "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/formal_coq_math_proof_induction" "${CPPL_DEFAULT_CLANG}"
                "${CMAKE_CURRENT_SOURCE_DIR}/compare-evidence.sh")
    # SCHEMA-007, SCHEMA-029, SCHEMA-060, SCHEMA-076, SCHEMA-086, SCHEMA-097,
    # COLLTERM-001. The corpora of the other readings the reference checker
    # decides again and of the edges that the driver writes for facts, compared
    # alike.
    set(compared formal_coq_typed_laws formal_coq_math_proof_induction)
    foreach(laws collection_constructions collection_literals collection_notation collection_terms
            finite_support math_sequence_algebra math_map_algebra
            math_cited_laws math_proof_bindings math_proof_bool_cases math_rational math_selected_facts
            math_sequence_equality math_stated_equations math_types typed_law_exchange typed_quotients)
        add_test(NAME formal_coq_${laws}
            COMMAND bash "${CPPL_BOUNDED}" bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_${laws}"
                    bash "${CMAKE_SOURCE_DIR}/tests/e2e/${laws}.sh" $<TARGET_FILE:cppl>
                    "${CPPL_TEST_FIXTURES}" "${CPPL_TEST_WORK}/formal_coq_${laws}" "${CPPL_DEFAULT_CLANG}"
                    "${CMAKE_CURRENT_SOURCE_DIR}/compare-evidence.sh")
        list(APPEND compared formal_coq_${laws})
    endforeach()
    set_tests_properties(${compared} PROPERTIES
        LABELS "formal;kernel;differential" TIMEOUT ${CPPL_TEST_TIMEOUT}
        ENVIRONMENT "CPPL_NATIVE_RECHECK=$<TARGET_FILE:cppl-recheck>;CPPL_REPLAY_EMITTER=$<TARGET_FILE:cppl-coq-replay>;CPPL_REFERENCE_CHECKER=${CPPL_REPLAY_CHECKER}")
endif()

if(CPPL_BUILD_COQ_REPLAY)
    add_test(NAME formal_coq_known_rules
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CMAKE_CURRENT_SOURCE_DIR}/known-evidence.sh"
                "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/formal_coq_known_rules"
                $<TARGET_FILE:cppl-recheck> $<TARGET_FILE:cppl-coq-replay> "${CPPL_REPLAY_CHECKER}")
    add_test(NAME formal_coq_known_certificates
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CMAKE_CURRENT_SOURCE_DIR}/known-certificates.sh"
                "${CPPL_REPLAY_CHECKER}" "${CPPL_TEST_WORK}/formal_coq_known_certificates")
    set_tests_properties(formal_coq_known_rules formal_coq_known_certificates PROPERTIES
        LABELS "formal;kernel;known-answer" TIMEOUT ${CPPL_TEST_TIMEOUT})

    # Separate shards retain reproducible counterexamples and allow CTest to
    # parallelize without sharing the scratch directory. Default: 236,000+
    # additional inputs, not counting extra solver-proposed certificates.
    set(CPPL_COQ_STRESS_SHARDS 8 CACHE STRING "Number of reference checker stress shards (1..64)")
    if(NOT CPPL_COQ_STRESS_SHARDS MATCHES "^[1-9][0-9]*$" OR CPPL_COQ_STRESS_SHARDS GREATER 64)
        message(FATAL_ERROR "CPPL_COQ_STRESS_SHARDS must be between 1 and 64")
    endif()
    math(EXPR last_shard "${CPPL_COQ_STRESS_SHARDS} - 1")
    foreach(shard RANGE ${last_shard})
        set(name "formal_coq_stress_${shard}")
        add_test(NAME ${name}
            COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/${name}"
                    bash "${CMAKE_CURRENT_SOURCE_DIR}/run-samples.sh" $<TARGET_FILE:cppl-formal-samples>
                    "${CPPL_REPLAY_CHECKER}" "${CMAKE_SOURCE_DIR}/tests/fuzz/corpus"
                    "${CPPL_TEST_WORK}/${name}" "${shard}")
        set_tests_properties(${name} PROPERTIES LABELS "formal;kernel;differential;stress" TIMEOUT ${CPPL_TEST_TIMEOUT})
    endforeach()
endif()

if(CPPL_BUILD_COQ_REPLAY)
    add_executable(cppl-formal-fact-rows fact-rows.cpp)
    target_link_libraries(cppl-formal-fact-rows PRIVATE cppl_artifact cppl_project_options)
    # Both formal modes run the same tests. The full build must also pull in
    # their EXCLUDE_FROM_ALL dependencies, including cppl_clang_snapshot.
    add_custom_target(coq-replay-native DEPENDS cppl cppl-recheck cppl-coq-replay
        cppl-formal-samples cppl-formal-fact-rows)
    add_custom_target(coq-replay-tests ALL DEPENDS coq-replay-native cppl-coq-checker-build
        cppl-refinement-checker-build)
    add_test(NAME formal_coq_fact_rows
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CMAKE_CURRENT_SOURCE_DIR}/run-fact-rows.sh"
                "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/formal_coq_fact_rows" $<TARGET_FILE:cppl-formal-fact-rows>
                $<TARGET_FILE:cppl-recheck> $<TARGET_FILE:cppl-coq-replay> "${CPPL_REPLAY_CHECKER}")
    add_test(NAME formal_coq_wire_boundary
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CMAKE_CURRENT_SOURCE_DIR}/wire-boundary.sh"
                "${CMAKE_SOURCE_DIR}" "${CPPL_REPLAY_CHECKER}" "${CPPL_TEST_WORK}/formal_coq_wire_boundary")
    set_tests_properties(formal_coq_fact_rows formal_coq_wire_boundary PROPERTIES
        LABELS "formal;kernel;known-answer" TIMEOUT ${CPPL_TEST_TIMEOUT})
    add_test(NAME formal_coq_typed_replay_boundary
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CMAKE_CURRENT_SOURCE_DIR}/typed-replay-boundary.sh"
                "${CMAKE_SOURCE_DIR}" "${CPPL_REPLAY_CHECKER}" "${CPPL_TEST_WORK}/formal_coq_typed_replay_boundary")
    set_tests_properties(formal_coq_typed_replay_boundary PROPERTIES
        LABELS "formal;kernel;known-answer" TIMEOUT ${CPPL_TEST_TIMEOUT})
endif()

if(CPPL_BUILD_COQ_REPLAY)
    add_test(NAME formal_coq_evidence_boundary
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CMAKE_CURRENT_SOURCE_DIR}/evidence-boundary.sh"
                "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/formal_coq_evidence_boundary"
                $<TARGET_FILE:cppl-recheck> $<TARGET_FILE:cppl-coq-replay> "${CPPL_REPLAY_CHECKER}")
    set_tests_properties(formal_coq_evidence_boundary PROPERTIES LABELS "formal;kernel;known-answer" TIMEOUT ${CPPL_TEST_TIMEOUT})
endif()

# The refinement front end (tools/formal/REFINEMENT.md), against this compiler.
if(CPPL_BUILD_COQ_REPLAY)
    file(GLOB refinement_writers CONFIGURE_DEPENDS "${CMAKE_SOURCE_DIR}/compiler/driver/src/refinement_snapshot_*.cpp")
    add_custom_command(OUTPUT refinement_rows.inc
        COMMAND awk -f "${CMAKE_CURRENT_SOURCE_DIR}/refinement_rows.awk" ${refinement_writers} > refinement_rows.inc
        DEPENDS refinement_rows.awk ${refinement_writers}
        VERBATIM)
    add_executable(cppl-formal-refinement-schema refinement_schema.cpp refinement_rows.inc)
    target_include_directories(cppl-formal-refinement-schema PRIVATE "${CMAKE_SOURCE_DIR}/compiler/driver/src"
        "${CMAKE_CURRENT_BINARY_DIR}")
    target_link_libraries(cppl-formal-refinement-schema PRIVATE cppl_driver cppl_project_options)
    # Proposes the evidence the extracted checker then judges.
    add_executable(cppl-formal-refinement-prover refinement_prover.cpp)
    target_include_directories(cppl-formal-refinement-prover PRIVATE "${CMAKE_SOURCE_DIR}/compiler/driver/src")
    target_link_libraries(cppl-formal-refinement-prover PRIVATE cppl_driver cppl_project_options)
    add_dependencies(coq-replay-native cppl-formal-refinement-schema cppl-formal-refinement-prover cppl_clang_snapshot)
    add_test(NAME formal_coq_refinement
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_refinement"
                ${CMAKE_COMMAND} -E env "ROCQ=${CPPL_ROCQ_EXECUTABLE}"
                bash "${CMAKE_CURRENT_SOURCE_DIR}/refinement.sh" "${CMAKE_SOURCE_DIR}" $<TARGET_FILE:cppl>
                $<TARGET_FILE:cppl-formal-refinement-schema> $<TARGET_FILE:cppl_clang_snapshot>
                "${CPPL_REFINEMENT_CHECKER}" "${CPPL_REPLAY_MODEL_DIR}" $<TARGET_FILE:cppl-formal-refinement-prover>
                "${CPPL_TEST_WORK}/formal_coq_refinement")
    set_tests_properties(formal_coq_refinement PROPERTIES LABELS "formal;differential" TIMEOUT ${CPPL_TEST_TIMEOUT})
    add_test(NAME formal_coq_erasure
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_erasure"
                bash "${CMAKE_CURRENT_SOURCE_DIR}/erasure.sh" "${CMAKE_SOURCE_DIR}" $<TARGET_FILE:cppl>
                "${CPPL_REFINEMENT_CHECKER}" "${CPPL_TEST_WORK}/formal_coq_erasure")
    set_tests_properties(formal_coq_erasure PROPERTIES LABELS "formal;differential;erasure" TIMEOUT ${CPPL_TEST_TIMEOUT})
endif()

# Adapter process-boundary tests do not require a proof assistant.
add_test(NAME formal_coq_adapter_protocol
    COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CMAKE_CURRENT_SOURCE_DIR}/protocol-test.sh"
            "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/formal_coq_adapter_protocol")
set_tests_properties(formal_coq_adapter_protocol PROPERTIES LABELS "formal;protocol" TIMEOUT ${CPPL_TEST_TIMEOUT})

if(CPPL_BUILD_COQ_REPLAY)
    add_test(NAME formal_coq_resource_limits
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_resource_limits"
                bash "${CMAKE_CURRENT_SOURCE_DIR}/replay-limits.sh" "${CMAKE_SOURCE_DIR}"
                "${CPPL_REPLAY_CHECKER}" "${CPPL_TEST_WORK}/formal_coq_resource_limits")
    add_test(NAME formal_coq_capture_smoke
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_capture_smoke"
                bash "${CMAKE_CURRENT_SOURCE_DIR}/capture-smoke.sh" "${CMAKE_SOURCE_DIR}"
                $<TARGET_FILE:cppl> $<TARGET_FILE:cppl-coq-replay> "${CPPL_REPLAY_CHECKER}"
                "${CPPL_TEST_WORK}/formal_coq_capture_smoke")
    add_test(NAME formal_coq_build_replay
        COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_build_replay"
                bash "${CMAKE_CURRENT_SOURCE_DIR}/build-replay.sh" "${CMAKE_SOURCE_DIR}"
                $<TARGET_FILE:cppl> $<TARGET_FILE:cppl-coq-replay> "${CPPL_REPLAY_CHECKER}"
                "${CPPL_TEST_WORK}/formal_coq_build_replay")
    set_tests_properties(formal_coq_resource_limits formal_coq_capture_smoke formal_coq_build_replay PROPERTIES
        LABELS "formal;kernel;known-answer" TIMEOUT ${CPPL_TEST_TIMEOUT})
endif()

add_test(NAME formal_coq_closure_protocol
    COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_closure_protocol"
            bash "${CMAKE_CURRENT_SOURCE_DIR}/closure-protocol.sh" "${CMAKE_SOURCE_DIR}"
            "${CPPL_TEST_WORK}/formal_coq_closure_protocol")
set_tests_properties(formal_coq_closure_protocol PROPERTIES LABELS "formal;protocol" TIMEOUT ${CPPL_TEST_TIMEOUT})

# Keep the replay policy gate separate from exact native execution
# correspondence. Neither gate waives a disagreement or marks it WILL_FAIL.
if(CPPL_BUILD_COQ_REPLAY)
    add_executable(cppl-formal-resource-correspondence resource-correspondence.cpp)
    target_link_libraries(cppl-formal-resource-correspondence PRIVATE cppl_replay_wire cppl_project_options)
    add_dependencies(coq-replay-native cppl-formal-resource-correspondence)
    foreach(mode IN ITEMS policy correspondence)
        add_test(NAME formal_coq_resource_${mode}
            COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_coq_resource_${mode}"
                    bash "${CMAKE_CURRENT_SOURCE_DIR}/run-resource-correspondence.sh"
                    $<TARGET_FILE:cppl-formal-resource-correspondence> "${CPPL_REPLAY_CHECKER}"
                    $<TARGET_FILE:cppl-coq-replay> "${mode}" "${CPPL_TEST_WORK}/formal_coq_resource_${mode}")
        set_tests_properties(formal_coq_resource_${mode} PROPERTIES LABELS "formal;kernel;differential"
            TIMEOUT ${CPPL_TEST_TIMEOUT})
    endforeach()
endif()

# The reference resource checker, extracted from the Rocq model, decides every
# certificate the native checker decides for the memory-safety fixtures
# (TRUST.md TCB-RES-005). A disagreement fails; none is waived.
if(CPPL_BUILD_COQ_REPLAY)
    include("${CMAKE_SOURCE_DIR}/resource/reference/reference.cmake")
endif()

cppl_claim_test_memory()
