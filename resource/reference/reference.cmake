# The reference resource checker (TRUST.md TCB-RES-005): the procedure of the
# Rocq model, extracted and linked with a reader of resource-check records, and
# the test that gives it the certificates of the memory-safety fixtures.
# Included by tests/formal/CMakeLists.txt where CPPL_BUILD_COQ_REPLAY is on.
#
# It is built after the refinement checker and in that checker's model
# directory, so one model build serves the three extractions and no two of
# them compile the model at once.
set(CPPL_RESOURCE_CHECKER "${CMAKE_BINARY_DIR}/bin/cppl-resource-checker${CMAKE_EXECUTABLE_SUFFIX}"
    CACHE INTERNAL "Path to the extracted reference resource checker" FORCE)
file(GLOB resource_reference_model CONFIGURE_DEPENDS "${CMAKE_SOURCE_DIR}/formal/rocq/*.v")
add_custom_command(OUTPUT "${CPPL_RESOURCE_CHECKER}"
    COMMAND ${CMAKE_COMMAND} -E env "ROCQ=${CPPL_ROCQ_EXECUTABLE}" "OCAMLFIND=${CPPL_ROCQ_OCAMLFIND}"
            sh "${CMAKE_SOURCE_DIR}/resource/reference/build.sh" "${CMAKE_BINARY_DIR}/resource-reference"
            "${CPPL_RESOURCE_CHECKER}" "${CPPL_REPLAY_MODEL_DIR}"
    DEPENDS cppl-refinement-checker-build ${resource_reference_model}
            "${CMAKE_SOURCE_DIR}/resource/reference/build.sh"
            "${CMAKE_SOURCE_DIR}/resource/reference/ExtractResourceReference.v"
            "${CMAKE_SOURCE_DIR}/resource/reference/reference_driver.ml"
            "${CMAKE_SOURCE_DIR}/tools/formal/replay_limits.ml"
            "${CMAKE_SOURCE_DIR}/tools/formal/check.sh"
    VERBATIM USES_TERMINAL)
add_custom_target(cppl-resource-checker-build ALL DEPENDS "${CPPL_RESOURCE_CHECKER}")
add_dependencies(coq-replay-tests cppl-resource-checker-build)

add_test(NAME formal_resource_reference
    COMMAND ${CPPL_BOUNDED_PREFIX} bash "${CPPL_SCRATCH}" "${CPPL_TEST_WORK}/formal_resource_reference"
            bash "${CMAKE_SOURCE_DIR}/tests/formal/resource-reference.sh" $<TARGET_FILE:cppl>
            "${CPPL_RESOURCE_CHECKER}" "${CMAKE_SOURCE_DIR}" "${CPPL_TEST_WORK}/formal_resource_reference")
set_tests_properties(formal_resource_reference PROPERTIES LABELS "formal;resource;differential"
    TIMEOUT ${CPPL_TEST_TIMEOUT})
