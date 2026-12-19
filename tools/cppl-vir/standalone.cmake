# SPEC: LAW-007, TUBOUND-005, PROOF-002, VERIFIED-001
# Run from CTest or pass a separate producer built with the source adapters.
if(NOT DEFINED PRODUCER)
    set(PRODUCER "${VIR}")
endif()
set(seed "${ROOT}/tests/fuzz/corpus/vir_wire/valid")
set(package "${CMAKE_CURRENT_BINARY_DIR}/provider.pack")
set(request "${CMAKE_CURRENT_BINARY_DIR}/consumer.json")
set(evidence "${CMAKE_CURRENT_BINARY_DIR}/consumer.evidence")

execute_process(COMMAND "${VIR}" --help OUTPUT_VARIABLE help COMMAND_ERROR_IS_FATAL ANY)
if(help MATCHES "lower-|archive-cppl")
    message(FATAL_ERROR "The standalone verifier advertised a source adapter")
endif()
execute_process(COMMAND "${VIR}" lower-cppl algebra.cpp algebra
    INPUT_FILE "${ROOT}/tools/cppl-vir/examples/algebra.cpp" OUTPUT_VARIABLE error RESULT_VARIABLE rc)
if(NOT rc EQUAL 1 OR NOT error MATCHES "unknown command")
    message(FATAL_ERROR "Unexpected source command result: ${error}")
endif()

execute_process(COMMAND "${PRODUCER}" pack INPUT_FILE "${seed}" OUTPUT_FILE "${package}" COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${VIR}" pack INPUT_FILE "${seed}" OUTPUT_VARIABLE local COMMAND_ERROR_IS_FATAL ANY)
file(READ "${package}" provider)
if(NOT provider STREQUAL local)
    message(FATAL_ERROR "Producer and consumer disagree about the portable package")
endif()
string(JSON pin GET "${provider}" digest)
file(READ "${ROOT}/tests/fixtures/vir/consumer.json" template)
string(REPLACE "PACKAGE_DIGEST" "${pin}" client "${template}")
file(WRITE "${request}" "${client}")
execute_process(COMMAND "${VIR}" verify --import "${package}" INPUT_FILE "${request}" OUTPUT_VARIABLE report
    COMMAND_ERROR_IS_FATAL ANY)
string(JSON ok GET "${report}" success)
string(JSON correspondence GET "${report}" sourceCorrespondence)
if(NOT ok OR NOT correspondence STREQUAL "UNVERIFIED" OR NOT report MATCHES "portable portable/sum_commutes"
    OR NOT report MATCHES "portable/identity")
    message(FATAL_ERROR "Missing Law, contract or correspondence boundary: ${report}")
endif()
execute_process(COMMAND "${VIR}" evidence --import "${package}" INPUT_FILE "${request}" OUTPUT_FILE "${evidence}"
    COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${RECHECK}" "${evidence}" COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${VIR}" capabilities OUTPUT_VARIABLE info COMMAND_ERROR_IS_FATAL ANY)
string(JSON adapters LENGTH "${info}" sourceAdapters)
if(NOT adapters EQUAL 0)
    message(FATAL_ERROR "Standalone build reported source adapters")
endif()
execute_process(COMMAND "${CMAKE_COMMAND}" "-DVIR=${VIR}" "-DEVIDENCE=${evidence}"
    "-DOUT=${CMAKE_CURRENT_BINARY_DIR}" -P "${CMAKE_CURRENT_LIST_DIR}/examples/resource.cmake"
    COMMAND_ERROR_IS_FATAL ANY)
string(REPLACE "prove-defined" "ignore-undefined" invalid "${client}")
file(WRITE "${request}" "${invalid}")
execute_process(COMMAND "${VIR}" verify --import "${package}" INPUT_FILE "${request}" OUTPUT_VARIABLE error
    RESULT_VARIABLE rc)
if(NOT rc EQUAL 1 OR NOT error MATCHES "unsupported or incomplete semantics" OR error MATCHES "PROVEN")
    message(FATAL_ERROR "The consumer failed to reject incompatible semantics: ${error}")
endif()
