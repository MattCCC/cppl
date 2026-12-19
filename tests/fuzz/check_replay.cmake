# A nonzero process status alone could be a crash or a missing executable.
# Require the intended exit code and diagnostic for every refusal.
function(check status pattern)
    execute_process(COMMAND "${RUNNER}" ${ARGN}
                    RESULT_VARIABLE result OUTPUT_VARIABLE out ERROR_VARIABLE err
                    TIMEOUT 30)
    if(NOT "${result}" STREQUAL "${status}" OR NOT "${out}${err}" MATCHES "${pattern}")
        message(FATAL_ERROR "${ARGN} returned ${result}, expected ${status} and '${pattern}': ${out}${err}")
    endif()
endfunction()

file(MAKE_DIRECTORY "${WORK}/valid" "${WORK}/empty" "${WORK}/nested/child" "${WORK}/large")
string(REPEAT "x" ${LIMIT} maximum)
file(WRITE "${WORK}/valid/max" "${maximum}")
file(WRITE "${WORK}/valid/empty" "")
file(WRITE "${WORK}/large/over" "${maximum}x")
check(0 "empty\n[^\n]*max\nreplayed 2 inputs" "${WORK}/valid")
check(2 "expected a corpus directory")
check(2 "expected a corpus directory" "${WORK}/missing")
check(2 "no inputs to replay" "${WORK}/valid" "${WORK}/empty")
check(2 "expected a regular corpus file" "${WORK}/nested")
check(2 "up to ${LIMIT} bytes" "${WORK}/large")
if(UNIX)
    file(MAKE_DIRECTORY "${WORK}/linked")
    file(CREATE_LINK "${WORK}/valid/max" "${WORK}/linked/seed" SYMBOLIC)
    check(2 "expected a regular corpus file" "${WORK}/linked")
endif()
