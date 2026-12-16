# Fails unless the contract of SUBJECT is proven and nothing in SOURCE is left
# trusted or unresolved.
execute_process(
    COMMAND "${CPPL}" prove -std=c++20 "${SOURCE}"
    RESULT_VARIABLE status
    OUTPUT_VARIABLE verdicts
    ERROR_VARIABLE errors
    TIMEOUT 60)
message("${verdicts}${errors}")
if(NOT status EQUAL 0 OR NOT verdicts MATCHES ": PROVEN function contract '${SUBJECT}'"
   OR verdicts MATCHES ": (UNRESOLVED|TRUSTED) ")
    message(FATAL_ERROR "The contract of '${SUBJECT}' is not proven")
endif()
