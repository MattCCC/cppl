# Run a disposable CTest project. In verbose mode the command line echoes
# the reports as well as printing them on the test's own output lines.
set(first "quantifier-work independent domains=4 assignments=4 charged=131072")
set(second "quantifier-work last-incomplete domains=4 assignments=14 charged=131071")
set(third "quantifier-work dependent domains=2 assignments=152 charged=272")
set(valid "${first}\n${second}\n${third}")
set(history "${work}/proof-performance.tsv")

function(check_history case test command expected)
    if(EXISTS "${history}")
        file(READ "${history}" before)
    else()
        set(before "")
    endif()
    file(WRITE "${work}/CTestTestfile.cmake"
         "add_test(${test} \"${CMAKE_COMMAND}\" -E ${command})\n")
    execute_process(COMMAND "${CMAKE_COMMAND}" "-Dbuild=${work}" -Dconfig=Release
                    "-Dbinary=${CMAKE_COMMAND}" -Dcompiler=fixture -Dplatform=fixture
                    -P "${CMAKE_CURRENT_LIST_DIR}/proof_history.cmake"
                    OUTPUT_VARIABLE out ERROR_VARIABLE err RESULT_VARIABLE result)
    file(READ "${history}" after)
    if(expected)
        if(NOT result STREQUAL "0" OR after STREQUAL before)
            message(FATAL_ERROR "${case} did not record work: ${out}\n${err}")
        endif()
    elseif(result STREQUAL "0" OR NOT before STREQUAL after)
        message(FATAL_ERROR "${case} accepted or changed history: ${out}\n${err}")
    endif()
endfunction()

set(oracle kernel_model_oracle_test)
check_history(valid ${oracle} "echo \"${valid}\"" TRUE)
check_history(missing ${oracle} "echo \"${first}\n${third}\"" FALSE)
check_history(duplicate ${oracle} "echo \"${first}\n${first}\n${third}\"" FALSE)
check_history(extra ${oracle} "echo \"${valid}\n${third}\"" FALSE)
check_history(malformed ${oracle} "echo \"${valid}x\"" FALSE)
check_history(failed ${oracle} false FALSE)
check_history(empty unrelated "echo \"${valid}\"" FALSE)
check_history(repeat ${oracle} "echo \"${valid}\"" TRUE)
file(STRINGS "${history}" rows)
list(LENGTH rows count)
if(NOT count EQUAL 7)
    message(FATAL_ERROR "Expected one header and two sets of work counts")
endif()
