cmake_minimum_required(VERSION 3.25)
project(cppl_application LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

# CMake takes cppl for the Clang it runs. Any other compiler would accept a
# source without C++L in it and verify nothing.
execute_process(
    COMMAND "${CMAKE_CXX_COMPILER}" --cppl-version
    RESULT_VARIABLE cppl_status
    OUTPUT_VARIABLE cppl_version
    ERROR_QUIET)
if(NOT cppl_status EQUAL 0 OR NOT cppl_version MATCHES "^C\\+\\+L compiler:")
    message(FATAL_ERROR "Configure a new build directory with -DCMAKE_CXX_COMPILER=/absolute/path/to/cppl")
endif()

# cppl verifies each source it compiles and builds nothing from one it refuses.
add_executable(application main.cpp)

enable_testing()

# That main.cpp verifies does not show that `withdraw` was proven: without its
# contract it would verify too. This names the proof the application needs.
add_test(NAME withdraw_is_proven
         COMMAND "${CMAKE_COMMAND}" "-DCPPL=${CMAKE_CXX_COMPILER}" "-DSOURCE=${CMAKE_CURRENT_SOURCE_DIR}/main.cpp"
                 -DSUBJECT=withdraw -P "${CMAKE_CURRENT_SOURCE_DIR}/verify.cmake")
add_test(NAME valid_input
         COMMAND "${CMAKE_COMMAND}" "-DAPP=$<TARGET_FILE:application>" -DINPUT=valid -DEXPECTED_EXIT=0
                 -DEXPECTED_OUTPUT=7 -P "${CMAKE_CURRENT_SOURCE_DIR}/check-runtime.cmake")
add_test(NAME invalid_input
         COMMAND "${CMAKE_COMMAND}" "-DAPP=$<TARGET_FILE:application>" -DINPUT=invalid -DEXPECTED_EXIT=1
                 -DEXPECTED_OUTPUT=rejected -P "${CMAKE_CURRENT_SOURCE_DIR}/check-runtime.cmake")
set_tests_properties(withdraw_is_proven valid_input invalid_input PROPERTIES TIMEOUT 60)
