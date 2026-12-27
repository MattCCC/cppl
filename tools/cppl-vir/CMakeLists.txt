# The wire codec is also the fuzz target's entry point. Keep the existing
# compiler independent of both this transport and its command line.
add_library(cppl_vir_wire STATIC wire.cpp module.cpp expressions.cpp loop.cpp sums.cpp control.cpp)

# Native compiler interfaces have no JSON decoder. Extend their semantic
# identity only for the interchange protocol. Both builds hash the same
# sources, independent of which source adapters were linked.
include("${PROJECT_SOURCE_DIR}/cmake/VerifierSemanticsSources.cmake")
cppl_component_sources("${PROJECT_SOURCE_DIR}" "src/json" profile_sources)
file(GLOB wire_sources CONFIGURE_DEPENDS RELATIVE "${PROJECT_SOURCE_DIR}"
    "${CMAKE_CURRENT_SOURCE_DIR}/sdk/c/cppl_vir.h"
    "${CMAKE_CURRENT_SOURCE_DIR}/*.hpp" "${CMAKE_CURRENT_SOURCE_DIR}/*.cpp"
    "${CMAKE_CURRENT_SOURCE_DIR}/schema/*.json" "${CMAKE_CURRENT_SOURCE_DIR}/CMakeLists.txt")
list(APPEND profile_sources ${wire_sources})
list(SORT profile_sources COMPARE STRING)
set(profile "cppl-vir-interchange-v1\n")
foreach(relative IN LISTS profile_sources)
    set(path "${PROJECT_SOURCE_DIR}/${relative}")
    set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${path}")
    file(READ "${path}" content)
    string(REPLACE "\r\n" "\n" content "${content}")
    string(SHA256 checksum "${content}")
    string(APPEND profile "${relative} ${checksum}\n")
endforeach()
string(SHA256 profile_digest "${profile}")
set_property(SOURCE wire.cpp APPEND PROPERTY COMPILE_DEFINITIONS "CPPL_VIR_PROFILE_DIGEST=\"${profile_digest}\"")

target_include_directories(cppl_vir_wire PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}"
    PRIVATE "${CMAKE_BINARY_DIR}/generated")
add_dependencies(cppl_vir_wire cppl_verifier_semantics)
target_link_libraries(cppl_vir_wire PUBLIC cppl_vir cppl_json cppl_source
    PRIVATE cppl_decomposition cppl_kernel cppl_project_options)
cppl_check_headers(cppl_vir_wire binding.hpp decode.hpp wire.hpp)

add_library(cppl_vir_service OBJECT verify.cpp resources.cpp resource_link.cpp goals.cpp library.cpp bundle.cpp service.cpp)
target_include_directories(cppl_vir_service PUBLIC "${CMAKE_BINARY_DIR}/generated")
target_link_libraries(cppl_vir_service PUBLIC cppl_vir_wire cppl_vir_archive cppl_automation cppl_evidence_record
    cppl_project_options)
add_dependencies(cppl_vir_service cppl_verifier_semantics)
cppl_check_headers(cppl_vir_service resource_link.hpp)
add_executable(cppl-vir main.cpp)
target_link_libraries(cppl-vir PRIVATE cppl_vir_service)
add_dependencies(cppl-vir cppl_verifier_semantics)

if(NOT CPPL_VIR_ONLY)
    target_compile_definitions(cppl_vir_service PRIVATE CPPL_VIR_SOURCE_ADAPTERS=1)
    target_compile_definitions(cppl-vir PRIVATE CPPL_VIR_SOURCE_ADAPTERS=1 CPPL_VIR_CLANG="${LibClang_CLANG_EXECUTABLE}")
    target_sources(cppl-vir PRIVATE native.cpp cppl.cpp binding.cpp)
    target_include_directories(cppl-vir PRIVATE "${PROJECT_SOURCE_DIR}/clang/src" "${PROJECT_SOURCE_DIR}/compiler/driver/src")
    target_link_libraries(cppl-vir PRIVATE cppl_driver)
    target_link_libraries(cppl-vir PRIVATE cppl_analysis cppl_clang cppl_elaboration cppl_frontend LibClang::LibClang)
    set_target_properties(cppl-vir PROPERTIES BUILD_RPATH "${LibClang_LIBRARY_DIR}" INSTALL_RPATH "${LibClang_LIBRARY_DIR}")
    if(CPPL_BUILD_TESTS)
        enable_testing()
        add_test(NAME vir_native_binding
            COMMAND "${CMAKE_COMMAND}" "-DVIR=$<TARGET_FILE:cppl-vir>" "-DCLANG=${LibClang_CLANG_EXECUTABLE}"
                    "-DOUT=${CMAKE_CURRENT_BINARY_DIR}/native-binding" -P "${CMAKE_CURRENT_SOURCE_DIR}/binding.cmake")
    endif()
endif()

include(GNUInstallDirs)
install(TARGETS cppl-vir RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}")
set(vir_files
    schema/archive-info.json
    schema/binding.json
    schema/bundle.json
    schema/capabilities.json
    schema/contracts.json
    schema/ffi.json
    schema/goals.json
    schema/graph.json
    schema/module.json
    schema/package.json
    schema/proven-goals.json
    schema/request.json
    schema/resource-exports.json
    schema/resource-graph.json
    schema/resource-link.json
    schema/resources.json
    schema/result.json
    schema/unit-result.json
    schema/unit.json
    sdk/README.md
    sdk/bench.ts
    sdk/c/cppl_vir.h
    sdk/c/submit.c
    sdk/c/symbols.map
    sdk/conformance.sh
    sdk/conformance.ts
    sdk/rust/Cargo.toml
    sdk/rust/examples/submit.rs
    sdk/rust/src/lib.rs
    sdk/typescript/libraries.ts
    sdk/typescript/vir.ts
)
cppl_public_files("${CMAKE_CURRENT_SOURCE_DIR}" "${CMAKE_INSTALL_DATADIR}/cppl/vir" ${vir_files})
if(CPPL_VIR_ONLY AND CMAKE_POSITION_INDEPENDENT_CODE)
    target_compile_definitions(cppl_vir_service PRIVATE CPPL_VIR_BUILD_DLL)
    add_library(cppl-vir-api SHARED)
    target_link_libraries(cppl-vir-api PRIVATE cppl_vir_service)
    set_target_properties(cppl-vir-api PROPERTIES OUTPUT_NAME cpplvir SOVERSION 1 VERSION 1.0.0)
    if(CMAKE_SYSTEM_NAME STREQUAL "Linux")
        target_link_options(cppl-vir-api PRIVATE "LINKER:--version-script=${CMAKE_CURRENT_SOURCE_DIR}/sdk/c/symbols.map")
        set_property(TARGET cppl-vir-api APPEND PROPERTY LINK_DEPENDS "${CMAKE_CURRENT_SOURCE_DIR}/sdk/c/symbols.map")
    endif()
    install(TARGETS cppl-vir-api)
    cppl_public_files("${CMAKE_CURRENT_SOURCE_DIR}/sdk/c" "${CMAKE_INSTALL_INCLUDEDIR}" cppl_vir.h)
endif()

if(CPPL_VIR_ONLY AND CPPL_BUILD_TESTS)
    foreach(unwanted LibClang::LibClang cppl_clang cppl_frontend cppl_elaboration cppl_analysis cppl_driver)
        if(TARGET ${unwanted})
            message(FATAL_ERROR "Unexpected source dependency in the standalone verifier: ${unwanted}")
        endif()
    endforeach()
    add_test(NAME vir_standalone
        COMMAND "${CMAKE_COMMAND}" "-DVIR=$<TARGET_FILE:cppl-vir>" "-DRECHECK=$<TARGET_FILE:cppl-recheck>"
                "-DROOT=${PROJECT_SOURCE_DIR}" -P "${CMAKE_CURRENT_SOURCE_DIR}/standalone.cmake")
    find_program(CPPL_VIR_BASH bash)
    if(CPPL_VIR_BASH AND UNIX)
        add_test(NAME vir_standalone_interchange
            COMMAND "${CMAKE_COMMAND}" -E env "CPPL_TOOL=$<TARGET_FILE:cppl-vir>"
                    "${CPPL_VIR_BASH}" "${PROJECT_SOURCE_DIR}/tests/support/bounded.sh"
                    "${CPPL_VIR_BASH}" "${PROJECT_SOURCE_DIR}/tests/e2e/vir_interchange.sh"
                    "$<TARGET_FILE:cppl-recheck>" "${PROJECT_SOURCE_DIR}/tests/fixtures"
                    "${CMAKE_CURRENT_BINARY_DIR}" --standalone)
        set_tests_properties(vir_standalone_interchange PROPERTIES LABELS "vir;script" TIMEOUT 180)
        if(TARGET cppl-vir-api AND CMAKE_SYSTEM_NAME STREQUAL "Linux")
            find_program(CPPL_VIR_CC NAMES cc clang gcc REQUIRED)
            add_test(NAME vir_standalone_sdk
                COMMAND "${CPPL_VIR_BASH}" "${PROJECT_SOURCE_DIR}/tests/support/bounded.sh"
                        "${CPPL_VIR_BASH}" "${CMAKE_CURRENT_SOURCE_DIR}/sdk/conformance.sh"
                        "$<TARGET_FILE:cppl-vir>" "$<TARGET_FILE_DIR:cppl-vir-api>"
                        "${CMAKE_CURRENT_BINARY_DIR}" "${CPPL_VIR_CC}")
            set_tests_properties(vir_standalone_sdk PROPERTIES LABELS "vir;script" TIMEOUT 180 SKIP_RETURN_CODE 77)
        endif()
    endif()
    set_tests_properties(vir_standalone PROPERTIES LABELS "vir;script" TIMEOUT 120)
endif()
