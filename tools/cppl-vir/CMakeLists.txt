# The wire codec is also the fuzz target's entry point. Keep the existing
# compiler independent of both this transport and its command line.
add_library(cppl_vir_wire STATIC wire.cpp module.cpp expressions.cpp loop.cpp)
target_include_directories(cppl_vir_wire PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}"
    PRIVATE "${CMAKE_BINARY_DIR}/generated")
add_dependencies(cppl_vir_wire cppl_verifier_semantics)
target_link_libraries(cppl_vir_wire PUBLIC cppl_vir cppl_json cppl_source
    PRIVATE cppl_kernel cppl_project_options)
cppl_check_headers(cppl_vir_wire)

add_executable(cppl-vir main.cpp verify.cpp resources.cpp)
target_include_directories(cppl-vir PRIVATE "${CMAKE_BINARY_DIR}/generated")
target_link_libraries(cppl-vir PRIVATE cppl_vir_wire cppl_vir_archive cppl_automation cppl_evidence_record
    cppl_project_options)
add_dependencies(cppl-vir cppl_verifier_semantics)

if(NOT CPPL_VIR_ONLY)
    target_compile_definitions(cppl-vir PRIVATE CPPL_VIR_SOURCE_ADAPTERS=1)
    target_sources(cppl-vir PRIVATE native.cpp cppl.cpp)
    target_include_directories(cppl-vir PRIVATE "${PROJECT_SOURCE_DIR}/clang/src")
    target_link_libraries(cppl-vir PRIVATE cppl_analysis cppl_clang cppl_elaboration cppl_frontend LibClang::LibClang)
    set_target_properties(cppl-vir PROPERTIES BUILD_RPATH "${LibClang_LIBRARY_DIR}" INSTALL_RPATH "${LibClang_LIBRARY_DIR}")
endif()

include(GNUInstallDirs)
install(TARGETS cppl-vir RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}")
install(DIRECTORY schema DESTINATION "${CMAKE_INSTALL_DATADIR}/cppl/vir")

if(CPPL_VIR_ONLY AND CPPL_BUILD_TESTS)
    foreach(unwanted LibClang::LibClang cppl_clang cppl_frontend cppl_elaboration cppl_analysis cppl_driver)
        if(TARGET ${unwanted})
            message(FATAL_ERROR "Unexpected source dependency in the standalone verifier: ${unwanted}")
        endif()
    endforeach()
    add_test(NAME vir_standalone
        COMMAND "${CMAKE_COMMAND}" "-DVIR=$<TARGET_FILE:cppl-vir>" "-DRECHECK=$<TARGET_FILE:cppl-recheck>"
                "-DROOT=${PROJECT_SOURCE_DIR}" -P "${CMAKE_CURRENT_SOURCE_DIR}/standalone.cmake")
endif()
