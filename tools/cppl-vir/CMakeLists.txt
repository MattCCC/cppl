# The wire codec is also the fuzz target's entry point. Keep the existing
# compiler independent of both this transport and its command line.
add_library(cppl_vir_wire STATIC wire.cpp module.cpp expressions.cpp)
target_include_directories(cppl_vir_wire PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}"
    PRIVATE "${CMAKE_BINARY_DIR}/generated")
add_dependencies(cppl_vir_wire cppl_verifier_semantics)
target_link_libraries(cppl_vir_wire PUBLIC cppl_vir cppl_json cppl_source
    PRIVATE cppl_kernel cppl_project_options)
cppl_check_headers(cppl_vir_wire)

add_executable(cppl-vir main.cpp verify.cpp native.cpp cppl.cpp)
# Reuse the driver's evidence recorder and independent inventory gate.
target_include_directories(cppl-vir PRIVATE "${PROJECT_SOURCE_DIR}/compiler/driver/src" "${CMAKE_BINARY_DIR}/generated")
target_include_directories(cppl-vir PRIVATE "${PROJECT_SOURCE_DIR}/clang/src")
target_link_libraries(cppl-vir PRIVATE cppl_vir_wire cppl_vir_archive cppl_driver LibClang::LibClang cppl_project_options)
set_target_properties(cppl-vir PROPERTIES BUILD_RPATH "${LibClang_LIBRARY_DIR}" INSTALL_RPATH "${LibClang_LIBRARY_DIR}")
add_dependencies(cppl-vir cppl_verifier_semantics)

include(GNUInstallDirs)
install(TARGETS cppl-vir RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}")
install(DIRECTORY schema DESTINATION "${CMAKE_INSTALL_DATADIR}/cppl/vir")
