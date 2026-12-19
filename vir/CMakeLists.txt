# The Verification IR: proof-relevant meaning derived from resolved C++
# semantics.
#
# VIR depends on source provenance and nothing else. It must not depend on the
# kernel (the kernel is the authority above it), on Clang, or on any editor or
# diagnostic presentation layer (ARCHITECTURE.md 16, 95).
add_library(cppl_vir STATIC
    src/structure.cpp
    src/vir.cpp)

target_include_directories(cppl_vir PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_vir
    PUBLIC cppl_source
    PRIVATE cppl_project_options)

add_library(cppl::vir ALIAS cppl_vir)

# Only archive users build the codec. The ordinary compiler has no dependency
# on serialization and no extra work on the verification path.
add_library(cppl_vir_archive STATIC src/archive.cpp)
target_link_libraries(cppl_vir_archive PUBLIC cppl_vir PRIVATE cppl_project_options)
add_library(cppl::vir_archive ALIAS cppl_vir_archive)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_vir)
