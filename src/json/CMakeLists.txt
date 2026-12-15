# JSON values, a parser of untrusted text and a serializer, for the tools that
# speak JSON. A leaf library, outside the compiler and the proof kernel.
add_library(cppl_json STATIC
    src/json.cpp)

target_include_directories(cppl_json PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)

target_link_libraries(cppl_json PRIVATE cppl_project_options)

target_compile_features(cppl_json PUBLIC cxx_std_20)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_json)
