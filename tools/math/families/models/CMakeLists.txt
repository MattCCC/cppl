cmake_minimum_required(VERSION 3.20)
project(cppl_collection_tests LANGUAGES CXX)
find_package(ZLIB REQUIRED)
get_filename_component(root "${CMAKE_CURRENT_SOURCE_DIR}/../../../.." ABSOLUTE)
set(native "${root}/tools/math/native")
add_executable(collection-tests test.cpp predicates.cpp
    "${native}/general_collections.cpp" "${native}/general_sets.cpp" "${native}/general_functions.cpp"
    "${native}/general_lists.cpp"
    "${native}/law.cpp" "${native}/io.cpp"
    "${root}/src/json/src/json.cpp" "${root}/compiler/source/src/digest.cpp")
target_include_directories(collection-tests PRIVATE "${native}" "${root}/src/json/include" "${root}/compiler/source/include")
target_link_libraries(collection-tests PRIVATE ZLIB::ZLIB)
target_compile_features(collection-tests PRIVATE cxx_std_20)
target_compile_options(collection-tests PRIVATE -Wall -Wextra -Wpedantic -Wshadow -Wconversion -Wsign-conversion)
set_source_files_properties(test.cpp predicates.cpp "${native}/general_collections.cpp" "${native}/general_sets.cpp"
    "${native}/general_functions.cpp" "${native}/general_lists.cpp" PROPERTIES COMPILE_OPTIONS -Werror)
