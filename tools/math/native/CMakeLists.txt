cmake_minimum_required(VERSION 3.20)
project(cppl_math_import LANGUAGES CXX)
find_package(ZLIB REQUIRED)
find_package(Threads REQUIRED)
get_filename_component(root "${CMAKE_CURRENT_SOURCE_DIR}/../../.." ABSOLUTE)
add_executable(cppl-math-import
    rank.cpp
    screen.cpp
    words.cpp
    parse.cpp shortlist.cpp signature.cpp collection.cpp
    history.cpp curate.cpp
    schema.cpp scan.cpp release.cpp general.cpp general_scan.cpp general_models.cpp
    general_naturals.cpp general_sets.cpp general_functions.cpp general_collections.cpp general_lists.cpp
    "${root}/compiler/driver/src/math_parser.cpp"
    terms.cpp proof_pages.cpp general_results.cpp correspond.cpp typed_review.cpp
    details.cpp select.cpp
    main.cpp io.cpp law.cpp emit.cpp surface.cpp build.cpp
    "${root}/src/json/src/json.cpp"
    "${root}/compiler/source/src/digest.cpp")
target_compile_features(cppl-math-import PRIVATE cxx_std_20)
target_compile_options(cppl-math-import PRIVATE -Wall -Wextra -Wpedantic)
target_include_directories(cppl-math-import PRIVATE "${root}/src/json/include" "${root}/compiler/source/include")
target_link_libraries(cppl-math-import PRIVATE ZLIB::ZLIB Threads::Threads)

set(driver "${root}/compiler/driver/src")
target_include_directories(cppl-math-import PRIVATE "${driver}")
add_executable(cppl-math-lower
    ../ports/lower.cpp
    "${driver}/math_parser.cpp" "${driver}/math_elaboration.cpp" "${driver}/math_expressions.cpp" "${driver}/math_general.cpp"
    "${driver}/math_inductive.cpp" "${driver}/math_dependent.cpp" "${driver}/math_quotient.cpp")
target_compile_features(cppl-math-lower PRIVATE cxx_std_20)
target_compile_options(cppl-math-lower PRIVATE -Wall -Wextra -Wpedantic)
