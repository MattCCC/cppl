cmake_minimum_required(VERSION 3.20)
project(cppl_math_import LANGUAGES CXX)
find_package(ZLIB REQUIRED)
find_package(Threads REQUIRED)
get_filename_component(root "${CMAKE_CURRENT_SOURCE_DIR}/../../.." ABSOLUTE)
add_executable(cppl-math-import
    main.cpp io.cpp law.cpp emit.cpp surface.cpp build.cpp
    "${root}/src/json/src/json.cpp"
    "${root}/compiler/source/src/digest.cpp")
target_compile_features(cppl-math-import PRIVATE cxx_std_20)
target_compile_options(cppl-math-import PRIVATE -Wall -Wextra -Wpedantic)
target_include_directories(cppl-math-import PRIVATE "${root}/src/json/include" "${root}/compiler/source/include")
target_link_libraries(cppl-math-import PRIVATE ZLIB::ZLIB Threads::Threads)
