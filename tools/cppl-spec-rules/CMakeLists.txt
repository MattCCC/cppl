add_library(cppl_grammar OBJECT grammar.cpp)
target_link_libraries(cppl_grammar PRIVATE cppl_project_options)
target_compile_features(cppl_grammar PRIVATE cxx_std_20)
cppl_check_headers(cppl_grammar)

add_executable(cppl-spec-rules main.cpp)
target_link_libraries(cppl-spec-rules PRIVATE cppl_project_options cppl_grammar)

target_compile_features(cppl-spec-rules PRIVATE cxx_std_20)
