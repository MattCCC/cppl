# The offline executables have their own build in native/. Keep their
# declaration types in the main header checks without requiring zlib.
add_library(cppl_math_types INTERFACE)
target_link_libraries(cppl_math_types INTERFACE cppl_json)
target_compile_features(cppl_math_types INTERFACE cxx_std_20)
cppl_check_headers(cppl_math_types native families/models)
