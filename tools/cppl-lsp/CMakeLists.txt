add_executable(cppl-lsp
    main.cpp
)

target_link_libraries(cppl-lsp PRIVATE
    cppl_lsp
    cppl_project_options
)

target_compile_features(cppl-lsp PRIVATE cxx_std_20)

# Local editor benchmark. The process memory counters are platform specific.
if(CMAKE_SYSTEM_NAME MATCHES "^(Linux|Darwin)$")
    add_executable(cppl-lsp-bench bench.cpp)
    target_link_libraries(cppl-lsp-bench PRIVATE cppl_lsp cppl_json cppl_project_options)
    target_compile_features(cppl-lsp-bench PRIVATE cxx_std_20)
endif()

target_compile_definitions(cppl-lsp PRIVATE CPPL_VERSION="${PROJECT_VERSION}")
