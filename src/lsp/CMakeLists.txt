add_library(cppl_lsp STATIC
    src/buffer_lint.cpp
    src/compile_commands.cpp
    src/compile_thread.cpp
    src/completion.cpp
    src/decomposition_view.cpp
    src/document.cpp
    src/document_structure.cpp
    src/editor_view.cpp
    src/hover.cpp
    src/linter.cpp
    src/position.cpp
    src/projected_file.cpp
    src/proof_names.cpp
    src/proof_state_view.cpp
    src/rename.cpp
    src/rename_check.cpp
    src/semantic_tokens.cpp
    src/server.cpp
    src/symbols.cpp
    src/transport.cpp
    src/transport_dispatch.cpp
    src/transport_editing.cpp
    src/transport_navigation.cpp
    src/transport_presentation.cpp
    src/uri.cpp
    src/workspace_index.cpp
    src/verification.cpp
    include/cppl/lsp/buffer_lint.hpp
    include/cppl/lsp/compile_commands.hpp
    include/cppl/lsp/compile_thread.hpp
    include/cppl/lsp/completion.hpp
    include/cppl/lsp/decomposition_view.hpp
    include/cppl/lsp/diagnostic_codes.hpp
    include/cppl/lsp/document.hpp
    include/cppl/lsp/editor_view.hpp
    include/cppl/lsp/hover.hpp
    include/cppl/lsp/linter.hpp
    include/cppl/lsp/position.hpp
    include/cppl/lsp/projected_file.hpp
    include/cppl/lsp/proof_names.hpp
    include/cppl/lsp/proof_state_view.hpp
    include/cppl/lsp/protocol.hpp
    include/cppl/lsp/rename.hpp
    include/cppl/lsp/rename_check.hpp
    include/cppl/lsp/semantic_tokens.hpp
    include/cppl/lsp/server.hpp
    include/cppl/lsp/symbols.hpp
    include/cppl/lsp/transport.hpp
    include/cppl/lsp/uri.hpp
    include/cppl/lsp/verification.hpp
    include/cppl/lsp/workspace_index.hpp
)

target_include_directories(cppl_lsp PUBLIC
    $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>
)

target_link_libraries(cppl_lsp PUBLIC
    cppl_clang
    cppl_lint
    cppl_frontend
    cppl_diagnostics
    cppl_source
    cppl_driver
    cppl_formatter
    cppl_json
)

target_link_libraries(cppl_lsp PRIVATE cppl_project_options)

# The Clang driver editor units are parsed with when none is configured, the
# same default the compile pipeline uses.
target_compile_definitions(cppl_lsp PRIVATE
    CPPL_DEFAULT_CLANG="${CPPL_DEFAULT_CLANG}")

target_compile_features(cppl_lsp PUBLIC cxx_std_20)

# Each header is analyzed on its own (cmake/HeaderChecks.cmake).
cppl_check_headers(cppl_lsp)
