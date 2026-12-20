# CPack runs this with CMAKE_INSTALL_PREFIX set to a fresh staging directory.
cmake_minimum_required(VERSION 3.20)
find_program(git NAMES git REQUIRED)
get_filename_component(root "${CMAKE_CURRENT_LIST_DIR}/.." ABSOLUTE)
execute_process(COMMAND "${git}" rev-parse --show-toplevel
    WORKING_DIRECTORY "${root}" OUTPUT_VARIABLE checkout
    OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
if(NOT checkout STREQUAL root)
    message(FATAL_ERROR "Source packaging requires a C++L checkout")
endif()
execute_process(COMMAND "${git}" rev-parse --verify "HEAD^{commit}"
    WORKING_DIRECTORY "${root}" OUTPUT_VARIABLE revision
    OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${git}" ls-tree --name-only "${revision}" -- NOTICE.md
    WORKING_DIRECTORY "${root}" OUTPUT_VARIABLE notice
    OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
set(archive "${CMAKE_INSTALL_PREFIX}/cppl-source.tar")
execute_process(COMMAND "${git}" archive --format=tar "--output=${archive}" "${revision}" --
    .agents/skills .clang-format .clang-tidy .clangd .editorconfig .github .gitignore
    ACKNOWLEDGEMENTS.md AGENTS.md CHANGELOG.md CITATION.cff CLAUDE.md
    CMakeLists.txt CMakePresets.json CODEOWNERS CODE_OF_CONDUCT.md CONTRIBUTING.md
    LICENSE.md ${notice} README.md SECURITY.md llms.txt
    ai clang cmake compiler docker docs editors formal kernel resource scripts
    skills src stdlib tests tools vir website
    ":(exclude)docs/local" ":(exclude,glob)**/.env" ":(exclude,glob)**/.env.*"
    WORKING_DIRECTORY "${root}" COMMAND_ERROR_IS_FATAL ANY)
file(ARCHIVE_EXTRACT INPUT "${archive}" DESTINATION "${CMAKE_INSTALL_PREFIX}")
file(REMOVE "${archive}")
