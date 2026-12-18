# Incremental C++L builds with Ninja. Each rule runs the ordinary driver,
# including its interface checks. Only proof search is shared between rules.
include_guard(GLOBAL)

function(_cppl_toolchain command dependencies)
    if(NOT CPPL_COMPILER)
        find_program(CPPL_COMPILER NAMES cppl REQUIRED)
    endif()
    set(run "${CPPL_COMPILER}")
    set(tools "${CPPL_COMPILER}")
    if(CPPL_CLANG)
        list(APPEND run "--cppl-clang=${CPPL_CLANG}")
        list(APPEND tools "${CPPL_CLANG}")
    endif()
    set(${command} "${run}" PARENT_SCOPE)
    set(${dependencies} "${tools}" PARENT_SCOPE)
endfunction()

# Every consumed interface is also a file dependency. In particular a
# replacement in a grandparent must reach the client even if the middle
# unit's own contracts have precisely the same statements as before.
function(_cppl_imports units interfaces arguments objects providers)
    set(closure)
    foreach(unit IN LISTS units)
        get_target_property(included "${unit}" CPPL_PROVIDERS)
        if(NOT included)
            message(FATAL_ERROR "'${unit}' is not a verified unit")
        endif()
        list(APPEND closure ${included})
    endforeach()
    list(REMOVE_DUPLICATES closure)
    set(files)
    set(flags)
    set(inputs)
    foreach(provider IN LISTS closure)
        get_target_property(base "${provider}" CPPL_UNIT_BASE)
        list(APPEND files "${base}.cppli")
        list(APPEND flags "--cppl-import-interface=${base}.cppli")
        list(APPEND inputs "${base}.o")
    endforeach()
    set(${interfaces} "${files}" PARENT_SCOPE)
    set(${arguments} "${flags}" PARENT_SCOPE)
    set(${objects} "${inputs}" PARENT_SCOPE)
    set(${providers} "${closure}" PARENT_SCOPE)
endfunction()

function(cppl_add_verified_unit name source)
    cmake_parse_arguments(PARSE_ARGV 2 unit "" "" "IMPORTS;OPTIONS;DEPENDS")
    if(unit_UNPARSED_ARGUMENTS OR unit_KEYWORDS_MISSING_VALUES)
        message(FATAL_ERROR "Invalid verified unit arguments for ${name}")
    endif()
    _cppl_toolchain(driver tools)
    _cppl_imports("${unit_IMPORTS}" interfaces imports objects cppl_providers)
    get_filename_component(input "${source}" ABSOLUTE BASE_DIR "${CMAKE_CURRENT_SOURCE_DIR}")
    set(base "${CMAKE_CURRENT_BINARY_DIR}/cppl/${name}")
    set(store "${CMAKE_BINARY_DIR}/cppl/proofs")
    if(CPPL_PROOF_CACHE)
        set(store "${CPPL_PROOF_CACHE}")
    endif()
    add_custom_command(
        OUTPUT "${base}.o" "${base}.cppli" "${base}.json"
        COMMAND "${CMAKE_COMMAND}" -E make_directory "${CMAKE_CURRENT_BINARY_DIR}/cppl"
        COMMAND ${driver} ${unit_OPTIONS} ${imports}
                "--cppl-proof-cache=${store}" "--cppl-emit-interface=${base}.cppli"
                "--cppl-emit-trust-report=${base}.json"
                -MD -MF "${base}.d" -MQ "${base}.o" -c "${input}" -o "${base}.o"
        DEPENDS "${input}" ${tools} ${interfaces} ${unit_DEPENDS}
        DEPFILE "${base}.d"
        COMMENT "Verifying C++L unit ${name}"
        VERBATIM)
    add_custom_target("${name}" DEPENDS "${base}.o" "${base}.cppli" "${base}.json")
    list(APPEND cppl_providers "${name}")
    set_target_properties("${name}" PROPERTIES CPPL_UNIT_BASE "${base}" CPPL_PROVIDERS "${cppl_providers}")
endfunction()

function(cppl_add_verified_executable name)
    cmake_parse_arguments(PARSE_ARGV 1 program "" "" "UNITS;OPTIONS;DEPENDS")
    if(NOT program_UNITS OR program_UNPARSED_ARGUMENTS OR program_KEYWORDS_MISSING_VALUES)
        message(FATAL_ERROR "Expected verified UNITS for ${name}")
    endif()
    _cppl_toolchain(driver tools)
    _cppl_imports("${program_UNITS}" interfaces imports objects cppl_providers)
    set(exe "${CMAKE_CURRENT_BINARY_DIR}/cppl/${name}${CMAKE_EXECUTABLE_SUFFIX}")
    add_custom_command(
        OUTPUT "${exe}"
        COMMAND "${CMAKE_COMMAND}" -E make_directory "${CMAKE_CURRENT_BINARY_DIR}/cppl"
        COMMAND ${driver} ${program_OPTIONS} ${objects} ${imports} -o "${exe}"
        DEPENDS ${tools} ${objects} ${interfaces} ${program_DEPENDS}
        COMMENT "Checking C++L bindings and linking ${name}"
        VERBATIM)
    add_custom_target("${name}" ALL DEPENDS "${exe}")
endfunction()
