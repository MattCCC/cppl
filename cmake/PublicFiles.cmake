# Install only named data files and preserve their relative paths. Recheck
# at install time, including CPack, in case the checkout changed since configure.
function(cppl_public_files base destination)
    foreach(relative IN LISTS ARGN)
        set(source "${base}/${relative}")
        cmake_path(GET relative PARENT_PATH folder)
        install(CODE "
            file(REAL_PATH \"${source}\" resolved)
            if(NOT resolved STREQUAL \"${source}\" OR IS_DIRECTORY \"${source}\")
                message(FATAL_ERROR \"Expected a regular release file: ${source}\")
            endif()")
        install(FILES "${source}" DESTINATION "${destination}/${folder}")
    endforeach()
endfunction()
