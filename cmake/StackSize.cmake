# The stack of the executables on Windows.
#
# The compiler lowers a verified body by recursion, and its limits on a body
# (128 statements on a path) are set for the stack a first thread has on Linux
# and macOS: 8 MiB. Windows gives the first thread what the executable's header
# asks for, 1 MiB when nothing is said, and a thread started later takes the
# same size. A body of some 25 statements passes 1 MiB, so without this the
# compiler and the language server would end on bodies the other platforms
# take (docs/ARCHITECTURE.md ARCH-LSP-011).
#
# The size is reserved address space; pages are committed as they are touched.
#
# cppl_set_executable_stack() asks for 8 MiB in every executable defined after
# it is called and sets CPPL_EXECUTABLE_STACK to what was done: "8 MiB" or
# "the platform's".
function(cppl_set_executable_stack)
    set(CPPL_EXECUTABLE_STACK "the platform's" PARENT_SCOPE)

    if(NOT WIN32)
        return()
    endif()

    set(is_executable "$<STREQUAL:$<TARGET_PROPERTY:TYPE>,EXECUTABLE>")
    if(MSVC)
        add_link_options("$<${is_executable}:/STACK:8388608>")
    else()
        add_link_options("$<${is_executable}:LINKER:--stack,8388608>")
    endif()
    set(CPPL_EXECUTABLE_STACK "8 MiB" PARENT_SCOPE)
endfunction()
