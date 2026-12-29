# cmake/DebugInformation.cmake
#
# Where the debug information of an ELF build is kept.
#
# The compiler records the digest of its own executable in every verification
# interface and trust report it writes (TRUST.md TCB-VERSION-004), so each such
# compile reads that executable once. An ELF executable linked with its debug
# information is some fifty times the size of the program in it, and a compile
# that takes a tenth of a second then takes several: a test that compiles a few
# hundred units passes its time limit on that alone.
#
#   cppl_split_debug_information()
#
# Debug information is written beside each object file (`-gsplit-dwarf`), where
# a debugger and a symbolizer find it, and the executables hold the program,
# its line table and a reference to the rest. A build without debug information
# is not changed, and neither is a target that is not ELF: Mach-O and PE
# executables never held it.
#
# GCC still leaves an index of every name in the executable at its full debug
# level, which is most of what was there. The ci-* presets that build on Linux
# therefore ask for the level a backtrace needs (`-g1`), and with it an
# executable is about the size of its program under either compiler.
#
# CPPL_SPLIT_DEBUG_INFO=OFF links debug information into the executables.

include_guard(GLOBAL)

function(cppl_split_debug_information)
    set(CPPL_DEBUG_INFORMATION "linked" PARENT_SCOPE)

    if(NOT CPPL_SPLIT_DEBUG_INFO)
        return()
    endif()

    if(MSVC OR APPLE OR NOT CMAKE_SYSTEM_NAME STREQUAL "Linux")
        return()
    endif()

    if(NOT CMAKE_CXX_COMPILER_ID MATCHES "^(Clang|GNU)$")
        return()
    endif()

    include(CheckCXXCompilerFlag)
    check_cxx_compiler_flag("-gsplit-dwarf" CPPL_HAVE_SPLIT_DWARF)

    if(CPPL_HAVE_SPLIT_DWARF)
        add_compile_options(-gsplit-dwarf)
        set(CPPL_DEBUG_INFORMATION "split" PARENT_SCOPE)
    endif()
endfunction()
