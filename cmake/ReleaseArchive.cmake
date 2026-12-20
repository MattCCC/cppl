# CPack reads this once per generator, in the packaging process. Keep the
# timestamps of both the tar entries and the gzip header independent of the
# staging directory, the clock and the builder's environment. Compilation and
# the source revision recorded by the tools are unaffected.
# CPack otherwise recursively copies the entire working directory for
# package_source, including ignored files. Stage only a committed source tree.
if(CPACK_PACKAGE_FILE_NAME STREQUAL CPACK_SOURCE_PACKAGE_FILE_NAME)
    set(CPACK_INSTALLED_DIRECTORIES "")
    set(CPACK_INSTALL_SCRIPTS "${CMAKE_CURRENT_LIST_DIR}/SourceArchive.cmake")
endif()

if(CPACK_GENERATOR STREQUAL "TGZ")
    set(ENV{SOURCE_DATE_EPOCH} "0")
    # CPack 4.3 and later can also normalize the archive's owner.
    set(CPACK_ARCHIVE_UID 0)
    set(CPACK_ARCHIVE_GID 0)
endif()
