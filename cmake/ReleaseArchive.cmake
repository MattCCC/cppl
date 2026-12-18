# CPack reads this once per generator, in the packaging process. Keep the
# timestamps of both the tar entries and the gzip header independent of the
# staging directory, the clock and the builder's environment. Compilation and
# the source revision recorded by the tools are unaffected.
if(CPACK_GENERATOR STREQUAL "TGZ")
    set(ENV{SOURCE_DATE_EPOCH} "0")
    # CPack 4.3 and later can also normalize the archive's owner.
    set(CPACK_ARCHIVE_UID 0)
    set(CPACK_ARCHIVE_GID 0)
endif()
