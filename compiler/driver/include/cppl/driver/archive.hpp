#pragma once

// A static library read member by member (SPEC.md BIND-002, RFC 0032
// CLI-030), so that a library's verification interface can be checked against
// each object the archive holds. Every archive format a native toolchain
// writes shares one layout: `!<arch>\n`, then each member as a 60-byte header
// and its content, padded to an even offset. They differ in where a long name
// is kept: GNU and COFF archives keep long names in a table of names, `//`,
// and name a member `/<offset>` into it; BSD archives name a member
// `#1/<length>` and put the name before its content. Each keeps an index of
// symbols ahead of its members (`/`, `/SYM64/`, `__.SYMDEF`), and a COFF
// archive two. Those tables are read past only ahead of the first member, so
// no member is passed over as one.

#include "cppl/source/digest.hpp"

#include <expected>
#include <filesystem>
#include <string>
#include <vector>

namespace cppl::driver {

// A member of a static library, as the archive holds it.
struct ArchiveMember {
    std::string name;           // as the archive names it; any bytes, so display it escaped
    source::Digest digest;      // of its content
    std::filesystem::path copy; // its content, written apart, so its symbols are read from the bytes digested
};

// A static library read in one pass: the digest of the whole file, and every
// member that is not one of the tables an archive keeps of its symbols or of
// its members' names, in order.
struct ArchiveContent {
    source::Digest digest;
    std::vector<ArchiveMember> members;
};

// Reads `archive`, writing each member's content to its own file in
// `directory`, which exists. Refused, with the reason, when the file is not one
// such archive read whole: a header, name or table that cannot be read, a
// table after a member, or a member cut short.
[[nodiscard]] std::expected<ArchiveContent, std::string> read_archive(const std::filesystem::path& archive,
                                                                      const std::filesystem::path& directory);

} // namespace cppl::driver
