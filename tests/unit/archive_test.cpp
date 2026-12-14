// A static library read member by member (SPEC.md BIND-002, RFC 0032
// CLI-030): the GNU, BSD and COFF archive formats, with their long names and
// tables, and every archive that is not one read whole, refused.

#include "cppl/driver/archive.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <expected>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iterator>
#include <string>
#include <string_view>

namespace {

namespace d = cppl::driver;
namespace s = cppl::source;

// A member's 60-byte header: its name field, and its size.
std::string header(std::string_view name, std::size_t size) {
    std::string bytes(60, ' ');
    bytes.replace(0, name.size(), name);
    bytes.replace(16, 1, "0");
    bytes.replace(28, 1, "0");
    bytes.replace(34, 1, "0");
    bytes.replace(40, 3, "644");
    const std::string decimal = std::to_string(size);
    bytes.replace(48, decimal.size(), decimal);
    bytes.replace(58, 2, "`\n");
    return bytes;
}

// A member: its header, its content, and the padding to an even offset.
std::string member(std::string_view name, std::string_view content) {
    std::string bytes = header(name, content.size()) + std::string(content);
    if (content.size() % 2 == 1) {
        bytes += '\n';
    }
    return bytes;
}

// A BSD member, its name before its content.
std::string bsd_member(std::string_view name, std::string_view content) {
    return member("#1/" + std::to_string(name.size()), std::string(name) + std::string(content));
}

std::string file_text(const std::filesystem::path& path) {
    std::ifstream stream(path, std::ios::binary);
    return {std::istreambuf_iterator<char>(stream), std::istreambuf_iterator<char>()};
}

// Reads `bytes` written as an archive in a scratch directory of its own.
std::expected<d::ArchiveContent, std::string> read(const d::ScratchDirectory& scratch, const std::string& bytes) {
    const std::filesystem::path archive = scratch.path() / "library.a";
    {
        std::ofstream out(archive, std::ios::binary | std::ios::trunc);
        out << bytes;
    }
    const std::filesystem::path members = scratch.path() / "members";
    std::filesystem::create_directories(members);
    return d::read_archive(archive, members);
}

// The member is named `name`, holds `content` and was copied out whole.
void holds(const d::ArchiveMember& found, std::string_view name, std::string_view content) {
    CPPL_CHECK_EQ(found.name, std::string(name));
    CPPL_CHECK(found.digest == s::hash_bytes(content));
    CPPL_CHECK_EQ(file_text(found.copy), std::string(content));
}

} // namespace

CPPL_TEST(a_gnu_archive_names_its_members_short_and_from_its_table_of_names) {
    const d::ScratchDirectory scratch;
    CPPL_CHECK(!scratch.path().empty());
    const std::string bytes = "!<arch>\n" + member("/", std::string(4, '\0')) +
                              member("//", "a_member_with_a_long_name.o/\n") + member("short.o/", "odd") +
                              member("/0", "even");
    const auto content = read(scratch, bytes);
    CPPL_CHECK(content.has_value());
    CPPL_CHECK_EQ(content->members.size(), std::size_t{2});
    holds(content->members[0], "short.o", "odd");
    holds(content->members[1], "a_member_with_a_long_name.o", "even");
    CPPL_CHECK(content->digest == s::hash_bytes(bytes));
}

CPPL_TEST(a_bsd_archive_names_each_member_before_its_content) {
    const d::ScratchDirectory scratch;
    const std::string bytes = "!<arch>\n" + bsd_member(std::string("__.SYMDEF SORTED") + std::string(4, '\0'), "idx") +
                              bsd_member(std::string("long_name.o") + '\0', "content") + member("plain.o", "pl");
    const auto content = read(scratch, bytes);
    CPPL_CHECK(content.has_value());
    CPPL_CHECK_EQ(content->members.size(), std::size_t{2});
    holds(content->members[0], "long_name.o", "content");
    holds(content->members[1], "plain.o", "pl");
}

CPPL_TEST(a_coff_archive_keeps_two_indexes_and_names_ended_by_nul) {
    const d::ScratchDirectory scratch;
    const std::string bytes = "!<arch>\n" + member("/", "first") + member("/", "second") +
                              member("//", std::string("a_long_coff_member.obj") + '\0') + member("/0", "coff") +
                              member("x.obj/", "x");
    const auto content = read(scratch, bytes);
    CPPL_CHECK(content.has_value());
    CPPL_CHECK_EQ(content->members.size(), std::size_t{2});
    holds(content->members[0], "a_long_coff_member.obj", "coff");
    holds(content->members[1], "x.obj", "x");
}

CPPL_TEST(an_empty_archive_has_no_member) {
    const d::ScratchDirectory scratch;
    const auto content = read(scratch, "!<arch>\n");
    CPPL_CHECK(content.has_value());
    CPPL_CHECK(content->members.empty());
}

CPPL_TEST(a_table_after_a_member_is_refused_so_no_member_is_passed_over) {
    const d::ScratchDirectory scratch;
    const std::string first = "!<arch>\n" + member("a.o/", "a");
    CPPL_CHECK(!read(scratch, first + member("/", "hidden")).has_value());
    CPPL_CHECK(!read(scratch, first + member("/SYM64/", "hidden")).has_value());
    CPPL_CHECK(!read(scratch, first + member("//", "b.o/\n")).has_value());
    CPPL_CHECK(!read(scratch, first + member("__.SYMDEF", "hidden")).has_value());
    CPPL_CHECK(!read(scratch, first + bsd_member("__.SYMDEF SORTED", "hidden")).has_value());
}

CPPL_TEST(an_archive_not_read_whole_is_refused) {
    const d::ScratchDirectory scratch;
    // Not an archive, or a thin one, whose members are other files.
    CPPL_CHECK(!read(scratch, "garbage!").has_value());
    CPPL_CHECK(!read(scratch, "!<thin>\n" + member("a.o/", "a")).has_value());
    // A member cut short, a header cut short, a header that is not one.
    CPPL_CHECK(!read(scratch, "!<arch>\n" + header("a.o/", 10) + "abc").has_value());
    CPPL_CHECK(!read(scratch, "!<arch>\n" + header("a.o/", 2).substr(0, 30)).has_value());
    std::string broken = member("a.o/", "ab");
    broken[58] = 'x';
    CPPL_CHECK(!read(scratch, "!<arch>\n" + broken).has_value());
    std::string unsized = member("a.o/", "ab");
    unsized.replace(48, 2, "-2");
    CPPL_CHECK(!read(scratch, "!<arch>\n" + unsized).has_value());
    // A name the table of names does not hold, or a BSD name longer than
    // its member.
    CPPL_CHECK(!read(scratch, "!<arch>\n" + member("//", "a.o/\n") + member("/99", "a")).has_value());
    CPPL_CHECK(!read(scratch, "!<arch>\n" + member("/0", "a")).has_value());
    CPPL_CHECK(!read(scratch, "!<arch>\n" + member("#1/9", "abc")).has_value());
}
