// What the developer tools read and write files with: bounded, and never over
// a file that exists.

#include "cppl/devtools/files.hpp"
#include "cppl/devtools/temporary_directory.hpp"
#include "cppl/testing/test.hpp"

#include <filesystem>
#include <string>

using namespace cppl::devtools;

namespace fs = std::filesystem;

namespace {

template <typename Action> bool fails(Action action) {
    try {
        action();
    } catch (const Failure&) {
        return true;
    }
    return false;
}

} // namespace

CPPL_TEST(a_file_is_read_up_to_the_limit_and_no_further) {
    const TemporaryDirectory work;
    const fs::path path = work.path() / "text";
    write_new(path, std::string(100, 'x'));
    CPPL_CHECK_EQ(read_text(path, 100).size(), 100u);
    CPPL_CHECK(fails([&] { static_cast<void>(read_text(path, 99)); }));
}

CPPL_TEST(only_a_regular_file_is_read) {
    const TemporaryDirectory work;
    CPPL_CHECK(fails([&] { static_cast<void>(read_text(work.path())); }));
    CPPL_CHECK(fails([&] { static_cast<void>(read_text(work.path() / "absent")); }));
    CPPL_CHECK(fails([] { static_cast<void>(read_text("/dev/zero")); }));
}

CPPL_TEST(a_file_that_exists_is_never_overwritten) {
    const TemporaryDirectory work;
    const fs::path path = work.path() / "text";
    write_new(path, "first");
    CPPL_CHECK(fails([&] { write_new(path, "second"); }));
    CPPL_CHECK_EQ(read_text(path), "first");
    const fs::path link = work.path() / "link";
    fs::create_symlink(work.path() / "target", link);
    CPPL_CHECK(fails([&] { write_new(link, "through"); }));
    CPPL_CHECK(!fs::exists(work.path() / "target"));
}

CPPL_TEST(a_private_directory_is_its_owners_alone) {
    const TemporaryDirectory work;
    const fs::path path = work.path() / "private";
    create_private_directory(path);
    CPPL_CHECK(fs::status(path).permissions() == fs::perms::owner_all);
    CPPL_CHECK(fails([&] { create_private_directory(path); }));
}

CPPL_TEST(a_temporary_directory_goes_with_its_object) {
    fs::path path;
    {
        const TemporaryDirectory work;
        path = work.path();
        write_new(path / "text", "x");
        CPPL_CHECK(fs::status(path).permissions() == fs::perms::owner_all);
    }
    CPPL_CHECK(!fs::exists(path));
}

CPPL_TEST(malformed_utf8_is_replaced_and_the_rest_kept) {
    const std::string replacement = "\xEF\xBF\xBD";
    CPPL_CHECK_EQ(well_formed_utf8("plain \xC3\xA9 \xE2\x82\xAC \xF0\x9F\x98\x80"),
                  "plain \xC3\xA9 \xE2\x82\xAC \xF0\x9F\x98\x80");
    CPPL_CHECK_EQ(well_formed_utf8("a\xFF"
                                   "b"),
                  "a" + replacement + "b");
    CPPL_CHECK_EQ(well_formed_utf8("\xC3"), replacement);                                     // cut short
    CPPL_CHECK_EQ(well_formed_utf8("\xC0\xAF"), replacement + replacement);                   // overlong
    CPPL_CHECK_EQ(well_formed_utf8("\xED\xA0\x80"), replacement + replacement + replacement); // surrogate
    CPPL_CHECK_EQ(well_formed_utf8("\xF4\x90\x80\x80"),
                  replacement + replacement + replacement + replacement); // above U+10FFFF
}
