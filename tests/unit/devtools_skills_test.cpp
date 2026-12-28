// Agent skills in a project: put there whole, and never replaced or removed once
// a file of them is not the one installed.

#include "cppl/devtools/files.hpp"
#include "cppl/devtools/skills.hpp"
#include "cppl/devtools/temporary_directory.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <string>

using namespace cppl::devtools;

namespace fs = std::filesystem;

namespace {

constexpr SkillsClient kClaude = SkillsClient::Claude;

template <typename Action> bool fails(Action action) {
    try {
        action();
    } catch (const Failure&) {
        return true;
    }
    return false;
}

void put(const fs::path& path, const std::string& text) {
    fs::create_directories(path.parent_path());
    std::ofstream(path) << text;
}

struct Setting {
    TemporaryDirectory directory;
    fs::path project = directory.path() / "project";
    fs::path from = directory.path() / "from";
    fs::path newer = directory.path() / "newer";
    fs::path installed = project / ".claude" / "skills";

    Setting() {
        fs::create_directory(project);
        put(from / "cppl-write-code" / "SKILL.md", "one");
        put(from / "cppl-write-code" / "references" / "patterns.md", "more");
        put(from / "cppl-prove-code" / "SKILL.md", "two");
        put(from / "README.md", "not a skill");
        put(from / "other" / "SKILL.md", "not a C++L skill");
        put(newer / "cppl-write-code" / "SKILL.md", "one, again");
        put(newer / "cppl-write-code" / "references" / "patterns.md", "revised");
        put(newer / "cppl-review-code" / "SKILL.md", "three");
    }
    // Files left beside the skills by a command that cleans up after itself.
    [[nodiscard]] std::size_t beside() const {
        return static_cast<std::size_t>(std::distance(fs::directory_iterator(project / ".claude"), {}));
    }
};

} // namespace

CPPL_TEST(the_skills_of_this_repository_install) {
    const Setting setting;
    install_skills(setting.project, SkillsClient::Codex, CPPL_TEST_SKILLS);
    const auto root = setting.project / ".agents" / "skills";
    for (const char* name :
         {"cppl-write-code", "cppl-build-code", "cppl-prove-code", "cppl-review-code", "cppl-migrate-code"}) {
        CPPL_CHECK(fs::is_regular_file(root / name / "SKILL.md"));
    }
    CPPL_CHECK(fs::is_regular_file(root / "cppl-write-code" / "references" / "patterns.md"));
    CPPL_CHECK_EQ(std::distance(fs::directory_iterator(root), {}), 5);
    uninstall_skills(setting.project, SkillsClient::Codex);
    CPPL_CHECK(fs::is_empty(setting.project / ".agents" / "skills"));
}

CPPL_TEST(skills_are_installed_updated_and_removed_and_others_kept) {
    const Setting setting;
    put(setting.installed / "mine" / "SKILL.md", "mine");
    install_skills(setting.project, kClaude, setting.from);
    CPPL_CHECK_EQ(read_text(setting.installed / "cppl-write-code" / "references" / "patterns.md"), "more");
    CPPL_CHECK(!fs::exists(setting.installed / "other"));
    CPPL_CHECK_EQ(setting.beside(), 2u);

    update_skills(setting.project, kClaude, setting.newer);
    CPPL_CHECK_EQ(read_text(setting.installed / "cppl-write-code" / "SKILL.md"), "one, again");
    CPPL_CHECK_EQ(read_text(setting.installed / "cppl-write-code" / "references" / "patterns.md"), "revised");
    CPPL_CHECK(!fs::exists(setting.installed / "cppl-prove-code"));
    CPPL_CHECK_EQ(read_text(setting.installed / "cppl-review-code" / "SKILL.md"), "three");

    uninstall_skills(setting.project, kClaude);
    CPPL_CHECK_EQ(setting.beside(), 1u);
    CPPL_CHECK_EQ(read_text(setting.installed / "mine" / "SKILL.md"), "mine");
    CPPL_CHECK_EQ(std::distance(fs::directory_iterator(setting.installed), {}), 1);
}

CPPL_TEST(a_skill_already_there_is_never_replaced) {
    const Setting setting;
    put(setting.installed / "cppl-prove-code" / "SKILL.md", "mine");
    CPPL_CHECK(fails([&] { install_skills(setting.project, kClaude, setting.from); }));
    CPPL_CHECK_EQ(read_text(setting.installed / "cppl-prove-code" / "SKILL.md"), "mine");
    CPPL_CHECK(!fs::exists(setting.installed / "cppl-write-code"));
    CPPL_CHECK_EQ(setting.beside(), 1u);
}

CPPL_TEST(installing_twice_and_removing_nothing_are_refused) {
    const Setting setting;
    CPPL_CHECK(fails([&] { uninstall_skills(setting.project, kClaude); }));
    CPPL_CHECK(fails([&] { update_skills(setting.project, kClaude, setting.from); }));
    install_skills(setting.project, kClaude, setting.from);
    CPPL_CHECK(fails([&] { install_skills(setting.project, kClaude, setting.from); }));
}

CPPL_TEST(a_file_changed_added_or_removed_stops_an_update_and_a_removal) {
    const auto stops = [](const auto& change) {
        const Setting setting;
        install_skills(setting.project, kClaude, setting.from);
        change(setting);
        CPPL_CHECK(fails([&] { update_skills(setting.project, kClaude, setting.newer); }));
        CPPL_CHECK(fails([&] { uninstall_skills(setting.project, kClaude); }));
        CPPL_CHECK_EQ(read_text(setting.installed / "cppl-prove-code" / "SKILL.md"), "two");
        CPPL_CHECK_EQ(setting.beside(), 2u);
    };
    stops([](const Setting& setting) { put(setting.installed / "cppl-write-code" / "SKILL.md", "mine"); });
    stops([](const Setting& setting) { put(setting.installed / "cppl-write-code" / "notes.md", "mine"); });
    stops([](const Setting& setting) {
        fs::remove(setting.installed / "cppl-write-code" / "references" / "patterns.md");
    });
    stops([](const Setting& setting) { fs::remove_all(setting.installed / "cppl-write-code"); });
    stops([](const Setting& setting) {
        fs::remove(setting.installed / "cppl-write-code" / "SKILL.md");
        fs::create_symlink(setting.from / "cppl-write-code" / "SKILL.md",
                           setting.installed / "cppl-write-code" / "SKILL.md");
    });
}

CPPL_TEST(nothing_is_written_or_removed_through_a_link) {
    const Setting setting;
    const fs::path outside = setting.directory.path() / "outside";
    fs::create_directory(outside);
    fs::create_directory_symlink(outside, setting.project / ".claude");
    CPPL_CHECK(fails([&] { install_skills(setting.project, kClaude, setting.from); }));
    CPPL_CHECK(fs::is_empty(outside));
}

CPPL_TEST(a_link_in_the_source_is_refused) {
    const Setting setting;
    fs::create_symlink("/etc/hostname", setting.from / "cppl-write-code" / "link");
    CPPL_CHECK(fails([&] { install_skills(setting.project, kClaude, setting.from); }));
}

CPPL_TEST(a_record_naming_anything_but_a_skill_is_refused) {
    const Setting setting;
    put(setting.project / "src" / "main.cpp", "mine");
    fs::create_directories(setting.installed);
    for (const char* path : {"../../src/main.cpp", "cppl-/../../../src", "/etc", "mine/SKILL.md", ""}) {
        put(setting.project / ".claude" / "cppl-skills.json",
            R"({"format":"cppl-skills","version":1,"files":{")" + std::string(path) + R"(":"00"}})");
        CPPL_CHECK(fails([&] { uninstall_skills(setting.project, kClaude); }));
    }
    CPPL_CHECK_EQ(read_text(setting.project / "src" / "main.cpp"), "mine");
}

CPPL_TEST(a_directory_without_skills_is_refused) {
    const Setting setting;
    CPPL_CHECK(fails([&] { install_skills(setting.project, kClaude, setting.project); }));
    CPPL_CHECK(fails([&] { install_skills(setting.project, kClaude, setting.project / "absent"); }));
    CPPL_CHECK(fails([&] { install_skills(setting.project / "absent", kClaude, setting.from); }));
}

CPPL_TEST(only_application_skill_files_are_copied) {
    const Setting setting;
    put(setting.from / "cppl-extra" / "SKILL.md", "other");
    put(setting.from / "cppl-write-code" / ".env", "local");
    put(setting.from / "cppl-write-code" / "references" / "notes.md", "local");
    install_skills(setting.project, kClaude, setting.from);
    CPPL_CHECK(!fs::exists(setting.installed / "cppl-extra"));
    CPPL_CHECK(!fs::exists(setting.installed / "cppl-write-code" / ".env"));
    CPPL_CHECK(!fs::exists(setting.installed / "cppl-write-code" / "references" / "notes.md"));
    uninstall_skills(setting.project, kClaude);
}

CPPL_TEST(linked_or_missing_pack_inputs_fail_before_installation) {
    const Setting setting;
    const auto patterns = setting.from / "cppl-write-code" / "references" / "patterns.md";
    fs::remove(patterns);
    CPPL_CHECK(fails([&] { install_skills(setting.project, kClaude, setting.from); }));
    fs::create_hard_link(setting.from / "README.md", patterns);
    CPPL_CHECK(fails([&] { install_skills(setting.project, kClaude, setting.from); }));
    CPPL_CHECK(!fs::exists(setting.installed));
}

CPPL_TEST(a_linked_installation_record_cannot_authorize_removal) {
    const Setting setting;
    install_skills(setting.project, kClaude, setting.from);
    const auto record = setting.project / ".claude" / "cppl-skills.json";
    const auto outside = setting.directory.path() / "outside";
    fs::rename(record, outside);
    fs::create_symlink(outside, record);
    CPPL_CHECK(fails([&] { uninstall_skills(setting.project, kClaude); }));
    CPPL_CHECK(fs::is_regular_file(setting.installed / "cppl-prove-code" / "SKILL.md"));
    CPPL_CHECK(fs::is_regular_file(outside));
}
