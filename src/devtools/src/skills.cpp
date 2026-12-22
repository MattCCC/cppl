#include "cppl/devtools/skills.hpp"

#include "cppl/devtools/files.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/devtools/temporary_directory.hpp"
#include "cppl/json/json.hpp"
#include "cppl/source/digest.hpp"

#include <array>
#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <fcntl.h>
#include <filesystem>
#include <map>
#include <ranges>
#include <set>
#include <string>
#include <string_view>
#include <sys/stat.h>
#include <system_error>
#include <unistd.h>
#include <utility>
#include <vector>

namespace cppl::devtools {

namespace {

namespace fs = std::filesystem;

constexpr std::string_view kFormat = "cppl-skills";
constexpr std::size_t kMaxEntries = 256;
constexpr std::array<std::string_view, 5> kSkills = {"cppl-build-code", "cppl-migrate-code", "cppl-prove-code",
                                                     "cppl-review-code", "cppl-write-code"};
constexpr std::string_view kPatterns = "cppl-write-code/references/patterns.md";

using Tree = std::map<std::string, std::string>;

bool is_skill_name(std::string_view name) {
    for (const auto candidate : kSkills) {
        if (name == candidate) {
            return true;
        }
    }
    return false;
}

bool is_real_directory(const fs::path& path) {
    std::error_code error;
    return fs::is_directory(fs::symlink_status(path, error));
}

bool is_taken(const fs::path& path) {
    std::error_code error;
    const fs::file_status status = fs::symlink_status(path, error);
    if (error && error != std::errc::no_such_file_or_directory) {
        throw Failure("cannot inspect '" + path.string() + "': " + error.message());
    }
    return fs::exists(status);
}

// Each component below the selected root is a fixed name. Open it relative to
// its parent handle so a replaced directory cannot redirect a subsequent read.
class Handle {
  public:
    enum class Kind : std::uint8_t { Directory, File };

    Handle(int parent, const fs::path& name, Kind kind = Kind::Directory) {
        const int flags = kind == Kind::Directory ? O_DIRECTORY : O_NONBLOCK;
        // NOLINTNEXTLINE(cppcoreguidelines-pro-type-vararg): POSIX openat is variadic. Read-only opens take no mode.
        fd_ = ::openat(parent, name.c_str(), O_RDONLY | O_CLOEXEC | O_NOFOLLOW | flags);
        if (fd_ < 0) {
            throw Failure("cannot open skill entry '" + name.string() + "'");
        }
    }
    Handle(const Handle&) = delete;
    Handle& operator=(const Handle&) = delete;
    ~Handle() {
        ::close(fd_);
    }
    [[nodiscard]] int get() const {
        return fd_;
    }

  private:
    int fd_ = -1;
};

std::string read_file(const Handle& directory, const fs::path& name) {
    const Handle file(directory.get(), name, Handle::Kind::File);
    struct stat status{};
    if (::fstat(file.get(), &status) != 0 || !S_ISREG(status.st_mode) || status.st_nlink != 1) {
        throw Failure("expected a regular skill file with a single link '" + name.string() + "'");
    }
    std::array<char, 8192> buffer{};
    std::string text;
    for (;;) {
        const auto count = ::read(file.get(), buffer.data(), buffer.size());
        if (count == 0) {
            return text;
        }
        if (count < 0 && errno == EINTR) {
            continue;
        }
        if (count < 0 || static_cast<std::size_t>(count) > kMaxFileBytes - text.size()) {
            throw Failure("cannot read skill file within limits: " + name.string());
        }
        text.append(buffer.data(), static_cast<std::size_t>(count));
    }
}

// Never remove an installed directory that contains even one extra entry.
// A source pack may have extra regular files, which are never opened.
void check_entries(const fs::path& path, bool installed, std::string_view expected, bool writer = false) {
    std::size_t count = 0;
    for (const auto& entry : fs::directory_iterator(path)) {
        if (++count > kMaxEntries) {
            throw Failure("too many entries in '" + path.string() + "'");
        }
        const auto name = entry.path().filename();
        const auto status = entry.symlink_status();
        if (fs::is_regular_file(status) && (!installed || name == expected)) {
            continue;
        }
        if (fs::is_directory(status) && writer && name == "references") {
            continue;
        }
        throw Failure("unexpected skill entry '" + entry.path().string() + "'");
    }
}

Tree read_skills(const fs::path& directory, const std::set<std::string>& names, bool installed) {
    const Handle root(AT_FDCWD, directory);
    Tree out;
    for (const std::string& name : names) {
        const Handle skill(root.get(), name);
        const bool writer = name == "cppl-write-code";
        check_entries(directory / name, installed, "SKILL.md", writer);
        out.emplace(name + "/SKILL.md", read_file(skill, "SKILL.md"));
        if (writer) {
            const Handle references(skill.get(), "references");
            check_entries(directory / name / "references", installed, "patterns.md");
            out.emplace(kPatterns, read_file(references, "patterns.md"));
        }
    }
    return out;
}

Tree digests(const Tree& contents) {
    Tree out;
    for (const auto& [path, text] : contents) {
        out.emplace(path, source::hash_bytes(text).to_hex());
    }
    return out;
}

std::set<std::string> skill_names(const Tree& tree) {
    std::set<std::string> names;
    for (const std::string& path : tree | std::views::keys) {
        names.insert(path.substr(0, path.find('/')));
    }
    return names;
}

// The skills a release or a checkout offers.
Tree offered(const fs::path& from) {
    if (!is_real_directory(from)) {
        throw Failure("'" + from.string() + "' is not a directory of skills");
    }
    std::set<std::string> names;
    for (const auto name : kSkills) {
        if (is_taken(from / name)) {
            names.emplace(name);
        }
    }
    if (names.empty()) {
        throw Failure("'" + from.string() + "' holds no C++L skill");
    }
    return read_skills(from, names, false);
}

struct Destination {
    fs::path parent;
    fs::path skills;
    fs::path record;

    Destination(const fs::path& project, SkillsClient client) {
        std::error_code error;
        const fs::path root = fs::canonical(project, error);
        if (error || !fs::is_directory(root)) {
            throw Failure("'" + project.string() + "' is not a project directory");
        }
        parent = root / (client == SkillsClient::Codex ? ".agents" : ".claude");
        skills = parent / "skills";
        record = parent / "cppl-skills.json";
    }

    // Never through a link, which could lead out of the project.
    void require(bool create) const {
        for (const fs::path& directory : {parent, skills}) {
            if (create && !is_taken(directory)) {
                fs::create_directory(directory);
            }
            if (!is_real_directory(directory)) {
                throw Failure("'" + directory.string() + "' is not a directory");
            }
        }
    }
};

std::string record_text(const Tree& contents) {
    json::Value files = json::Value::object();
    for (const auto& [path, digest] : digests(contents)) {
        files.set(path, digest);
    }
    json::Value out = json::Value::object();
    out.set("format", std::string(kFormat));
    out.set("version", 1);
    out.set("files", std::move(files));
    return indented(out) + "\n";
}

// The names of the skills installed, every file of which is as it was put there.
std::set<std::string> installed_unchanged(const Destination& to) {
    to.require(false);
    if (!is_taken(to.record)) {
        throw Failure("no skills are installed in '" + to.parent.string() + "'");
    }
    const Handle parent(AT_FDCWD, to.parent);
    const json::Value record = parse_document(read_file(parent, to.record.filename()));
    const json::Value* files = record.find("files");
    if (record.find_string("format") != kFormat || record.find_number("version") != 1 || files == nullptr ||
        !files->is_object() || files->as_object().empty()) {
        throw Failure("'" + to.record.string() + "' is not a record of installed skills");
    }
    Tree recorded;
    for (const auto& [path, digest] : files->as_object()) {
        if (!digest.is_string() || !is_skill_name(std::string_view(path).substr(0, path.find('/')))) {
            throw Failure("'" + to.record.string() + "' is not a record of installed skills");
        }
        recorded.emplace(path, digest.as_string());
    }
    std::set<std::string> names = skill_names(recorded);
    if (digests(read_skills(to.skills, names, true)) != recorded) {
        throw Failure("the skills in '" + to.skills.string() +
                      "' were changed since they were installed; move your changes elsewhere first");
    }
    return names;
}

// Renames that are undone, last first, unless they are all kept.
class Moves {
  public:
    Moves() = default;
    Moves(const Moves&) = delete;
    Moves& operator=(const Moves&) = delete;

    ~Moves() {
        for (const auto& [from, to] : done_ | std::views::reverse) {
            std::error_code error;
            fs::rename(to, from, error);
        }
    }
    void move(const fs::path& from, const fs::path& to) {
        done_.emplace_back(from, to);
        std::error_code error;
        fs::rename(from, to, error);
        if (error) {
            done_.pop_back();
            throw Failure("could not move '" + from.string() + "' to '" + to.string() + "': " + error.message());
        }
    }
    void keep() {
        done_.clear();
    }

  private:
    std::vector<std::pair<fs::path, fs::path>> done_;
};

// Takes the skills named `old` and their record away, and puts `contents` and
// its record there.
json::Value replace(const Destination& to, const std::set<std::string>& old, const Tree& contents) {
    const std::set<std::string> names = skill_names(contents);
    for (const std::string& name : names) {
        if (!old.contains(name) && is_taken(to.skills / name)) {
            throw Failure("'" + (to.skills / name).string() + "' already exists");
        }
    }
    const TemporaryDirectory staged(to.parent);
    const TemporaryDirectory removed(to.parent);
    for (const auto& [path, text] : contents) {
        fs::create_directories((staged.path() / path).parent_path());
        write_new(staged.path() / path, text);
    }
    const std::string record = to.record.filename().string();
    if (!contents.empty()) {
        write_new(staged.path() / record, record_text(contents));
    }

    Moves moves; // after the directories, so it is undone while they are there
    if (!old.empty()) {
        moves.move(to.record, removed.path() / record);
    }
    for (const std::string& name : old) {
        moves.move(to.skills / name, removed.path() / name);
    }
    for (const std::string& name : names) {
        moves.move(staged.path() / name, to.skills / name);
    }
    if (!contents.empty()) {
        moves.move(staged.path() / record, to.record);
    }
    moves.keep();

    json::Value skills = json::Value::array();
    for (const std::string& name : contents.empty() ? old : names) {
        skills.push_back(name);
    }
    json::Value out = json::Value::object();
    out.set("directory", well_formed_utf8(to.skills.string()));
    out.set(contents.empty() ? "removed" : "installed", std::move(skills));
    return out;
}

} // namespace

json::Value install_skills(const fs::path& project, SkillsClient client, const fs::path& from) {
    const Tree contents = offered(from);
    const Destination to(project, client);
    to.require(true);
    if (is_taken(to.record)) {
        throw Failure("skills are already installed in '" + to.parent.string() + "'; update them instead");
    }
    return replace(to, {}, contents);
}

json::Value update_skills(const fs::path& project, SkillsClient client, const fs::path& from) {
    const Tree contents = offered(from);
    const Destination to(project, client);
    return replace(to, installed_unchanged(to), contents);
}

json::Value uninstall_skills(const fs::path& project, SkillsClient client) {
    const Destination to(project, client);
    return replace(to, installed_unchanged(to), {});
}

} // namespace cppl::devtools
