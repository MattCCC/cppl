#pragma once

#include "cppl/json/json.hpp"

#include <cstdint>
#include <filesystem>

namespace cppl::devtools {

enum class SkillsClient : std::uint8_t {
    Codex,  // .agents/skills
    Claude, // .claude/skills
};

// Puts every `cppl-*` skill of the directory `from` into a project, and records
// the digest of each file beside the skills directory. All of them are put
// there or none is. Throws Failure, as when a skill of that name is there.
json::Value install_skills(const std::filesystem::path& project, SkillsClient client,
                           const std::filesystem::path& from);

// Replaces the skills installed by those of `from`, refused when a file of them
// was changed, added or removed since.
json::Value update_skills(const std::filesystem::path& project, SkillsClient client, const std::filesystem::path& from);

// Removes the skills installed, refused on the same grounds.
json::Value uninstall_skills(const std::filesystem::path& project, SkillsClient client);

} // namespace cppl::devtools
