#pragma once

#include <filesystem>
#include <set>
#include <string>

int check_grammar(const std::filesystem::path& repo, const std::filesystem::path& table,
                  const std::set<std::string>& ids);
