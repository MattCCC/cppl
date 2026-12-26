#pragma once

#include "cppl/artifact/interface.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/source/digest.hpp"

#include <cstddef>
#include <expected>
#include <filesystem>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

[[nodiscard]] std::expected<artifact::Definitions, std::string> unit_definitions(
    const Options& options, std::size_t index, const std::vector<std::string>& programs,
    const std::filesystem::path& scratch, std::string_view target);

// Compare all external definitions, including callees and initializers.
// A name in a body stands for whichever copy the linker selects.
class DefinitionIndex {
  public:
    [[nodiscard]] std::optional<std::string> include(const std::string& path, const artifact::Definitions& unit);
    [[nodiscard]] bool contains(const std::string& symbol) const {
        return sites_.contains(symbol);
    }

  private:
    struct Site {
        std::string path;
        std::optional<source::Digest> meaning;
    };
    std::map<std::string, Site> sites_;
};

// Each source unit of a link must agree on code the linker can coalesce.
// The runtime inputs, in Options::inputs order, have already been preprocessed.
[[nodiscard]] std::optional<std::string> shared_definition_problem(const Options& options,
                                                                   const std::vector<std::string>& programs,
                                                                   const std::filesystem::path& scratch,
                                                                   std::string_view target);

} // namespace cppl::driver::detail
