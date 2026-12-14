#include "cppl/driver/archive.hpp"

#include "cppl/source/digest.hpp"

#include <algorithm>
#include <array>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <filesystem>
#include <fstream>
#include <ios>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>

namespace cppl::driver {
namespace {

constexpr std::string_view kMagic = "!<arch>\n";
constexpr std::size_t kHeaderBytes = 60;
constexpr std::size_t kMaxMembers = std::size_t{1} << 20U;
constexpr std::uintmax_t kMaxNameTableBytes = std::uintmax_t{1} << 26U;
constexpr std::uintmax_t kMaxNameBytes = std::uintmax_t{1} << 12U;
// The largest archive read: as large as any native file a binding reads.
constexpr std::uintmax_t kMaxArchiveBytes = std::uintmax_t{1} << 36U;

// An archive read front to back, every byte of it into its digest.
class ArchiveStream {
  public:
    explicit ArchiveStream(const std::filesystem::path& file) : stream_(file, std::ios::binary) {}

    [[nodiscard]] bool opened() const {
        return static_cast<bool>(stream_);
    }

    // Up to `count` bytes into `data`, and how many there were.
    std::size_t read(char* data, std::size_t count) {
        stream_.read(data, static_cast<std::streamsize>(count));
        const auto got = static_cast<std::size_t>(stream_.gcount());
        whole_.update(data, got);
        return got;
    }

    // `count` bytes, each into `member` and written to `out`; whether there
    // were as many.
    bool take(std::uintmax_t count, source::Hasher& member, std::ofstream& out) {
        std::array<char, std::size_t{1} << 16U> buffer{};
        while (count > 0) {
            const auto wanted = static_cast<std::size_t>(std::min<std::uintmax_t>(count, buffer.size()));
            const std::size_t got = read(buffer.data(), wanted);
            member.update(buffer.data(), got);
            out.write(buffer.data(), static_cast<std::streamsize>(got));
            if (got != wanted) {
                return false;
            }
            count -= got;
        }
        return true;
    }

    // `count` bytes, read past; whether there were as many.
    bool skip(std::uintmax_t count) {
        std::array<char, std::size_t{1} << 16U> buffer{};
        while (count > 0) {
            const auto wanted = static_cast<std::size_t>(std::min<std::uintmax_t>(count, buffer.size()));
            if (read(buffer.data(), wanted) != wanted) {
                return false;
            }
            count -= wanted;
        }
        return true;
    }

    [[nodiscard]] bool bad() const {
        return stream_.bad();
    }
    [[nodiscard]] source::Digest finish() {
        return whole_.finish();
    }

  private:
    std::ifstream stream_;
    source::Hasher whole_;
};

std::string_view without_padding(std::string_view field, char padding) {
    while (!field.empty() && field.back() == padding) {
        field.remove_suffix(1);
    }
    return field;
}

// A decimal number, digits only.
std::optional<std::uintmax_t> decimal(std::string_view text) {
    if (text.empty() || !std::ranges::all_of(text, [](char c) { return c >= '0' && c <= '9'; })) {
        return std::nullopt;
    }
    std::uintmax_t value = 0;
    const auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), value);
    if (error != std::errc{} || end != text.data() + text.size()) {
        return std::nullopt;
    }
    return value;
}

// A member's header: its name field, padding removed, and its size.
struct Header {
    std::string_view name;
    std::uintmax_t size = 0;
};

std::optional<Header> header_fields(std::string_view bytes) {
    if (bytes.substr(58, 2) != "`\n") {
        return std::nullopt;
    }
    const std::optional<std::uintmax_t> size = decimal(without_padding(bytes.substr(48, 10), ' '));
    if (!size.has_value()) {
        return std::nullopt;
    }
    return Header{without_padding(bytes.substr(0, 16), ' '), *size};
}

// The name a GNU or COFF archive keeps at `offset` of its table of names,
// ended by `/\n`, a newline or a NUL.
std::optional<std::string> long_name(std::string_view names, std::uintmax_t offset) {
    if (offset >= names.size()) {
        return std::nullopt;
    }
    std::string_view name = names.substr(static_cast<std::size_t>(offset));
    name = name.substr(0, name.find_first_of(std::string_view("\n\0", 2)));
    if (name.ends_with('/')) {
        name.remove_suffix(1);
    }
    if (name.empty()) {
        return std::nullopt;
    }
    return std::string(name);
}

} // namespace

std::expected<ArchiveContent, std::string> read_archive(const std::filesystem::path& archive,
                                                        const std::filesystem::path& directory) {
    std::error_code error;
    const std::uintmax_t size = std::filesystem::file_size(archive, error);
    if (error) {
        return std::unexpected(error.message());
    }
    if (size > kMaxArchiveBytes) {
        return std::unexpected("it is larger than the " + std::to_string(kMaxArchiveBytes) + " bytes allowed");
    }
    ArchiveStream stream(archive);
    if (!stream.opened()) {
        return std::unexpected("it cannot be opened");
    }
    std::array<char, kMagic.size()> magic{};
    if (stream.read(magic.data(), magic.size()) != magic.size() ||
        std::string_view(magic.data(), magic.size()) != kMagic) {
        return std::unexpected("it is not an archive");
    }

    ArchiveContent content;
    std::string names;
    while (true) {
        std::array<char, kHeaderBytes> bytes{};
        const std::size_t got = stream.read(bytes.data(), bytes.size());
        if (got == 0) {
            break;
        }
        const std::optional<Header> header =
            got == bytes.size() ? header_fields(std::string_view(bytes.data(), bytes.size())) : std::nullopt;
        if (!header.has_value() || header->size > size) {
            return std::unexpected("the header of its member " + std::to_string(content.members.size() + 1) +
                                   " cannot be read");
        }
        std::uintmax_t length = header->size;
        const bool first = content.members.empty();
        // An index is kept ahead of every member, so no member is passed over
        // as one.
        const auto skip_index = [&stream, &length, first] {
            return first && stream.skip(length);
        };

        // The tables an archive keeps ahead of its members.
        std::optional<std::string> name;
        const std::string_view field = header->name;
        // `/N`: the name at offset N of the table of member names.
        const std::optional<std::uintmax_t> named_at =
            field.starts_with('/') ? decimal(field.substr(1)) : std::optional<std::uintmax_t>{};
        if (field == "//") {
            if (!first || !names.empty() || length > kMaxNameTableBytes) {
                return std::unexpected("its table of member names is misplaced, repeated or too large");
            }
            names.assign(static_cast<std::size_t>(length), '\0');
            if (stream.read(names.data(), names.size()) != names.size()) {
                return std::unexpected("it ends inside its table of member names");
            }
        } else if (field.starts_with('/') && !named_at.has_value()) {
            // `/`, `/SYM64/` or another table a GNU or COFF archive keeps.
            if (!skip_index()) {
                return std::unexpected("its index of symbols is misplaced or cut short");
            }
        } else if (named_at.has_value()) {
            name = long_name(names, *named_at);
            if (!name.has_value()) {
                return std::unexpected("the name of its member " + std::to_string(content.members.size() + 1) +
                                       " is not in its table of member names");
            }
        } else if (field.starts_with("#1/")) {
            const std::optional<std::uintmax_t> bytes_named = decimal(field.substr(3));
            if (!bytes_named.has_value() || *bytes_named > length || *bytes_named > kMaxNameBytes) {
                return std::unexpected("the name of its member " + std::to_string(content.members.size() + 1) +
                                       " cannot be read");
            }
            std::string spelled(static_cast<std::size_t>(*bytes_named), '\0');
            if (stream.read(spelled.data(), spelled.size()) != spelled.size()) {
                return std::unexpected("it ends inside the name of a member");
            }
            length -= *bytes_named;
            name = std::string(without_padding(spelled, '\0'));
        } else {
            name = std::string(field.ends_with('/') ? field.substr(0, field.size() - 1) : field);
        }

        if (name.has_value() && name->starts_with("__.SYMDEF")) {
            // A BSD archive's index of symbols.
            if (!skip_index()) {
                return std::unexpected("its index of symbols is misplaced or cut short");
            }
        } else if (name.has_value()) {
            if (content.members.size() == kMaxMembers) {
                return std::unexpected("it has more than " + std::to_string(kMaxMembers) + " members");
            }
            const std::filesystem::path copy = directory / ("member-" + std::to_string(content.members.size()) + ".o");
            std::ofstream out(copy, std::ios::binary | std::ios::trunc);
            if (!out) {
                return std::unexpected("its members cannot be copied out to be read");
            }
            source::Hasher member;
            if (!stream.take(length, member, out)) {
                return std::unexpected("it ends inside a member");
            }
            out.close();
            if (!out) {
                return std::unexpected("its members cannot be copied out to be read");
            }
            content.members.push_back(ArchiveMember{std::move(*name), member.finish(), copy});
        }

        // Each member begins at an even offset; the last may lack its padding.
        if (header->size % 2 == 1) {
            char padding = 0;
            static_cast<void>(stream.read(&padding, 1));
        }
    }
    if (stream.bad()) {
        return std::unexpected("it cannot be read");
    }
    content.digest = stream.finish();
    return content;
}

} // namespace cppl::driver
