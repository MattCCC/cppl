#include "native_files.hpp"

#include "cppl/driver/archive.hpp"
#include "cppl/driver/process.hpp"

#include <algorithm>
#include <array>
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
#include <vector>

namespace cppl::driver::detail {
namespace {

// The largest listing of a file's symbols a binding reads.
constexpr std::uintmax_t kMaxListingBytes = std::uintmax_t{1} << 30U;

// The first bytes of a file, as many as it has up to `wanted`.
std::expected<std::string, std::string> first_bytes(const std::filesystem::path& file, std::size_t wanted) {
    std::error_code error;
    if (!std::filesystem::is_regular_file(file, error)) {
        return std::unexpected(error ? error.message() : std::string("it is not a regular file"));
    }
    std::ifstream stream(file, std::ios::binary);
    if (!stream) {
        return std::unexpected("it cannot be opened");
    }
    std::string bytes(wanted, '\0');
    stream.read(bytes.data(), static_cast<std::streamsize>(wanted));
    if (stream.bad()) {
        return std::unexpected("it cannot be read");
    }
    bytes.resize(static_cast<std::size_t>(stream.gcount()));
    return bytes;
}

std::uint32_t byte_at(std::string_view bytes, std::size_t index) {
    return static_cast<unsigned char>(bytes[index]);
}

// A field of `width` bytes at `offset`, in the byte order given.
std::uint32_t field(std::string_view bytes, std::size_t offset, std::size_t width, bool little) {
    std::uint32_t value = 0;
    for (std::size_t index = 0; index < width; ++index) {
        const std::size_t at = little ? offset + width - 1 - index : offset + index;
        value = (value << 8U) | byte_at(bytes, at);
    }
    return value;
}

// A whole file, refused unread past `limit`, or when it changed while read.
std::expected<std::string, std::string> whole_file(const std::filesystem::path& file, std::uintmax_t limit) {
    std::error_code error;
    const std::uintmax_t size = std::filesystem::file_size(file, error);
    if (error) {
        return std::unexpected(error.message());
    }
    if (size > limit) {
        return std::unexpected("it is larger than the " + std::to_string(limit) + " bytes allowed");
    }
    std::ifstream stream(file, std::ios::binary);
    std::string text(static_cast<std::size_t>(size) + 1, '\0');
    stream.read(text.data(), static_cast<std::streamsize>(text.size()));
    if (!stream.eof() && stream.bad()) {
        return std::unexpected("it cannot be read");
    }
    text.resize(static_cast<std::size_t>(stream.gcount()));
    if (text.size() != size) {
        return std::unexpected("it changed while it was read");
    }
    return text;
}

// A symbol a line of llvm-nm's POSIX listing defines.
struct Listed {
    std::string_view name;
    char type = 0;
};

// The symbol a line of llvm-nm's POSIX listing defines: `name type value
// [size]`, with a type of one letter. Anything else is not such a line.
std::optional<Listed> listed_symbol(std::string_view line) {
    std::array<std::string_view, 4> fields{};
    std::size_t count = 0;
    while (!line.empty()) {
        const std::size_t space = line.find(' ');
        if (space == 0 || count == fields.size()) {
            return std::nullopt;
        }
        fields[count++] = line.substr(0, space);
        if (space == std::string_view::npos) {
            break;
        }
        line.remove_prefix(space + 1);
        if (line.empty()) {
            return std::nullopt;
        }
    }
    if (count < 3 || fields[1].size() != 1) {
        return std::nullopt;
    }
    return Listed{fields[0], fields[1].front()};
}

} // namespace

std::expected<NativeKind, std::string> native_kind(const std::filesystem::path& file) {
    constexpr std::size_t kHeader = 20;
    const std::expected<std::string, std::string> read = first_bytes(file, kHeader);
    if (!read) {
        return std::unexpected(read.error());
    }
    const std::string_view bytes = *read;
    if (bytes.starts_with("!<arch>\n")) {
        return NativeKind::Archive;
    }
    if (bytes.starts_with("!<thin>\n")) {
        return std::unexpected("it is a thin archive, whose members are files outside it");
    }
    if (bytes.starts_with("BC\xC0\xDE") || bytes.starts_with("\xDE\xC0\x17\x0B")) {
        return NativeKind::Object;
    }
    if (bytes.size() >= 18 && bytes.starts_with("\x7F"
                                                "ELF")) {
        const bool little = byte_at(bytes, 5) == 1;
        switch (field(bytes, 16, 2, little)) {
            case 1:
                return NativeKind::Object;
            case 3:
                return NativeKind::SharedLibrary;
            default:
                return std::unexpected("it is an ELF file that is neither an object nor a shared library");
        }
    }
    if (bytes.size() >= 16) {
        const std::uint32_t magic = field(bytes, 0, 4, false);
        const bool little = magic == 0xCEFAEDFEU || magic == 0xCFFAEDFEU;
        const bool big = magic == 0xFEEDFACEU || magic == 0xFEEDFACFU;
        if (little || big) {
            switch (field(bytes, 12, 4, little)) {
                case 1:
                    return NativeKind::Object;
                case 6:
                    return NativeKind::SharedLibrary;
                default:
                    return std::unexpected("it is a Mach-O file that is neither an object nor a dynamic library");
            }
        }
        if (magic == 0xCAFEBABEU || magic == 0xCAFEBABFU) {
            return std::unexpected("it is a universal binary; each architecture's slice is bound on its own");
        }
    }
    if (bytes.starts_with("MZ")) {
        return std::unexpected("it is a Windows image; a link binds the import library it was built with");
    }
    if (bytes.size() >= 4) {
        // A COFF object begins with its machine; a big-object one with 0 and
        // 0xFFFF.
        constexpr std::array<std::uint32_t, 5> kMachines = {0x014CU, 0x8664U, 0xAA64U, 0x01C4U, 0xA641U};
        const std::uint32_t machine = field(bytes, 0, 2, true);
        if (std::ranges::find(kMachines, machine) != kMachines.end() ||
            (machine == 0 && field(bytes, 2, 2, true) == 0xFFFFU)) {
            return NativeKind::Object;
        }
    }
    return std::unexpected("it is not an object, a static library or a shared library this implementation reads");
}

std::expected<SymbolTable, std::string> SymbolReader::defined(const std::filesystem::path& file, NativeKind kind) {
    std::expected<SymbolTable, std::string> symbols = listing(file, kind, false);
    if (!symbols) {
        return symbols;
    }
    // llvm-nm writes a weak definition of a Mach-O file as `T`, and leaves it
    // out when asked for no weak symbol, as it does in every format: a symbol
    // only the full listing has is weak, whatever letter it was written with.
    const std::expected<SymbolTable, std::string> not_weak = listing(file, kind, true);
    if (!not_weak) {
        return not_weak;
    }
    for (auto& [name, definition] : *symbols) {
        if (!not_weak->contains(name)) {
            definition = Definition::Replaceable;
        }
    }
    return symbols;
}

std::expected<ArchiveContent, std::string> SymbolReader::members(const std::filesystem::path& archive) {
    const std::filesystem::path directory = scratch_ / ("archive-" + std::to_string(archives_++));
    std::error_code error;
    if (!std::filesystem::create_directory(directory, error) || error) {
        return std::unexpected("its members cannot be copied out to be read");
    }
    return read_archive(archive, directory);
}

std::expected<SymbolTable, std::string> SymbolReader::listing(const std::filesystem::path& file, NativeKind kind,
                                                              bool no_weak) {
    std::error_code error;
    const std::filesystem::path absolute = std::filesystem::absolute(file, error);
    if (error) {
        return std::unexpected("it has no absolute path");
    }
    std::vector<std::string> arguments = {"-P", "--defined-only", "--extern-only", "--quiet"};
    if (no_weak) {
        arguments.emplace_back("--no-weak");
    }
    if (kind == NativeKind::SharedLibrary) {
        // An ELF shared object's dynamic symbols are what another module
        // binds to; a Mach-O dynamic library has one symbol table, whose
        // external symbols are those it exports.
        const std::expected<std::string, std::string> magic = first_bytes(file, 4);
        if (!magic) {
            return std::unexpected(magic.error());
        }
        if (magic->starts_with("\x7F"
                               "ELF")) {
            arguments.emplace_back("-D");
        }
    }
    arguments.push_back(absolute.string());
    const std::filesystem::path listing = scratch_ / ("symbols-" + std::to_string(listings_++) + ".txt");
    const ProcessResult result = run_capturing_stdout(CPPL_DEFAULT_LLVM_NM, arguments, listing);
    if (!result.started || result.signaled || result.exit_code != 0) {
        return std::unexpected("its symbols cannot be read by '" + std::string(CPPL_DEFAULT_LLVM_NM) + "'" +
                               (result.error.empty() ? std::string{} : ": " + result.error));
    }
    const std::expected<std::string, std::string> text = whole_file(listing, kMaxListingBytes);
    if (!text) {
        return std::unexpected("the listing of its symbols cannot be read: " + text.error());
    }
    SymbolTable symbols;
    std::string_view rest = *text;
    while (!rest.empty()) {
        const std::size_t end = rest.find('\n');
        std::string_view line = rest.substr(0, end);
        rest.remove_prefix(end == std::string_view::npos ? rest.size() : end + 1);
        // A listing written in text mode ends its lines in CR LF.
        if (line.ends_with('\r')) {
            line.remove_suffix(1);
        }
        if (line.empty()) {
            continue;
        }
        // An archive's listing names each member before its symbols.
        if (kind == NativeKind::Archive && line.ends_with(':')) {
            continue;
        }
        const std::optional<Listed> symbol = listed_symbol(line);
        if (!symbol.has_value()) {
            return std::unexpected("a line of the listing of its symbols cannot be read");
        }
        const Definition definition = symbol->type == 'T' ? Definition::Strong : Definition::Replaceable;
        const auto [found, added] = symbols.try_emplace(std::string(symbol->name), definition);
        if (!added && definition == Definition::Strong) {
            found->second = Definition::Strong;
        }
    }
    return symbols;
}

} // namespace cppl::driver::detail
