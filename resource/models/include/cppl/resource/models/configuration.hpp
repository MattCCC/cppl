#pragma once

#include <cstdint>
#include <expected>
#include <optional>
#include <string>

namespace cppl::resource::models {

// The configuration a library model is bound to (SPEC.md STDOBL-044; RFC 0031
// MSP-028): the C++ standard the unit is compiled in and the standard library
// its headers resolve to, read from the compile Clang performs, never assumed.
//
// A model states what the standard specifies for an operation in that
// standard. That the library the unit resolves to implements it so is a
// trusted assumption about that library's release (MSP-053 b), so the release
// is part of what the model is bound to, and a library or a release no model
// is bound to is refused by name rather than given the nearest one's.

// The standards the models are stated for.
enum class Standard : std::uint8_t {
    Cxx17,
    Cxx20,
    Cxx23,
    Cxx26,
};

// The standard libraries the models are bound to.
enum class LibraryFamily : std::uint8_t {
    Libstdcxx, // GNU libstdc++, identified by `_GLIBCXX_RELEASE`
    Libcxx,    // LLVM libc++, identified by `_LIBCPP_VERSION`
};

// The releases of each library the models are bound to, inclusive. A release
// outside them is refused: a release the models were not reviewed against
// may implement an operation otherwise.
inline constexpr std::uint32_t kOldestLibstdcxx = 11;
inline constexpr std::uint32_t kNewestLibstdcxx = 16;
inline constexpr std::uint32_t kOldestLibcxx = 16;
inline constexpr std::uint32_t kNewestLibcxx = 22;

struct Configuration {
    Standard standard = Standard::Cxx17;
    LibraryFamily family = LibraryFamily::Libstdcxx;
    // The library's major release: `_GLIBCXX_RELEASE`, or the major version
    // `_LIBCPP_VERSION` encodes.
    std::uint32_t release = 0;

    friend bool operator==(const Configuration&, const Configuration&) = default;
};

// The values a unit's `-E -dM` dump defines for the macros the configuration
// is read from, each absent where the dump defines none. The dump is of the
// unit itself, with its own arguments, after its standard-library headers:
// only they define the library's macros.
struct LibraryMacros {
    std::optional<std::string> cplusplus;          // `__cplusplus`
    std::optional<std::string> glibcxx_release;    // `_GLIBCXX_RELEASE`
    std::optional<std::string> glibcxx_debug;      // `_GLIBCXX_DEBUG`
    std::optional<std::string> glibcxx_cxx11_abi;  // `_GLIBCXX_USE_CXX11_ABI`
    std::optional<std::string> libcpp_version;     // `_LIBCPP_VERSION`
    std::optional<std::string> libcpp_abi_version; // `_LIBCPP_ABI_VERSION`
    std::optional<std::string> msvc_stl_version;   // `_MSVC_STL_VERSION`
};

// The configuration `macros` show. Refused, naming what it is not bound to:
// a standard other than C++17, C++20, C++23 or Clang 22 C++26; no standard library, or one
// other than libstdc++ or libc++; a release outside the bounds above;
// libstdc++'s debug mode, whose containers are other class templates with
// other iterators; libstdc++ without its C++11 string ABI, whose strings share
// their characters between copies, which [string.require] forbids; and a
// libc++ ABI other than its stable one, under which the iterators of a
// contiguous container are other types.
[[nodiscard]] std::expected<Configuration, std::string> read_configuration(const LibraryMacros& macros);

// The stable libc++ release used by the public value models. The memory
// profile additionally limits the language standards it certifies.
[[nodiscard]] std::expected<std::uint32_t, std::string> libcxx_release(const LibraryMacros& macros);

// The configuration in the words a model's implementation identity and the
// trust report use: `c++20`, `libstdc++ 16`, `c++20, libstdc++ 16`.
[[nodiscard]] std::string describe(Standard standard);
[[nodiscard]] std::string describe(LibraryFamily family);
[[nodiscard]] std::string describe(const Configuration& configuration);

} // namespace cppl::resource::models
