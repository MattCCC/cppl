#include "cppl/resource/models/configuration.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>

namespace cppl::resource::models {

namespace {

// A macro's value as a decimal number with an optional `L` suffix, as the
// standard library and the compiler define these; nothing for anything else,
// and nothing for a number too long to be one of them.
std::optional<std::uint32_t> decimal(std::string_view text) {
    if (text.ends_with('L')) {
        text.remove_suffix(1);
    }
    constexpr std::size_t kMaxDigits = 9;
    if (text.empty() || text.size() > kMaxDigits) {
        return std::nullopt;
    }
    std::uint32_t value = 0;
    for (const char digit : text) {
        if (digit < '0' || digit > '9') {
            return std::nullopt;
        }
        value = (value * 10U) + static_cast<std::uint32_t>(digit - '0');
    }
    return value;
}

std::string shown(const std::optional<std::string>& value) {
    return value.has_value() ? "'" + *value + "'" : std::string("undefined");
}

std::expected<Standard, std::string> standard_of(const std::optional<std::string>& cplusplus) {
    const std::optional<std::uint32_t> value = cplusplus.has_value() ? decimal(*cplusplus) : std::nullopt;
    if (value == 201703U) {
        return Standard::Cxx17;
    }
    if (value == 202002U) {
        return Standard::Cxx20;
    }
    if (value == 202302U) {
        return Standard::Cxx23;
    }
    if (value == 202400U) {
        return Standard::Cxx26;
    }
    return std::unexpected(
        "the library models are stated for C++17, C++20, C++23 and Clang 22 C++26, and the unit is compiled "
        "with __cplusplus " +
        shown(cplusplus) + " (SPEC.md STDOBL-044)");
}

std::string release_bounds(LibraryFamily family) {
    return family == LibraryFamily::Libstdcxx
               ? std::to_string(kOldestLibstdcxx) + " to " + std::to_string(kNewestLibstdcxx)
               : std::to_string(kOldestLibcxx) + " to " + std::to_string(kNewestLibcxx);
}

std::expected<std::uint32_t, std::string> bounded_release(LibraryFamily family, std::optional<std::uint32_t> release,
                                                          const std::string& macro, const std::string& value) {
    const bool gnu = family == LibraryFamily::Libstdcxx;
    const std::uint32_t oldest = gnu ? kOldestLibstdcxx : kOldestLibcxx;
    const std::uint32_t newest = gnu ? kNewestLibstdcxx : kNewestLibcxx;
    if (!release.has_value() || *release < oldest || *release > newest) {
        return std::unexpected("the library models are bound to " + describe(family) + " releases " +
                               release_bounds(family) + ", and the unit's headers define " + macro + " " + value +
                               " (SPEC.md STDOBL-044)");
    }
    return *release;
}

// libc++'s major release: `_LIBCPP_VERSION` is MMmmpp from release 16 on.
std::optional<std::uint32_t> libcxx_major(std::optional<std::uint32_t> version) {
    constexpr std::uint32_t kSixDigits = 100000;
    constexpr std::uint32_t kMajor = 10000;
    if (!version.has_value() || *version < kSixDigits) {
        return std::nullopt;
    }
    return *version / kMajor;
}

} // namespace

std::expected<std::uint32_t, std::string> libcxx_release(const LibraryMacros& macros) {
    if (!macros.libcpp_version || macros.glibcxx_release || macros.msvc_stl_version)
        return std::unexpected("the headers do not identify libc++ unambiguously (SPEC.md STDOBL-044)");
    if (macros.libcpp_abi_version != std::optional<std::string>("1")) {
        return std::unexpected("the library models are bound to libc++'s stable ABI, version 1, and the unit's "
                               "headers define _LIBCPP_ABI_VERSION " +
                               shown(macros.libcpp_abi_version) + " (SPEC.md STDOBL-044)");
    }
    return bounded_release(LibraryFamily::Libcxx, libcxx_major(decimal(*macros.libcpp_version)), "_LIBCPP_VERSION",
                           *macros.libcpp_version);
}

std::expected<Configuration, std::string> read_configuration(const LibraryMacros& macros) {
    const std::expected<Standard, std::string> standard = standard_of(macros.cplusplus);
    if (!standard.has_value()) {
        return std::unexpected(standard.error());
    }
    Configuration configuration;
    configuration.standard = *standard;

    const bool gnu = macros.glibcxx_release.has_value();
    const bool llvm = macros.libcpp_version.has_value();
    if (gnu && llvm) {
        return std::unexpected("the unit's headers define both _GLIBCXX_RELEASE and _LIBCPP_VERSION, so which "
                               "standard library it uses is not known (SPEC.md STDOBL-044)");
    }
    if (gnu) {
        if (macros.glibcxx_debug.has_value()) {
            return std::unexpected("libstdc++'s debug mode (_GLIBCXX_DEBUG) has containers and iterators of its own, "
                                   "which no library model is bound to (SPEC.md STDOBL-044)");
        }
        // The old string ABI's strings are copy-on-write: a copy shares the
        // characters, and a non-const access of one copy reallocates them,
        // which STDOBL-052 does not state. Only the C++11 ABI says otherwise.
        if (macros.glibcxx_cxx11_abi != std::optional<std::string>("1")) {
            return std::unexpected("the library models are bound to libstdc++'s C++11 string ABI, and the unit's "
                                   "headers define _GLIBCXX_USE_CXX11_ABI " +
                                   shown(macros.glibcxx_cxx11_abi) + " (SPEC.md STDOBL-044)");
        }
        configuration.family = LibraryFamily::Libstdcxx;
        const std::expected<std::uint32_t, std::string> release = bounded_release(
            configuration.family, decimal(*macros.glibcxx_release), "_GLIBCXX_RELEASE", *macros.glibcxx_release);
        if (!release.has_value()) {
            return std::unexpected(release.error());
        }
        configuration.release = *release;
        return configuration;
    }
    if (llvm) {
        configuration.family = LibraryFamily::Libcxx;
        const auto release = libcxx_release(macros);
        if (!release.has_value()) {
            return std::unexpected(release.error());
        }
        configuration.release = *release;
        return configuration;
    }
    if (macros.msvc_stl_version.has_value()) {
        return std::unexpected("the library models are bound to libstdc++ and libc++, and the unit uses the Microsoft "
                               "STL (_MSVC_STL_VERSION " +
                               *macros.msvc_stl_version + ") (SPEC.md STDOBL-044)");
    }
    return std::unexpected("the unit's headers identify no standard library the library models are bound to: "
                           "neither _GLIBCXX_RELEASE nor _LIBCPP_VERSION is defined (SPEC.md STDOBL-044)");
}

std::string describe(Standard standard) {
    switch (standard) {
        case Standard::Cxx17:
            return "c++17";
        case Standard::Cxx20:
            return "c++20";
        case Standard::Cxx23:
            return "c++23";
        case Standard::Cxx26:
            return "c++26";
    }
    return "an unknown standard";
}

std::string describe(LibraryFamily family) {
    switch (family) {
        case LibraryFamily::Libstdcxx:
            return "libstdc++";
        case LibraryFamily::Libcxx:
            return "libc++";
    }
    return "an unknown library";
}

std::string describe(const Configuration& configuration) {
    return describe(configuration.standard) + ", " + describe(configuration.family) + " " +
           std::to_string(configuration.release);
}

} // namespace cppl::resource::models
