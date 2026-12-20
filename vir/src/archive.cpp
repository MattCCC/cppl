#include "cppl/vir/archive.hpp"

#include "archive_fields.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/structure.hpp"
#include "cppl/vir/types.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <new>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::vir {
namespace {

constexpr std::string_view magic = "cppl-vir-archive-1 ";
constexpr std::string_view memory_magic = "cppl-vir-archive-2 memory ";

bool has_requests(const Module& module) {
    return std::ranges::any_of(module.functions, [](const auto& function) { return !function.memory_uses.empty(); });
}
constexpr std::size_t trailer = 65; // lowercase SHA-256 and LF
constexpr std::string_view hex = "0123456789abcdef";
constexpr std::size_t max_elements = 65536;
constexpr std::size_t max_storage = std::size_t{64} << 20;
constexpr std::size_t max_string = std::size_t{1} << 20;

void require(bool ok, const char* message) {
    if (!ok)
        throw std::runtime_error(message);
}

// Every enum in the schema has contiguous tags starting at zero except
// IndexOperation, where 23 is reserved. No generic fallback for new enums.
bool known(source::IndexOperation op) {
    return op <= source::IndexOperation::GuardedCall && static_cast<std::uint8_t>(op) != 23;
}
bool known(source::LibraryOperation op) {
    return op <= source::LibraryOperation::ComputeValue;
}
bool known(source::RepresentationKind kind) {
    return kind <= source::RepresentationKind::PrefixEqual;
}
bool known(source::ParameterPassing passing) {
    return passing <= source::ParameterPassing::RvalueReference;
}
bool known(PlaceStep::Kind kind) {
    return kind <= PlaceStep::Kind::SymbolicElement;
}
bool known(PlaceRoot::Kind kind) {
    return kind <= PlaceRoot::Kind::Deref;
}
bool known(Purity purity) {
    return purity <= Purity::Pure;
}
bool known(CapabilityOrigin origin) {
    return origin <= CapabilityOrigin::TrustedLaw;
}
bool known(CapabilityKind kind) {
    return kind <= CapabilityKind::Writable;
}
bool known(InitializedRead::Site site) {
    return site <= InitializedRead::Site::Handed;
}
bool known(Connective::Kind kind) {
    return kind <= Connective::Kind::Equivalence;
}
bool known(BinaryOp op) {
    return op <= BinaryOp::MulOverflows;
}
bool known(Floating::Op op) {
    return op <= Floating::Op::Convert;
}

struct Writer {
    std::string bytes{magic};

    void room(std::size_t count) const {
        require(count <= kMaxArchiveBytes - trailer - bytes.size(), "VIR archive exceeds byte limit");
    }

    template <class Integer> void number(Integer value) {
        std::array<char, 24> buffer{};
        const auto result = std::to_chars(buffer.data(), buffer.data() + buffer.size(), value);
        require(result.ec == std::errc{}, "cannot encode VIR integer");
        const auto length = static_cast<std::size_t>(result.ptr - buffer.data());
        room(length + 1);
        bytes.append(buffer.data(), length);
        bytes.push_back(' ');
    }

    void text(const std::string& value) {
        require(value.size() <= max_string, "VIR string exceeds limit");
        number(value.size());
        room(2 * value.size());
        for (const char c : value) {
            const auto byte = std::bit_cast<std::uint8_t>(c);
            bytes.push_back(hex.at(byte >> 4U));
            bytes.push_back(hex.at(byte & 15U));
        }
    }
};

struct Reader {
    std::string_view input;

    template <class Integer> void number(Integer& value) {
        const auto length = input.substr(0, 22).find(' ');
        require(length != std::string_view::npos && length != 0, "missing or excessive VIR integer");
        const auto token = input.substr(0, length);
        require((token.size() == 1 || !token.starts_with('0')) && !token.starts_with("-0"), "noncanonical VIR integer");
        const auto result = std::from_chars(token.data(), token.data() + token.size(), value);
        require(result.ec == std::errc{} && result.ptr == token.data() + token.size(), "invalid VIR integer");
        input.remove_prefix(length + 1);
    }

    static std::uint8_t nibble(char c) {
        const auto n = hex.find(c);
        require(n != std::string_view::npos, "invalid VIR string octet");
        return static_cast<std::uint8_t>(n);
    }

    void text(std::string& value) {
        std::size_t size = 0;
        number(size);
        require(size <= max_string && size <= input.size() / 2, "truncated or excessive VIR string");
        value.resize(size);
        for (char& byte : value) {
            const auto bits = static_cast<std::uint8_t>((nibble(input.front()) << 4U) | nibble(input.at(1)));
            byte = std::bit_cast<char>(bits);
            input.remove_prefix(2);
        }
    }
};

template <class T, template <class...> class Container> inline constexpr bool is_container = false;
template <template <class...> class Container, class... Args>
inline constexpr bool is_container<Container<Args...>, Container> = true;

template <class Stream> class Codec {
    static constexpr bool reading = std::is_same_v<Stream, Reader>;
    std::size_t remaining_ = max_storage;
    std::size_t depth_ = 0;
    Stream& stream_;
    bool with_requests_;

    // All recursive paths cross one of these four records. Count them
    // before visiting children, including proof arms and bound indices.
    template <class T> void record(T& value) {
        using U = std::remove_const_t<T>;
        constexpr bool nested = std::is_same_v<U, Expr> || std::is_same_v<U, Type> || std::is_same_v<U, ProofStep> ||
                                std::is_same_v<U, source::BoundIndex>;
        if constexpr (nested) {
            require(depth_ < kMaxArchiveDepth, "VIR archive nesting limit");
            ++depth_;
        }
        archive_detail::visit_fields(value, *this);
        if constexpr (std::is_same_v<U, source::BoundIndex>)
            require((value.operation == source::IndexOperation::GuardedCall) == !value.callee.empty(),
                    "invalid dependent call identity");
        if constexpr (nested)
            --depth_;
    }

    template <class T> void sequence(T& values) {
        using Item = typename T::value_type;
        auto count = values.size();
        stream_.number(count);
        require(count <= max_elements && count <= remaining_ / sizeof(Item), "VIR collection exceeds budget");
        remaining_ -= count * sizeof(Item);
        if constexpr (reading) {
            // Every element of a vector in this schema consumes at least
            // one decimal token, even an empty optional or nested vector.
            require(count <= stream_.input.size() / 2, "truncated VIR collection");
            if constexpr (std::is_same_v<Item, source::BoundIndex>)
                values.assign(count, source::BoundIndex{0, 0, 0, false, false});
            else
                values.resize(count);
        }
        for (auto& element : values)
            (*this)(element);
    }

    template <class T, std::size_t... I> static void select(T& value, std::size_t tag, std::index_sequence<I...>) {
        const bool matched = ((tag == I && (value.template emplace<I>(), true)) || ...);
        require(matched, "unknown VIR variant");
    }

    template <class T> void refinement_index(T& value) {
        bool negative = value.negative();
        auto magnitude = value.magnitude();
        (*this)(negative);
        stream_.number(magnitude);
        if constexpr (reading) {
            const auto limit = std::uint64_t{1} << 63U;
            require(!negative || (magnitude != 0 && magnitude <= limit), "invalid negative refinement index");
            if (!negative)
                value = source::RefinementIndex::from_unsigned(magnitude);
            else if (magnitude == limit)
                value = source::RefinementIndex{std::numeric_limits<std::int64_t>::min()};
            else
                value = source::RefinementIndex{-static_cast<std::int64_t>(magnitude)};
        }
    }

  public:
    Codec(Stream& stream, bool with_requests) : stream_(stream), with_requests_(with_requests) {}

    template <class T> void operator()(T& value) {
        using U = std::remove_const_t<T>;
        if constexpr (std::is_same_v<U, bool>) {
            auto bit = static_cast<std::uint8_t>(value);
            stream_.number(bit);
            require(bit <= 1, "invalid VIR Boolean");
            if constexpr (reading)
                value = bit != 0;
        } else if constexpr (std::is_integral_v<U>) {
            stream_.number(value);
        } else if constexpr (std::is_enum_v<U>) {
            auto tag = std::to_underlying(value);
            stream_.number(tag);
            require(known(static_cast<U>(tag)), "unknown VIR enum tag");
            if constexpr (reading)
                value = static_cast<U>(tag);
        } else if constexpr (std::is_same_v<U, std::string>) {
            stream_.text(value);
        } else if constexpr (std::is_same_v<U, std::array<std::uint8_t, 32>>) {
            for (auto& byte : value)
                stream_.number(byte);
        } else if constexpr (std::is_same_v<U, source::RefinementIndex>) {
            refinement_index(value);
        } else if constexpr (std::is_same_v<U, std::vector<MemoryUse>>) {
            if (with_requests_)
                sequence(value);
            else
                require(value.empty(), "archive version 1 cannot carry memory requests");
        } else if constexpr (is_container<U, std::vector>) {
            sequence(value);
        } else if constexpr (is_container<U, std::optional>) {
            bool present = value.has_value();
            (*this)(present);
            if constexpr (reading) {
                if (present)
                    value.emplace();
                else
                    value.reset();
            }
            if (value)
                (*this)(*value);
        } else if constexpr (is_container<U, std::variant>) {
            auto tag = value.index();
            stream_.number(tag);
            if constexpr (reading)
                select(value, tag, std::make_index_sequence<std::variant_size_v<U>>{});
            else
                require(!value.valueless_by_exception(), "empty VIR variant");
            std::visit(*this, value);
        } else {
            record(value);
        }
    }
};

void validate(const Module& module) {
    if (const auto error = check_structure(module))
        throw std::runtime_error(error->reason);
}

} // namespace

std::expected<Archive, std::string> serialize(const Module& module) {
    try {
        const bool memory = has_requests(module);
        Writer writer{std::string(memory ? memory_magic : magic)};
        Codec codec(writer, memory);
        codec(module);
        validate(module);
        const auto digest = source::hash_bytes(writer.bytes);
        writer.bytes += digest.to_hex();
        writer.bytes.push_back('\n');
        return Archive{std::move(writer.bytes), digest};
    } catch (const std::runtime_error& error) {
        return std::unexpected(error.what());
    } catch (const std::bad_alloc&) {
        return std::unexpected("VIR archive allocation failed");
    }
}

std::expected<Module, std::string> deserialize(std::string_view archive) {
    try {
        const bool memory = archive.starts_with(memory_magic);
        const auto header = memory ? memory_magic : magic;
        require(archive.size() <= kMaxArchiveBytes && archive.size() >= header.size() + trailer &&
                    (memory || archive.starts_with(magic)) && archive.ends_with('\n'),
                "invalid VIR archive version, size or framing");
        const auto payload = archive.substr(0, archive.size() - trailer);
        require(source::hash_bytes(payload).to_hex() == archive.substr(payload.size(), 64),
                "VIR archive digest mismatch");
        Reader reader{payload.substr(header.size())};
        Module module;
        Codec codec(reader, memory);
        codec(module);
        require(has_requests(module) == memory, "noncanonical VIR archive version");
        require(reader.input.empty(), "trailing VIR archive data");
        validate(module);
        return module;
    } catch (const std::runtime_error& error) {
        return std::unexpected(error.what());
    } catch (const std::bad_alloc&) {
        return std::unexpected("VIR archive allocation failed");
    }
}

std::expected<source::Digest, std::string> module_digest(const Module& module) {
    auto encoded = serialize(module);
    if (!encoded)
        return std::unexpected(encoded.error());
    return encoded->digest;
}

} // namespace cppl::vir
