#include "io.hpp"

#include "cppl/source/digest.hpp"

#include <array>
#include <charconv>
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <functional>
#include <ios>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <zlib.h>
namespace math {
Path home;
void check(bool valid, const string& why) {
    if (!valid)
        throw std::runtime_error(why);
}
size_t number(string_view text) {
    size_t v = 0;
    check(!text.empty() && (text.size() == 1 || text.front() != '0'), "invalid number");
    auto end = text.data() + text.size();
    auto result = std::from_chars(text.data(), end, v);
    check(result.ec == std::errc{} && result.ptr == end && v <= (1ULL << 53) - 1, "invalid index");
    return v;
}
Strings split(string_view text, char sep) {
    Strings result;
    size_t pos = 0;
    for (;;) {
        auto next = text.find(sep, pos);
        result.emplace_back(text.substr(pos, next - pos));
        if (next == string_view::npos)
            return result;
        pos = next + 1;
    }
}
string hex(string_view bytes) {
    constexpr string_view digits = "0123456789abcdef";
    string out;
    for (unsigned char c : bytes) {
        out += digits[c >> 4];
        out += digits[c & 15];
    }
    return out;
}
string digest(string_view data) {
    return cppl::source::hash_bytes(data).to_hex();
}
string contents(const Path& file) {
    const auto size = std::filesystem::file_size(file);
    check(size <= (1ULL << 33), "file too large");
    std::ifstream in(file, std::ios::binary);
    string data(size, '\0');
    check(bool(in.read(data.data(), static_cast<std::streamsize>(size))) && in.peek() == std::char_traits<char>::eof(),
          "read " + file.string());
    return data;
}
std::ofstream create(const Path& file) {
    check(!std::filesystem::exists(file), "already exists " + file.string());
    std::ofstream out(file, std::ios::binary);
    out.exceptions(std::ios::failbit | std::ios::badbit);
    return out;
}
void save(const Path& file, string_view bytes) {
    auto out = create(file);
    out << bytes;
    out.close();
}
void rows(const Path& file, const std::function<void(const string&)>& fn) {
    std::ifstream in(file);
    check(bool(in), "cannot open " + file.string());
    string line;
    while (std::getline(in, line))
        fn(line);
    check(in.eof() && !in.bad(), "read " + file.string());
}
void compressed(const Path& file, const std::function<void(string_view)>& fn) {
    struct Stream {
        gzFile input;
        ~Stream() {
            if (input)
                gzclose(input);
        }
    } stream{gzopen(file.c_str(), "rb")};
    check(stream.input != nullptr, "open " + file.string());
    std::array<char, 65536> buf;
    string pending;
    for (;;) {
        int n = gzread(stream.input, buf.data(), buf.size());
        check(n >= 0, "gzip read");
        if (!n)
            break;
        string_view part(buf.data(), static_cast<size_t>(n));
        for (;;) {
            auto pos = part.find('\n');
            pending += part.substr(0, pos);
            check(pending.size() < 536870912, "gzip line too long");
            if (pos == string_view::npos)
                break;
            fn(pending);
            pending.clear();
            part.remove_prefix(pos + 1);
        }
    }
    check(gzclose(std::exchange(stream.input, nullptr)) == Z_OK && pending.empty(), "truncated gzip input");
}
namespace {
void input(z_stream& s, string_view bytes) {
    check(bytes.size() <= std::numeric_limits<uInt>::max(), "gzip member too large");
    s.next_in = reinterpret_cast<Bytef*>(const_cast<char*>(bytes.data()));
    s.avail_in = static_cast<uInt>(bytes.size());
}
} // namespace
string member(string_view data) {
    z_stream s{};
    input(s, data);
    check(deflateInit2(&s, 3, Z_DEFLATED, MAX_WBITS + 16, 8, Z_DEFAULT_STRATEGY) == Z_OK, "deflate init");
    struct Guard {
        z_stream& s;
        ~Guard() {
            deflateEnd(&s);
        }
    } guard{s};
    string out(deflateBound(&s, data.size()), '\0');
    check(out.size() <= std::numeric_limits<uInt>::max(), "gzip member overflow");
    s.next_out = reinterpret_cast<Bytef*>(out.data());
    s.avail_out = static_cast<uInt>(out.size());
    check(deflate(&s, Z_FINISH) == Z_STREAM_END, "deflate");
    out.resize(s.total_out);
    return out;
}
string inflate_member(string_view bytes) {
    z_stream s{};
    input(s, bytes);
    check(inflateInit2(&s, MAX_WBITS + 16) == Z_OK, "inflate init");
    struct Guard {
        z_stream& s;
        ~Guard() {
            inflateEnd(&s);
        }
    } guard{s};
    std::array<char, 65536> buf;
    string out;
    for (;;) {
        s.next_out = reinterpret_cast<Bytef*>(buf.data());
        s.avail_out = buf.size();
        const int status = inflate(&s, Z_NO_FLUSH);
        check(status == Z_OK || status == Z_STREAM_END, "corrupt member");
        out.append(buf.data(), buf.size() - s.avail_out);
        check(out.size() <= 536870912, "oversize member");
        if (status == Z_STREAM_END)
            break;
    }
    check(!s.avail_in, "trailing member");
    return out;
}
} // namespace math
