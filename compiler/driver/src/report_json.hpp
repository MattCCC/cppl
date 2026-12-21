#pragma once

#include "cppl/artifact/interface.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/location.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

// A JSON document written in one pass, members and elements each on a line of
// their own, indented two spaces a level. Keys and strings go through the same
// encoding, so nothing a caller passes can close a string early.
class Writer {
  public:
    void begin_object() {
        open('{', '}');
    }

    void end_object() {
        close();
    }

    void begin_array() {
        open('[', ']');
    }

    void end_array() {
        close();
    }

    void key(std::string_view name) {
        separate();
        quote(name);
        text_ += ": ";
        after_key_ = true;
    }

    void string(std::string_view value) {
        before_value();
        quote(value);
    }

    void number(std::uint64_t value) {
        before_value();
        text_ += std::to_string(value);
    }

    void boolean(bool value) {
        before_value();
        text_ += value ? "true" : "false";
    }

    void null() {
        before_value();
        text_ += "null";
    }

    [[nodiscard]] std::string take() && {
        text_ += '\n';
        return std::move(text_);
    }

  private:
    struct Frame {
        char closing = '}';
        std::size_t count = 0;
    };

    void open(char opening, char closing) {
        before_value();
        text_ += opening;
        frames_.push_back(Frame{closing, 0});
    }

    void close() {
        const Frame frame = frames_.back();
        frames_.pop_back();
        if (frame.count > 0) {
            newline();
        }
        text_ += frame.closing;
    }

    // A value directly after its key continues that line; any other value is
    // the next element of the array it stands in.
    void before_value() {
        if (after_key_) {
            after_key_ = false;
            return;
        }
        if (!frames_.empty()) {
            separate();
        }
    }

    void separate() {
        Frame& frame = frames_.back();
        if (frame.count++ > 0) {
            text_ += ',';
        }
        newline();
    }

    void newline() {
        text_ += '\n';
        text_.append(2 * frames_.size(), ' ');
    }

    // The displayed form leaves only printable ASCII other than `%`, so the
    // quotation mark and the backslash are the two characters JSON needs
    // escaped among what remains (RFC 8259, section 7).
    void quote(std::string_view value) {
        text_ += '"';
        for (const char character : artifact::displayed(value)) {
            if (character == '"' || character == '\\') {
                text_ += '\\';
            }
            text_ += character;
        }
        text_ += '"';
    }

    std::string text_;
    std::vector<Frame> frames_;
    bool after_key_ = false;
};

// How a JSON report spells a claim's kind (result_json.cpp).
[[nodiscard]] std::string_view spelled(obligations::ClaimKind kind);

inline void location(Writer& json, const source::SourceLocation& where) {
    json.begin_object();
    json.key("file");
    json.string(where.file);
    json.key("line");
    json.number(where.line);
    json.key("column");
    json.number(where.column);
    json.end_object();
}

inline void optional_string(Writer& json, const std::string& value) {
    if (value.empty()) {
        json.null();
    } else {
        json.string(value);
    }
}

} // namespace cppl::driver::detail
