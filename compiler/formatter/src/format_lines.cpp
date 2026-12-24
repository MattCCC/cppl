// The line endings of a document: LF, CR LF, or some of each.

#include "cppl/formatter/format.hpp"
#include "cppl/source/location.hpp"
#include "format_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::formatter::detail {

namespace {

// `text` with CR LF for every LF.
std::string with_returns(std::string_view text) {
    std::string out;
    out.reserve(text.size());
    for (const char c : text) {
        if (c == '\n') {
            out += '\r';
        }
        out += c;
    }
    return out;
}

} // namespace

LineEndings::LineEndings(std::string_view document) {
    text_.reserve(document.size());
    std::size_t lines = 0;
    for (std::size_t at = 0; at < document.size(); ++at) {
        if (document.substr(at, 2) == "\r\n") {
            returns_.push_back(text_.size());
            continue;
        }
        lines += document[at] == '\n' ? 1U : 0U;
        text_ += document[at];
    }
    crlf_ = returns_.size() > lines - returns_.size();
}

source::ByteSpan LineEndings::in_text(source::ByteSpan span) const {
    const auto offset = [&](std::size_t at) {
        std::size_t dropped = 0;
        while (dropped < returns_.size() && returns_[dropped] + dropped < at) {
            ++dropped;
        }
        return at - dropped;
    };
    const std::size_t begin = offset(span.offset);
    return {begin, offset(span.end()) - begin};
}

source::ByteSpan LineEndings::in_document(source::ByteSpan span) const {
    const auto offset = [&](std::size_t at) {
        return at + static_cast<std::size_t>(std::ranges::lower_bound(returns_, at) - returns_.begin());
    };
    const std::size_t begin = offset(span.offset);
    return {begin, offset(span.end()) - begin};
}

std::vector<FormatEdit> LineEndings::in_document(std::vector<FormatEdit> edits,
                                                 const std::vector<source::ByteSpan>& ranges) const {
    std::vector<FormatEdit> endings;
    for (std::size_t at = text_.find('\n'); at != std::string::npos; at = text_.find('\n', at + 1)) {
        const source::ByteSpan line_break{at, 1};
        const auto reaches = [&](source::ByteSpan span) {
            return spans_overlap(span, line_break);
        };
        if (std::ranges::binary_search(returns_, at) != crlf_ &&
            (ranges.empty() || std::ranges::any_of(ranges, reaches)) &&
            std::ranges::none_of(edits, reaches, &FormatEdit::span)) {
            endings.push_back({line_break, "\n"});
        }
    }
    edits.insert(edits.end(), std::make_move_iterator(endings.begin()), std::make_move_iterator(endings.end()));
    std::ranges::sort(edits, comes_before);
    for (FormatEdit& edit : edits) {
        edit.span = in_document(edit.span);
        if (crlf_) {
            edit.replacement = with_returns(edit.replacement);
        }
    }
    return edits;
}

} // namespace cppl::formatter::detail
