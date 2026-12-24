// The comments between the tokens of a construct this layer writes out anew:
// none is dropped, and each keeps its place.

#include "cppl/formatter/format.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "format_detail.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <iterator>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::formatter::detail {

namespace {

// Whether the line break at `offset` stands inside a block comment. One that
// follows a line comment does not: the comment ends before it.
bool within_comment(const std::vector<source::ByteSpan>& comments, std::size_t offset) {
    const auto next =
        std::ranges::upper_bound(comments, offset, {}, [](source::ByteSpan comment) { return comment.offset; });
    return next != comments.begin() && offset < std::prev(next)->end();
}

// The lines of [from, to), each without the whitespace around it, blank ones
// left out. A line break inside a block comment ends no line.
std::vector<source::ByteSpan> lines_between(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                            std::size_t from, std::size_t to) {
    std::vector<source::ByteSpan> lines;
    for (std::size_t begin = from; begin < to;) {
        std::size_t end = text.find('\n', begin);
        while (end < to && within_comment(comments, end)) {
            end = text.find('\n', end + 1);
        }
        end = std::min(end, to);
        const std::string_view line = text.substr(begin, end - begin);
        if (const std::size_t first = line.find_first_not_of(" \t\r"); first != std::string_view::npos) {
            lines.push_back({begin + first, line.find_last_not_of(" \t\r") - first + 1});
        }
        begin = end + 1;
    }
    return lines;
}

// The comments in `line` as they read with the first of them at `column`: the
// lines a block comment goes on over move by as many columns as it does, and
// lose whitespace only.
std::string moved_line(std::string_view text, source::ByteSpan line, std::size_t column) {
    const std::size_t written = line_start_column(text, line.offset);
    std::string moved;
    std::size_t cursor = line.offset;
    for (std::size_t newline = text.find('\n', cursor); newline < line.end(); newline = text.find('\n', cursor)) {
        moved.append(text.substr(cursor, newline + 1 - cursor));
        cursor = newline + 1;
        if (column > written && text[cursor] != '\n' && text[cursor] != '\r') {
            moved.append(column - written, ' ');
        }
        for (std::size_t left = written; left > column && (text[cursor] == ' ' || text[cursor] == '\t'); --left) {
            ++cursor;
        }
    }
    moved.append(text.substr(cursor, line.end() - cursor));
    return moved;
}

} // namespace

std::size_t end_column(std::string_view written, std::size_t column) {
    const std::size_t newline = written.rfind('\n');
    return newline == std::string_view::npos ? column + written.size() : written.size() - newline - 1;
}

bool ends_in_line_comment(std::string_view text, const std::vector<source::ByteSpan>& comments, std::size_t offset) {
    const std::size_t last = offset == 0 ? std::string_view::npos : text.find_last_not_of(" \t\r\n", offset - 1);
    if (last == std::string_view::npos) {
        return false;
    }
    return std::ranges::any_of(comments, [&](source::ByteSpan comment) {
        return comment.offset <= last && last < comment.end() && text.substr(comment.offset, 2) == "//";
    });
}

std::size_t gap_end(std::string_view text, const std::vector<source::ByteSpan>& comments, std::size_t offset) {
    auto comment = std::ranges::lower_bound(comments, offset, {}, [](source::ByteSpan span) { return span.offset; });
    for (; offset < text.size(); ++offset) {
        if (comment != comments.end() && comment->offset == offset) {
            offset = comment->end() - 1;
            ++comment;
        } else if (!is_horizontal_or_newline(text[offset])) {
            break;
        }
    }
    return offset;
}

std::size_t gap_begin(std::string_view text, const std::vector<source::ByteSpan>& comments, std::size_t offset) {
    auto comment = std::ranges::lower_bound(comments, offset, {}, [](source::ByteSpan span) { return span.offset; });
    for (; offset > 0; --offset) {
        if (comment != comments.begin() && std::prev(comment)->end() == offset) {
            --comment;
            offset = comment->offset + 1;
        } else if (!is_horizontal_or_newline(text[offset - 1])) {
            break;
        }
    }
    return offset;
}

GapComments gap_comments(std::string_view text, const std::vector<source::ByteSpan>& comments, std::size_t from,
                         std::size_t to, std::size_t column, std::size_t end) {
    GapComments gap;
    const std::size_t line_break = text.find('\n', from);
    for (const source::ByteSpan line : lines_between(text, comments, from, to)) {
        if (line.offset < line_break) {
            gap.same_line += ' ';
            gap.same_line += moved_line(text, line, end + 1);
        } else {
            gap.lines += '\n';
            gap.lines += std::string(column, ' ');
            gap.lines += moved_line(text, line, column);
        }
    }
    return gap;
}

std::string gap_on_line(std::string_view text, const std::vector<source::ByteSpan>& comments, std::size_t from,
                        std::size_t to, std::size_t column) {
    std::string gap = " ";
    for (const source::ByteSpan line : lines_between(text, comments, from, to)) {
        gap += text.substr(line.offset, line.length);
        gap += ends_in_line_comment(text, comments, line.end()) ? '\n' + std::string(column, ' ') : " ";
    }
    return gap;
}

std::string with_moved_comments(std::string_view text, const std::vector<source::ByteSpan>& comments,
                                source::ByteSpan span, std::string_view laid_out, std::size_t column) {
    const frontend::TokenStream stream = frontend::lex(laid_out, "");
    auto written =
        std::ranges::lower_bound(comments, span.offset, {}, [](source::ByteSpan comment) { return comment.offset; });
    std::string moved;
    std::size_t cursor = 0;
    for (const source::ByteSpan comment : stream.comments()) {
        if (written == comments.end()) {
            break;
        }
        moved.append(laid_out.substr(cursor, comment.offset - cursor));
        moved += moved_line(text, *written, end_column(moved, column));
        cursor = comment.end();
        ++written;
    }
    moved.append(laid_out.substr(cursor));
    return moved;
}

bool on_one_line(std::string_view text, const std::vector<source::ByteSpan>& comments, source::ByteSpan span) {
    const std::vector<source::ByteSpan> lines = lines_between(text, comments, span.offset, span.end());
    return std::ranges::all_of(lines, [&](source::ByteSpan line) {
        return line.offset == lines.front().offset || text.substr(line.offset, 2) == "//" ||
               ends_in_line_comment(text, comments, line.offset);
    });
}

source::ByteSpan widen_over_comments(const frontend::TokenStream& stream, source::ByteSpan span) {
    const std::vector<frontend::Token>& tokens = stream.tokens();
    const auto offset_of = [](const frontend::Token& token) {
        return token.span.offset;
    };
    const auto first = std::ranges::lower_bound(tokens, span.offset, {}, offset_of);
    const auto next = std::ranges::lower_bound(tokens, span.end(), {}, offset_of);
    const std::size_t before = first == tokens.begin() ? 0 : std::prev(first)->span.end();
    const std::size_t after = next == tokens.end() ? stream.text().size() : next->span.offset;
    std::size_t begin = span.offset;
    std::size_t end = span.end();
    for (const source::ByteSpan comment : stream.comments()) {
        if (comment.offset >= before && comment.offset < begin) {
            begin = comment.offset;
        } else if (comment.offset >= end && comment.offset < after) {
            end = comment.end();
        }
    }
    return {begin, end - begin};
}

bool keeps_every_byte(std::string_view text, const FormatEdit& edit) {
    std::array<std::ptrdiff_t, 256> balance{};
    for (const char byte : text.substr(edit.span.offset, edit.span.length)) {
        ++balance[static_cast<unsigned char>(byte)];
    }
    for (const char byte : edit.replacement) {
        --balance[static_cast<unsigned char>(byte)];
    }
    for (const char whitespace : {' ', '\t', '\r', '\n'}) {
        balance[static_cast<unsigned char>(whitespace)] = 0;
    }
    return std::ranges::all_of(balance, [](std::ptrdiff_t count) { return count == 0; });
}

} // namespace cppl::formatter::detail
