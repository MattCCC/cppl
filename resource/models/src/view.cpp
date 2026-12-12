// The summaries of std::span<T>, std::array<T, N> and the contiguous iterators
// (SPEC.md STDOBL-053 to STDOBL-055, STDOBL-060, STDOBL-061).
//
// A span owns nothing: its pin is the range [a, a+m] of the storage it views,
// and an operation that reaches an element requires a chunk of exactly that
// range to be held alive (RFC 0031 MSP-045), so a span whose storage was
// replaced or ended reaches nothing. An array's elements are leaves of its own
// object. An iterator is a pointer value whose provenance is its range; every
// operation on one requires a chunk of exactly that range to be held alive, so
// an iterator into replaced storage is refused wherever it is used.

#include "build.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/summaries.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <expected>
#include <optional>
#include <string>
#include <utility>

namespace cppl::resource::models::detail {

namespace {

using O = Operation;

// A view: the span's `data`, the region it views, and the range [a, a+m].
struct View {
    PointerVar data;
    RegionVar region;
    kernel::Term start;
    kernel::Term size;
};

View held_view(Layout& layout) {
    View made;
    made.data = layout.pointer();
    made.region = layout.region();
    made.start = layout.ghost();
    made.size = layout.ghost();
    return made;
}

Guarded pin_of(const View& view) {
    return pin(view.data, view.region, view.start, plus(view.start, view.size));
}

Footprint range_of(const View& view) {
    return span_of(view.region, view.start, plus(view.start, view.size));
}

// A new span at `destination`, viewing [start, start+size) of `region`.
void make_span(Summary& made, Layout& layout, const Place& destination, Version before, RegionVar region,
               const kernel::Term& start, const kernel::Term& size) {
    keep(made, destination, Fraction::whole(), ObjectState::Absent, before, layout.version());
    made.normal.state.guarded.push_back(pin(layout.pointer_result(), region, start, plus(start, size)));
}

std::expected<void, std::string> refuse_throwing(const SpecializationKey& key, const Statement& statement) {
    if (exit_of(key, statement) == Exit::Replaced) {
        return std::unexpected(subject(key) +
                               " is stated to throw nothing, and the declaration the call resolves to lets an "
                               "exception out, which no state is stated for (SPEC.md STDOBL-049)");
    }
    if (key.object != Holding::Known || key.operand != Holding::Known) {
        return std::unexpected(subject(key) + " is stated only for an object and operand the caller holds as "
                                              "the model states them (SPEC.md STDOBL-057)");
    }
    return {};
}

Built span_summary(const SpecializationKey& key) {
    Summary made;
    Layout layout(made);
    const Operation operation = key.operation;
    kernel::Term first = integer(0);
    kernel::Term second = integer(0);
    const bool counted = operation == O::Subspan && key.arguments == 2;
    if (operation == O::FromPointer || operation == O::Subscript || operation == O::First || operation == O::Last ||
        operation == O::Subspan) {
        first = layout.logical();
    }
    if (counted) {
        second = layout.logical();
    }
    if (operation == O::Subspan && key.arguments != 1 && key.arguments != 2) {
        return std::unexpected("subspan of " + std::to_string(key.arguments) +
                               " arguments is not stated (SPEC.md STDOBL-060)");
    }

    const Place self = place(layout, key.object_leaves);
    switch (operation) {
        case O::DefaultConstruct: {
            const Version before = layout.version();
            const RegionVar nothing = layout.fresh();
            make_span(made, layout, self, before, nothing, integer(0), integer(0));
            return made;
        }
        case O::FromContainer: {
            if (key.source == Family::Vector) {
                const Place source = place(layout, key.operand_leaves);
                Elements elements;
                elements.elems = layout.pointer();
                elements.region = layout.region();
                elements.size = layout.ghost();
                const Version before = layout.version();
                made.pre.provenance.push_back(designation(source));
                const Chunk storage = chunk(whole_of(source), kHalf, ObjectState::Initialized, layout.version());
                made.pre.chunks.push_back(storage);
                made.pre.guarded.push_back(pin_of(elements));
                made.normal.state.chunks.push_back(storage);
                made.normal.state.guarded.push_back(pin_of(elements));
                make_span(made, layout, self, before, elements.region, integer(0), elements.size);
                return made;
            }
            if (key.source == Family::Array) {
                if (key.extent == 0 || key.operand_leaves != key.extent) {
                    return std::unexpected("a span of std::array<T, " + std::to_string(key.extent) + "> of " +
                                           std::to_string(key.operand_leaves) +
                                           " leaves is not stated (SPEC.md STDOBL-061)");
                }
                const Place source = place(layout, key.operand_leaves);
                const Version before = layout.version();
                made.pre.provenance.push_back(designation(source));
                made.live.push_back(whole_of(source));
                make_span(made, layout, self, before, source.region, source.offset,
                          integer(static_cast<kernel::Wide>(key.extent)));
                return made;
            }
            return std::unexpected(subject(key) + " from " +
                                   (key.source.has_value() ? describe(*key.source) : std::string("no container")) +
                                   " is not stated: a span views a vector's or an array's elements (SPEC.md "
                                   "STDOBL-060)");
        }
        case O::FromPointer: {
            // span(p, count): a live range [a, a+count) within p's array object.
            const PointerVar pointer = layout.pointer();
            const RegionVar region = layout.region();
            const kernel::Term at = layout.ghost();
            const kernel::Term lo = layout.ghost();
            const kernel::Term hi = layout.ghost();
            const Version before = layout.version();
            made.pre.provenance.push_back(points(pointer, region, at, lo, hi));
            made.preconditions.push_back(below(integer(0), first));
            made.preconditions.push_back(at_most(plus(at, first), hi));
            made.live.push_back(span_of(region, at, plus(at, first)));
            make_span(made, layout, self, before, region, at, first);
            return made;
        }
        default:
            break;
    }

    // Every other operation is made on a span the caller holds, but for the
    // span a copy constructs.
    const bool assigns = operation == O::CopyAssign;
    const bool copies = operation == O::CopyConstruct || assigns;
    const bool makes = operation == O::First || operation == O::Last || operation == O::Subspan;
    const View held = operation != O::CopyConstruct ? held_view(layout) : View{};
    const Place other = copies || makes ? place(layout, key.object_leaves) : Place{};
    const View others = copies ? held_view(layout) : View{};
    const Version before = layout.version();
    if (copies) {
        // `self` is the span made or assigned; `other` the one copied.
        const Version read = layout.version();
        made.pre.provenance.push_back(designation(other));
        made.pre.chunks.push_back(chunk(whole_of(other), kHalf, ObjectState::Initialized, read));
        made.normal.state.chunks.push_back(made.pre.chunks.back());
        made.pre.guarded.push_back(pin_of(others));
        made.normal.state.guarded.push_back(pin_of(others));
        if (assigns) {
            made.pre.guarded.push_back(pin_of(held)); // the view it had is dropped
        }
        keep(made, self, Fraction::whole(), assigns ? ObjectState::Initialized : ObjectState::Absent, before,
             layout.version());
        made.normal.state.guarded.push_back(
            pin(layout.pointer_result(), others.region, others.start, plus(others.start, others.size)));
        return made;
    }
    const View& view = held;
    keep(made, self, kHalf, ObjectState::Initialized, before, before);
    made.pre.guarded.push_back(pin_of(view));
    made.normal.state.guarded.push_back(pin_of(view));
    const kernel::Term& a = view.start;
    const kernel::Term& m = view.size;
    const auto element = [&](kernel::Term offset) {
        made.normal.state.provenance.push_back(
            points(layout.pointer_result(), view.region, std::move(offset), a, plus(a, m)));
    };
    switch (operation) {
        case O::Size:
            made.normal.facts.push_back(equal(layout.result(), m));
            break;
        case O::Empty: {
            const kernel::Term result = layout.result();
            made.normal.facts.push_back(truth(result, equal(m, integer(0)), below(integer(0), m)));
            break;
        }
        case O::Data:
        case O::Begin:
        case O::End:
            made.preconditions.push_back(below(integer(0), m));
            element(operation == O::End ? plus(a, m) : a);
            break;
        case O::Subscript:
            made.preconditions.push_back(at_most(integer(0), first));
            made.preconditions.push_back(below(first, m));
            made.live.push_back(range_of(view)); // the element is reached only while the view is alive
            element(plus(a, first));
            break;
        case O::Front:
        case O::Back:
            made.preconditions.push_back(below(integer(0), m));
            made.live.push_back(range_of(view));
            element(operation == O::Front ? a : plus(a, minus(m, integer(1))));
            break;
        case O::First:
        case O::Last:
            made.preconditions.push_back(at_most(integer(0), first));
            made.preconditions.push_back(at_most(first, m));
            make_span(made, layout, other, layout.version(), view.region,
                      operation == O::First ? a : plus(a, minus(m, first)), first);
            break;
        case O::Subspan: {
            made.preconditions.push_back(at_most(integer(0), first));
            made.preconditions.push_back(at_most(first, m));
            kernel::Term count = minus(m, first);
            if (counted) {
                made.preconditions.push_back(at_most(integer(0), second));
                made.preconditions.push_back(at_most(plus(first, second), m));
                count = second;
            }
            make_span(made, layout, other, layout.version(), view.region, plus(a, first), count);
            break;
        }
        default:
            return std::unexpected(subject(key) + " has no summary (SPEC.md STDOBL-057)");
    }
    return made;
}

Built array_summary(const SpecializationKey& key, const Statement& statement) {
    if (key.extent == 0 || key.object_leaves != key.extent) {
        return std::unexpected("std::array<T, " + std::to_string(key.extent) + "> of " +
                               std::to_string(key.object_leaves) +
                               " leaves is not stated: an array of N scalars is N leaves, and N is at least 1 "
                               "(SPEC.md STDOBL-061)");
    }
    Summary made;
    Layout layout(made);
    const Operation operation = key.operation;
    kernel::Term index = integer(0);
    if (operation == O::Subscript || operation == O::At) {
        index = layout.logical();
    }
    const Place self = place(layout, key.object_leaves);
    const kernel::Term& o = self.offset;
    const kernel::Term size = integer(static_cast<kernel::Wide>(key.extent));
    const auto element = [&](kernel::Term offset) {
        made.normal.state.provenance.push_back(
            points(layout.pointer_result(), self.region, std::move(offset), o, plus(o, size)));
    };
    if (operation == O::Fill || operation == O::Swap) {
        Place other;
        if (operation == O::Fill) {
            other = place(layout, 1);
        } else if (key.operand_leaves == key.object_leaves) {
            other = place(layout, key.operand_leaves);
        } else {
            return std::unexpected(subject(key) + " is given an operand of " + std::to_string(key.operand_leaves) +
                                   " leaves, and an array of " + std::to_string(key.object_leaves) +
                                   " (SPEC.md STDOBL-057)");
        }
        keep(made, self, Fraction::whole(), ObjectState::Initialized, layout.version(), layout.version());
        if (operation == O::Fill) {
            made.pre.provenance.push_back(designation(other));
            made.pre.chunks.push_back(chunk(whole_of(other), kHalf, ObjectState::Initialized, layout.version()));
            made.normal.state.chunks.push_back(made.pre.chunks.back());
        } else {
            keep(made, other, Fraction::whole(), ObjectState::Initialized, layout.version(), layout.version());
        }
        return made;
    }
    made.pre.provenance.push_back(designation(self));
    made.live.push_back(whole_of(self));
    switch (operation) {
        case O::Size:
            made.normal.facts.push_back(equal(layout.result(), size));
            break;
        case O::Empty:
            made.normal.facts.push_back(equal(layout.result(), integer(0)));
            break;
        case O::Data:
        case O::Begin:
            element(o);
            break;
        case O::End:
            element(plus(o, size));
            break;
        case O::Subscript:
            made.preconditions.push_back(at_most(integer(0), index));
            made.preconditions.push_back(below(index, size));
            element(plus(o, index));
            break;
        case O::At:
            made.preconditions.push_back(at_most(integer(0), index));
            made.normal.facts.push_back(below(index, size));
            element(plus(o, index));
            if (exit_of(key, statement) == Exit::Unchanged) {
                made.exceptional = Outcome{{}, {at_most(size, index)}};
            }
            break;
        case O::Front:
            element(o);
            break;
        case O::Back:
            element(plus(o, minus(size, integer(1))));
            break;
        default:
            return std::unexpected(subject(key) + " has no summary (SPEC.md STDOBL-057)");
    }
    return made;
}

} // namespace

Built view_summary(const SpecializationKey& key, const Statement& statement) {
    if (const std::expected<void, std::string> stated = refuse_throwing(key, statement); !stated) {
        return std::unexpected(stated.error());
    }
    return key.specialization.family == Family::Span ? span_summary(key) : array_summary(key, statement);
}

Built iterator_summary(const SpecializationKey& key, const Statement& statement) {
    if (const std::expected<void, std::string> stated = refuse_throwing(key, statement); !stated) {
        return std::unexpected(stated.error());
    }
    Summary made;
    Layout layout(made);
    const Operation operation = key.operation;
    kernel::Term step = integer(0);
    if (operation == O::Subscript || operation == O::Advance) {
        step = layout.logical();
    }
    // The iterator, at i in the range [lo, hi] of its region, which must be
    // held alive as one chunk of exactly that range.
    const PointerVar iterator = layout.pointer();
    const RegionVar region = layout.region();
    const kernel::Term i = layout.ghost();
    const kernel::Term lo = layout.ghost();
    const kernel::Term hi = layout.ghost();
    made.pre.provenance.push_back(points(iterator, region, i, lo, hi));
    made.live.push_back(span_of(region, lo, hi));
    const auto moved = [&](kernel::Term offset) {
        made.normal.state.provenance.push_back(points(layout.pointer_result(), region, std::move(offset), lo, hi));
    };
    switch (operation) {
        case O::CopyConstruct:
        case O::CopyAssign:
            moved(i);
            break;
        case O::Dereference:
        case O::Arrow:
            made.preconditions.push_back(below(i, hi));
            moved(i);
            break;
        case O::Subscript:
            made.preconditions.push_back(at_most(lo, plus(i, step)));
            made.preconditions.push_back(below(plus(i, step), hi));
            moved(plus(i, step));
            break;
        case O::Increment:
            made.preconditions.push_back(below(i, hi));
            moved(plus(i, integer(1)));
            break;
        case O::Decrement:
            made.preconditions.push_back(below(lo, i));
            moved(minus(i, integer(1)));
            break;
        case O::Advance:
            made.preconditions.push_back(at_most(lo, plus(i, step)));
            made.preconditions.push_back(at_most(plus(i, step), hi));
            moved(plus(i, step));
            break;
        case O::Distance:
        case O::Compare: {
            // Two iterators of one range: the same region, generation and bounds.
            const PointerVar other = layout.pointer();
            const kernel::Term j = layout.ghost();
            made.pre.provenance.push_back(points(other, region, j, lo, hi));
            const kernel::Term result = layout.result();
            if (operation == O::Distance) {
                made.normal.facts.push_back(equal(result, minus(i, j)));
                break;
            }
            const auto compared = [&](Comparison comparison) {
                switch (comparison) {
                    case Comparison::Equal:
                        return truth(result, equal(i, j), either(below(i, j), below(j, i)));
                    case Comparison::NotEqual:
                        return truth(result, either(below(i, j), below(j, i)), equal(i, j));
                    case Comparison::Less:
                        return truth(result, below(i, j), at_most(j, i));
                    case Comparison::LessEqual:
                        return truth(result, at_most(i, j), below(j, i));
                    case Comparison::Greater:
                        return truth(result, below(j, i), at_most(i, j));
                    case Comparison::GreaterEqual:
                        return truth(result, at_most(j, i), below(i, j));
                }
                return kernel::Proposition::falsity();
            };
            made.normal.facts.push_back(compared(key.comparison));
            break;
        }
        default:
            return std::unexpected(subject(key) + " has no summary (SPEC.md STDOBL-057)");
    }
    if (!layout.ordered()) {
        return std::unexpected(subject(key) + ": the summary's variables are out of order");
    }
    return made;
}

} // namespace cppl::resource::models::detail
