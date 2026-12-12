// The summaries of std::vector<T> and std::string (SPEC.md STDOBL-051,
// STDOBL-052, STDOBL-059).
//
// A container's elements are the chunk [0, n) of a region of their own and its
// pin (build.hpp). An operation that keeps the storage gives both back; one
// that replaces it takes both and gives back a new pin and chunk in a fresh
// region, with a new `elems` the producer gives the container, so every
// iterator, pointer and reference formed into the old region designates storage
// the caller no longer holds; `pop_back` of a vector ends the last element and
// keeps the rest. A string's characters are never addressed: a short string
// holds them within its own object, one leaf of it (MEM-009).

#include "build.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/summaries.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <cstdint>
#include <expected>
#include <string>
#include <utility>
#include <vector>

namespace cppl::resource::models::detail {

namespace {

using O = Operation;

bool constructs(Operation operation) {
    return operation == O::DefaultConstruct || operation == O::CountConstruct || operation == O::ListConstruct ||
           operation == O::CopyConstruct || operation == O::MoveConstruct;
}

// Whether the operation is given another container of the same type.
bool has_operand(Operation operation) {
    return operation == O::CopyConstruct || operation == O::MoveConstruct || operation == O::CopyAssign ||
           operation == O::MoveAssign || operation == O::Swap || operation == O::Append;
}

// Whether the operation replaces everything the object held, so it may be made
// on a container whose state no model states.
bool replaces_whole(Operation operation) {
    return operation == O::Destroy || operation == O::Clear || operation == O::CopyAssign || operation == O::MoveAssign;
}

bool addresses_characters(Operation operation) {
    return operation == O::Data || operation == O::Begin || operation == O::End || operation == O::Subscript ||
           operation == O::At || operation == O::Front || operation == O::Back;
}

std::expected<void, std::string> stated_for(const SpecializationKey& key) {
    const bool string = key.specialization.family == Family::String;
    if (string && addresses_characters(key.operation)) {
        return std::unexpected(subject(key) +
                               " forms a pointer or reference to a character, and a std::string may hold its "
                               "characters within its own object, one leaf of it (MEM-009), so no character is "
                               "addressed (SPEC.md STDOBL-059)");
    }
    if (string && key.operation == O::ListConstruct) {
        return std::unexpected(subject(key) +
                               " reads characters up to the first null character, whose place the resource state "
                               "does not hold (SPEC.md STDOBL-059)");
    }
    const bool object = key.object == Holding::Known ||
                        (key.object == Holding::Unknown && replaces_whole(key.operation) && !constructs(key.operation));
    if (!object || key.operand != Holding::Known) {
        return std::unexpected(subject(key) + " is not stated for a container that is " + describe(key.object) +
                               " with an operand that is " + describe(key.operand) + " (SPEC.md STDOBL-059)");
    }
    if (has_operand(key.operation) && key.operand_leaves != key.object_leaves) {
        return std::unexpected(subject(key) + " is given an operand of " + std::to_string(key.operand_leaves) +
                               " leaves, and a container of " + std::to_string(key.object_leaves) +
                               " (SPEC.md STDOBL-057)");
    }
    return {};
}

// The elements of a container the caller holds: `elems`, its region and size,
// and the version of their chunk where the call takes it.
Elements held_elements(Layout& layout, bool chunk) {
    Elements made;
    made.elems = layout.pointer();
    made.region = layout.region();
    made.size = layout.ghost();
    made.version = chunk ? layout.version() : Version{};
    return made;
}

// New elements of `size`, in a fresh region: what replacing storage gives.
Elements new_elements(Layout& layout, kernel::Term size) {
    Elements made;
    made.elems = layout.pointer_result();
    made.region = layout.fresh();
    made.size = std::move(size);
    made.version = layout.version();
    return made;
}

// What one call is given and takes, gathered as the parameters are asked for.
struct Parts {
    Place self;
    Elements elements;  // the object's, where it is held
    Place other;        // the other container, where there is one
    Elements others;    // its elements, where they are taken
    ResourceState read; // taken and given back on every exit: arguments, an operand read
};

void read_argument(Summary& made, Layout& layout, Parts& parts) {
    const Place argument = place(layout, 1);
    made.pre.provenance.push_back(designation(argument));
    const Chunk value = chunk(whole_of(argument), kHalf, ObjectState::Initialized, layout.version());
    made.pre.chunks.push_back(value);
    parts.read.chunks.push_back(value);
}

// The other container, read: half its storage and elements, its pin.
void read_other(Summary& made, Layout& layout, Parts& parts, std::uint32_t leaves) {
    parts.other = place(layout, leaves);
    const Elements others = held_elements(layout, true);
    const Version version = layout.version();
    made.pre.provenance.push_back(designation(parts.other));
    const Chunk storage = chunk(whole_of(parts.other), kHalf, ObjectState::Initialized, version);
    made.pre.chunks.push_back(storage);
    hold(made.pre, others, kHalf);
    parts.read.chunks.push_back(storage);
    hold(parts.read, others, kHalf);
    parts.others = others;
}

// The other container, changed: all of its storage, and its elements taken.
void take_other(Summary& made, Layout& layout, Parts& parts, std::uint32_t leaves, bool elements) {
    parts.other = place(layout, leaves);
    if (elements) {
        parts.others = held_elements(layout, true);
    }
    const Version before = layout.version();
    made.pre.provenance.push_back(designation(parts.other));
    made.pre.chunks.push_back(chunk(whole_of(parts.other), Fraction::whole(), ObjectState::Initialized, before));
    if (elements) {
        hold(made.pre, parts.others, Fraction::whole());
    }
}

// A size that is a count the caller passes: owed to be no less than zero.
void owe_count(Summary& made, const kernel::Term& count) {
    made.preconditions.push_back(at_most(integer(0), count));
}

void give_pointer(Summary& made, Layout& layout, const Elements& elements, kernel::Term offset) {
    made.normal.state.provenance.push_back(
        points(layout.pointer_result(), elements.region, std::move(offset), integer(0), elements.size));
}

} // namespace

Built container_summary(const SpecializationKey& key, const Statement& statement) {
    if (const std::expected<void, std::string> stated = stated_for(key); !stated) {
        return std::unexpected(stated.error());
    }
    const bool vector = key.specialization.family == Family::Vector;
    const Operation operation = key.operation;
    const bool made_here = constructs(operation);
    Summary made;
    Layout layout(made);

    // The C++ arguments that are values, in order: logical parameters 0 and up.
    std::vector<kernel::Term> values;
    const auto value = [&]() {
        values.push_back(layout.logical());
    };
    switch (operation) {
        case O::CountConstruct: // (count) of a vector, (count, ch) of a string
        case O::Reserve:
        case O::Resize:
        case O::Subscript:
        case O::At:
            value();
            if (!vector && operation == O::CountConstruct) {
                value();
            }
            break;
        case O::PushBack:
            if (!vector) {
                value(); // push_back(char)
            }
            break;
        case O::Insert:
            if (!vector) {
                value(); // insert(index, count, ch)
                value();
                value();
            }
            break;
        case O::Erase:
            if (!vector) {
                value(); // erase(index, count)
                value();
            }
            break;
        default:
            break;
    }

    // A read takes the object's storage at half and the pin of its elements,
    // which stay where the caller holds them. A vector's swap takes neither's
    // elements: the storage passes, and the producer follows it.
    const bool reads_only = operation == O::Size || operation == O::Empty || operation == O::Data ||
                            operation == O::Begin || operation == O::End || operation == O::Subscript ||
                            operation == O::At || operation == O::Front || operation == O::Back;
    const Fraction permission = reads_only ? kHalf : Fraction::whole();
    Parts parts;
    parts.self = place(layout, key.object_leaves);
    const bool passes = vector && operation == O::Swap;
    const bool holds = !made_here && key.object == Holding::Known && !passes;
    if (holds) {
        parts.elements = held_elements(layout, !reads_only);
    }
    const Version before = layout.version();
    made.pre.provenance.push_back(designation(parts.self));
    made.pre.chunks.push_back(
        chunk(whole_of(parts.self), permission, made_here ? ObjectState::Absent : ObjectState::Initialized, before));
    if (holds) {
        made.pre.guarded.push_back(pin_of(parts.elements));
        if (!reads_only) {
            made.pre.chunks.push_back(chunk_of(parts.elements, Fraction::whole()));
        }
    }

    // The operand and arguments the operation is given.
    bool other_changed = false;
    kernel::Term position = integer(0);
    kernel::Term length = integer(0);
    const bool other_kept = operation == O::CopyConstruct || operation == O::CopyAssign || operation == O::Append;
    if (other_kept) {
        read_other(made, layout, parts, key.operand_leaves);
    } else if (has_operand(operation)) {
        // A vector's swap passes the storage, which the producer follows; a
        // string's and every move replace it.
        const bool takes = operation != O::Swap || !vector;
        take_other(made, layout, parts, key.operand_leaves, takes);
        other_changed = true;
    }
    if (vector && (operation == O::PushBack || operation == O::Insert)) {
        read_argument(made, layout, parts);
    }
    if (vector && (operation == O::Insert || operation == O::Erase)) {
        // An iterator of this vector, at k in [0, n] (STDOBL-048).
        const PointerVar at = layout.pointer();
        position = layout.ghost();
        made.pre.provenance.push_back(points(at, parts.elements.region, position, integer(0), parts.elements.size));
    }
    if (vector && operation == O::ListConstruct) {
        // The list's backing array: a temporary of `length` elements, read.
        const PointerVar first = layout.pointer();
        const RegionVar list = layout.region();
        length = layout.ghost();
        made.pre.provenance.push_back(points(first, list, integer(0), integer(0), length));
        made.pre.extents.push_back(RegionExtent{list, length, StorageKind::Temporary});
        const Chunk elements =
            chunk(span_of(list, integer(0), length), kHalf, ObjectState::Initialized, layout.version());
        made.pre.chunks.push_back(elements);
        parts.read.chunks.push_back(elements);
    }

    // The state the call leaves on a normal return. The object's storage is
    // given back first: the same version where it is only read.
    const Version after = reads_only ? before : layout.version();
    made.normal.state.chunks.push_back(chunk(whole_of(parts.self), permission, ObjectState::Initialized, after));
    for (const Chunk& read : parts.read.chunks) {
        made.normal.state.chunks.push_back(read);
    }
    for (const Guarded& read : parts.read.guarded) {
        made.normal.state.guarded.push_back(read);
    }
    const kernel::Term n = holds ? parts.elements.size : integer(0);
    const auto replace = [&](kernel::Term size) {
        const Elements fresh = new_elements(layout, std::move(size));
        hold(made.normal.state, fresh, Fraction::whole());
        return fresh;
    };
    const auto keep_elements = [&]() {
        made.normal.state.guarded.push_back(pin_of(parts.elements));
        if (!reads_only) {
            made.normal.state.chunks.push_back(chunk_of(parts.elements, Fraction::whole()));
        }
    };
    switch (operation) {
        case O::DefaultConstruct:
            replace(integer(0));
            break;
        case O::CountConstruct:
            owe_count(made, values.front());
            replace(values.front());
            break;
        case O::ListConstruct:
            replace(length);
            break;
        case O::CopyConstruct:
        case O::CopyAssign:
            replace(parts.others.size);
            break;
        case O::MoveConstruct:
        case O::MoveAssign: {
            // The object takes what the operand held; the operand is left valid
            // with a size no model states.
            const kernel::Term moved = parts.others.size;
            replace(moved);
            const kernel::Term left = layout.result();
            made.normal.facts.push_back(at_most(integer(0), left));
            made.normal.state.chunks.push_back(
                chunk(whole_of(parts.other), Fraction::whole(), ObjectState::Initialized, layout.version()));
            replace(left);
            break;
        }
        case O::Destroy:
            break;
        case O::Size:
            keep_elements();
            made.normal.facts.push_back(equal(layout.result(), n));
            break;
        case O::Empty: {
            keep_elements();
            const kernel::Term result = layout.result();
            made.normal.facts.push_back(truth(result, equal(n, integer(0)), below(integer(0), n)));
            break;
        }
        case O::Data:
        case O::Begin:
        case O::End:
            made.preconditions.push_back(below(integer(0), n)); // an empty vector may hold no storage
            keep_elements();
            give_pointer(made, layout, parts.elements, operation == O::End ? n : integer(0));
            break;
        case O::Subscript:
            made.preconditions.push_back(at_most(integer(0), values.front()));
            made.preconditions.push_back(below(values.front(), n));
            keep_elements();
            give_pointer(made, layout, parts.elements, values.front());
            break;
        case O::At:
            made.preconditions.push_back(at_most(integer(0), values.front()));
            made.normal.facts.push_back(below(values.front(), n));
            keep_elements();
            give_pointer(made, layout, parts.elements, values.front());
            break;
        case O::Front:
        case O::Back:
            made.preconditions.push_back(below(integer(0), n));
            keep_elements();
            give_pointer(made, layout, parts.elements, operation == O::Front ? integer(0) : minus(n, integer(1)));
            break;
        case O::PushBack:
            replace(plus(n, integer(1)));
            break;
        case O::PopBack:
            made.preconditions.push_back(below(integer(0), n));
            if (vector) {
                // The last element ends; the rest keep their storage and
                // generation, under a pin of one fewer.
                Elements rest = parts.elements;
                rest.elems = layout.pointer_result();
                rest.size = minus(n, integer(1));
                hold(made.normal.state, rest, Fraction::whole());
            } else {
                replace(minus(n, integer(1)));
            }
            break;
        case O::Clear:
            replace(integer(0));
            break;
        case O::Reserve:
            replace(n);
            break;
        case O::Resize:
            owe_count(made, values.front());
            replace(values.front());
            break;
        case O::Insert:
            if (vector) {
                const Elements fresh = replace(plus(n, integer(1)));
                give_pointer(made, layout, fresh, position);
            } else {
                made.preconditions.push_back(at_most(integer(0), values[0]));
                made.preconditions.push_back(at_most(values[0], n));
                owe_count(made, values[1]);
                replace(plus(n, values[1]));
            }
            break;
        case O::Erase:
            if (vector) {
                made.preconditions.push_back(below(position, n));
                const Elements fresh = replace(minus(n, integer(1)));
                give_pointer(made, layout, fresh, position);
            } else {
                // erase(index, count) removes min(count, n - index) characters.
                const kernel::Term& index = values[0];
                const kernel::Term& count = values[1];
                made.preconditions.push_back(at_most(integer(0), index));
                made.preconditions.push_back(at_most(index, n));
                owe_count(made, count);
                const kernel::Term left = layout.result();
                made.normal.facts.push_back(either(both(at_most(count, minus(n, index)), equal(left, minus(n, count))),
                                                   both(below(minus(n, index), count), equal(left, index))));
                replace(left);
            }
            break;
        case O::Swap:
            made.normal.state.chunks.push_back(
                chunk(whole_of(parts.other), Fraction::whole(), ObjectState::Initialized, layout.version()));
            if (!vector) {
                replace(parts.others.size);
                replace(n);
            }
            break;
        case O::Append:
            replace(plus(n, parts.others.size));
            break;
        default:
            return std::unexpected(subject(key) + " has no summary (SPEC.md STDOBL-057)");
    }

    // An exceptional exit (STDOBL-049).
    switch (exit_of(key, statement)) {
        case Exit::None:
            break;
        case Exit::Unchanged: {
            Outcome unchanged;
            unchanged.state.chunks = made.pre.chunks;
            unchanged.state.guarded = made.pre.guarded;
            if (operation == O::At) {
                unchanged.facts.push_back(at_most(n, values.front()));
            }
            made.exceptional = std::move(unchanged);
            break;
        }
        case Exit::Replaced: {
            // The object, and an operand the operation changes, are left in a
            // state no model states: their own storage only. An object being
            // made is not. A read, and a vector's swap, which take less than
            // the object's whole state, are stated for no such exit.
            if (reads_only || passes) {
                return std::unexpected(subject(key) +
                                       " is stated to throw nothing, and the declaration the call resolves to lets "
                                       "an exception out, which no state of the container is stated for (SPEC.md "
                                       "STDOBL-049)");
            }
            Outcome replaced;
            replaced.state.chunks.push_back(
                made_here ? made.pre.chunks.front()
                          : chunk(whole_of(parts.self), Fraction::whole(), ObjectState::Initialized, layout.version()));
            if (other_changed) {
                replaced.state.chunks.push_back(
                    chunk(whole_of(parts.other), Fraction::whole(), ObjectState::Initialized, layout.version()));
            }
            for (const Chunk& read : parts.read.chunks) {
                replaced.state.chunks.push_back(read);
            }
            for (const Guarded& read : parts.read.guarded) {
                replaced.state.guarded.push_back(read);
            }
            made.exceptional = std::move(replaced);
            break;
        }
    }
    if (!layout.ordered()) {
        return std::unexpected(subject(key) + ": the summary's variables are out of order");
    }
    return made;
}

} // namespace cppl::resource::models::detail
