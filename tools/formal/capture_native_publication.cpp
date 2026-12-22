// SOUND-001, SOUND-002. Capture the ordinary production check and the
// destruction of its result. Only this test executable replaces allocation.
// The output consists of fixed constructors and unsigned integers.
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <new>
#include <span>
#include <utility>
#include <variant>

namespace k = cppl::kernel;
namespace {
constexpr std::size_t maximum_depth = 3;
constexpr std::size_t maximum_events = 64;
using Address = std::uintptr_t;

void require(bool ok) noexcept {
    if (!ok)
        std::abort();
}

// Linux LP64 host observation only. Convert while the object or allocation
// is live. Never reconstruct or access a pointer from its recorded bits.
Address address(const void* p) noexcept {
    static_assert(sizeof(Address) == 8);
    return reinterpret_cast<Address>(p);
}

enum class Kind { Grant, Release, Deny };
struct Event {
    Kind kind;
    Address base;
    std::size_t bytes;
};

struct Journal {
    std::array<Event, maximum_events> events{};
    std::size_t used = 0;
    std::size_t fault = 0;
    std::size_t requests = 0;
    bool checking = false;
    bool denied = false;

    void record(Event event) noexcept {
        require(used < events.size());
        events[used++] = event;
    }

    bool refuse(std::size_t size) noexcept {
        if (!checking)
            return false;
        require(requests < maximum_events);
        if (++requests != fault)
            return false;
        record({Kind::Deny, 0, size});
        denied = true;
        return true;
    }
};

// The hooks must never allocate while recording. A single thread runs
// these checks and the scope outlives every allocation it observes.
thread_local Journal* current = nullptr;
struct Recording {
    explicit Recording(Journal& journal) noexcept {
        require(current == nullptr);
        current = &journal;
    }
    Recording(const Recording&) = delete;
    Recording& operator=(const Recording&) = delete;
    ~Recording() {
        current = nullptr;
    }
};

void* allocate(std::size_t bytes) {
    if (current && current->refuse(bytes))
        throw std::bad_alloc{};
    void* p = std::malloc(bytes == 0 ? 1 : bytes);
    if (!p)
        throw std::bad_alloc{};
    if (current)
        current->record({Kind::Grant, address(p), bytes});
    return p;
}

void release(void* p) noexcept {
    if (p && current)
        current->record({Kind::Release, address(p), 0});
    std::free(p);
}
} // namespace

void* operator new(std::size_t bytes) {
    return allocate(bytes);
}
void* operator new[](std::size_t bytes) {
    return allocate(bytes);
}
void operator delete(void* p) noexcept {
    release(p);
}
void operator delete[](void* p) noexcept {
    release(p);
}
void operator delete(void* p, std::size_t) noexcept {
    release(p);
}
void operator delete[](void* p, std::size_t) noexcept {
    release(p);
}

namespace {
struct Snapshot {
    std::array<Address, maximum_depth> goals{};
    std::array<Address, maximum_depth> proofs{};
    std::array<std::array<unsigned char, 8>, 32> fields{};
    std::array<std::size_t, 32> widths{};
    std::size_t used = 0;
    friend bool operator==(const Snapshot&, const Snapshot&) = default;

    template <class T> void scalar(const T& value) noexcept {
        static_assert(sizeof(T) <= 8);
        const auto bytes = std::bit_cast<std::array<unsigned char, sizeof(T)>>(value);
        require(used < fields.size());
        for (std::size_t i = 0; i < bytes.size(); ++i)
            fields[used][i] = bytes[i];
        widths[used++] = bytes.size();
    }

    void binder(const k::Type& type) {
        const auto& integer = std::get<k::IntType>(type.node);
        scalar(integer.width);
        scalar(integer.signedness);
    }
};

Snapshot snapshot(std::size_t depth, const k::Proposition& goal, const k::ProofTerm& proof,
                  const k::CoreLimits& limits) {
    require(depth <= maximum_depth);
    Snapshot s;
    auto* p = std::addressof(goal);
    for (std::size_t i = 0; i < depth; ++i) {
        const auto& layer = std::get<k::Forall>(p->node);
        s.binder(layer.binder);
        p = std::addressof(*layer.body);
        s.goals[i] = address(p);
    }
    const auto& eq = std::get<k::Eq>(p->node);
    s.binder(eq.type);
    s.scalar(std::get<k::Var>(eq.lhs.node).index.value);
    s.scalar(std::get<k::Var>(eq.rhs.node).index.value);
    auto* e = std::addressof(proof);
    for (std::size_t i = 0; i < depth; ++i) {
        const auto& layer = std::get<k::ForallIntroduction>(e->node);
        s.binder(layer.binder);
        e = std::addressof(*layer.body);
        s.proofs[i] = address(e);
    }
    require(std::holds_alternative<k::Reflexivity>(e->node));
    s.scalar(limits.max_normalization_steps);
    s.scalar(limits.max_term_depth);
    s.scalar(limits.max_polynomial_terms);
    s.scalar(limits.max_monomial_degree);
    s.scalar(limits.max_arithmetic_facts);
    s.scalar(limits.max_certificate_nodes);
    return s;
}

struct Trial {
    Journal journal;
    Snapshot inputs;
    std::size_t entry = 0;
    std::size_t exit = 0;
    std::size_t destroyed = 0;
    std::array<Address, maximum_depth> published{};
    bool returned = false;
};

Trial capture(std::size_t depth, std::size_t fault) {
    Trial t;
    {
        Recording recording(t.journal);
        const k::Context context;
        const k::CoreLimits limits{256, 32, 12, 4, 16, 24};
        const auto byte = k::Type::integer(8, k::Signedness::Unsigned);
        const auto x = k::Term::variable(k::VarIndex{0});
        auto goal = k::Proposition::equality(byte, x, x);
        auto proof = k::ProofTerm::reflexivity();
        for (std::size_t i = 0; i < depth; ++i) {
            goal = k::Proposition::for_all(byte, std::move(goal));
            proof = k::ProofTerm::forall_introduction(byte, std::move(proof));
        }
        t.inputs = snapshot(depth, goal, proof, limits);
        t.entry = t.journal.used;
        t.journal.fault = fault;
        t.journal.checking = true;
        try {
            auto result = k::check(context, goal, proof, limits);
            t.journal.checking = false;
            t.exit = t.journal.used;
            require(result && !t.journal.denied && result->matches_context(context));
            require(result->proposition() == goal);
            t.published = snapshot(depth, result->proposition(), proof, limits).goals;
            t.returned = true;
        } catch (const std::bad_alloc&) {
            require(t.journal.checking && t.journal.denied);
            t.journal.checking = false;
            t.exit = t.journal.used;
        }
        t.destroyed = t.journal.used;
        require(t.returned == (fault == 0));
        require(snapshot(depth, goal, proof, limits) == t.inputs);
    }
    return t;
}

template <class T> void numbers(std::span<const T> values) {
    std::cout << '[';
    for (std::size_t i = 0; i < values.size(); ++i)
        std::cout << (i == 0 ? "" : ";") << +values[i];
    std::cout << ']';
}

void events(std::span<const Event> list) {
    std::cout << '[';
    bool first = true;
    for (const auto& event : list) {
        if (!first)
            std::cout << "; ";
        first = false;
        switch (event.kind) {
            case Kind::Grant:
                std::cout << "Acquire " << event.base << ' ' << event.bytes;
                break;
            case Kind::Release:
                std::cout << "Dispose " << event.base;
                break;
            case Kind::Deny:
                std::cout << "Denied " << event.bytes;
                break;
        }
    }
    std::cout << ']';
}

void write_trial(std::size_t depth, const Trial& t) {
    std::cout << "  Observed " << depth << ' ' << t.journal.fault << " [";
    for (std::size_t i = 0; i < t.inputs.used; ++i) {
        if (i != 0)
            std::cout << ';';
        numbers<unsigned char>(std::span{t.inputs.fields[i]}.first(t.inputs.widths[i]));
    }
    std::cout << "]\n    ";
    numbers<Address>(std::span{t.inputs.goals}.first(depth));
    std::cout << ' ';
    numbers<Address>(std::span{t.inputs.proofs}.first(depth));
    std::cout << (t.returned ? " (Some " : " None");
    if (t.returned) {
        numbers<Address>(std::span{t.published}.first(depth));
        std::cout << ')';
    }
    const auto all = std::span{t.journal.events}.first(t.journal.used);
    std::cout << "\n    ";
    events(all.first(t.entry));
    std::cout << "\n    ";
    events(all.subspan(t.entry, t.exit - t.entry));
    std::cout << "\n    ";
    events(all.subspan(t.exit, t.destroyed - t.exit));
    std::cout << ' ';
    events(all.subspan(t.destroyed));
}
} // namespace

int main() try {
    static_assert(std::endian::native == std::endian::little);
    static_assert(alignof(k::Type) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);
    static_assert(alignof(k::Proposition) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);
    static_assert(alignof(k::ProofTerm) <= __STDCPP_DEFAULT_NEW_ALIGNMENT__);
    std::cout << "Definition observations : list observation := [\n";
    for (std::size_t depth = 1; depth <= maximum_depth; ++depth) {
        const auto success = capture(depth, 0);
        if (depth != 1)
            std::cout << ";\n";
        write_trial(depth, success);
        for (std::size_t fault = 1; fault <= success.journal.requests; ++fault) {
            std::cout << ";\n";
            write_trial(depth, capture(depth, fault));
        }
    }
    std::cout << "\n].\n" << std::flush;
    return std::cout ? EXIT_SUCCESS : EXIT_FAILURE;
} catch (...) {
    return EXIT_FAILURE;
}
