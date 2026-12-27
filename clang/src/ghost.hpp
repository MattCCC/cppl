#pragma once

#include "cppl/clang/ast.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// Ghost state in a verified body (ghost.cpp and ghost_types.cpp, where each is
// documented).
namespace cppl::clangbridge::detail {

// Why ghost state may not be of `type`, if it may not: an object of it would
// alias or own what the program has, or copying or destroying it would run code
// of the program, which erasing the declaration would drop (SPEC.md GHOST-001).
[[nodiscard]] std::optional<std::string> ghost_type_refusal(CXType type);

// A default member initializer C++ evaluates where an object is initialized
// without one written for that member, and the member it initializes.
struct ImpliedInitializer {
    CXCursor value;
    std::string member;
};

// Those an object of `type` declared without an initializer evaluates, and
// those the construction or the braced list `expression` does.
[[nodiscard]] std::vector<ImpliedInitializer> default_initializers(CXType type);
[[nodiscard]] std::vector<ImpliedInitializer> implied_initializers(CXCursor expression);

// Whether `expression` makes an object whose destructor the program provides.
[[nodiscard]] bool destroys_temporary(CXCursor expression);

// Whether evaluating `call` runs no code of the program beyond its operands: an
// operation of a mathematical domain, a construction C++ defines member by
// member, or a modeled function of the standard library that only observes.
[[nodiscard]] bool evaluates_silently(CXCursor call);

// What a verified body declares as ghost state, and every error in how it
// declares or uses it (SPEC.md GHOST-001, GHOST-002).
//
// Ghost state leaves the program before it runs, so nothing that runs may name
// it: not a returned value, a branch, an index, an argument, an initializer or
// a write. The only places that may are what leaves with it, the initializer of
// another ghost declaration and the specification expressions the projector
// declared under its own prefix (loop clauses, claim arguments, split subjects).
// Every other reference is an error where it stands, whatever path it is on.
class GhostScan {
  public:
    explicit GhostScan(std::string prefix);

    void run(CXCursor body);

    std::vector<Function::GhostError> errors;
    std::vector<Function::GhostCall> calls;

  private:
    void error(std::string message, std::string note, CXCursor at);

    [[nodiscard]] bool is_ghost(CXCursor declaration) const;

    void declare(CXCursor cursor, unsigned depth, bool in_expression);

    void admit(CXCursor declaration);

    // Whether `initializer` has no effect, its calls being collected; an effect
    // is an error at `at`, named as one of `what`.
    bool admit_initializer(CXCursor initializer, const std::string& ghost, const std::string& what, CXCursor at);

    void collect_calls(CXCursor cursor, const std::string& ghost, unsigned depth);

    void leaks(CXCursor cursor, bool proof_only, unsigned depth);

    void check_tokens(CXCursor body);

    std::string prefix_;
    std::vector<CXCursor> ghosts_;
    struct Scope {
        std::size_t begin;
        std::size_t end;
    };
    std::unordered_map<std::string, std::vector<Scope>> scopes_;
    std::unordered_set<std::size_t> markers_;
    std::unordered_set<std::size_t> resolved_;
};

bool ghost_marker_of(CXCursor statement, const std::string& prefix);

} // namespace cppl::clangbridge::detail
