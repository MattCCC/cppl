#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/representation.hpp"
#include "places.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// How the Clang bridge models a resolved type, and how a diagnostic names what
// it reads (types.cpp, where each is documented).
namespace cppl::clangbridge::detail {

std::string describe_location(CXCursor at);

bool temporaries_destroy_silently(CXCursor statement);

source::RepresentationKind library_kind(CXCursor declaration);

bool is_standard_template(CXType type, std::string_view name);

std::int64_t enumerator_value(CXCursor enumerator, bool underlying_is_signed);

// Whether a record whose destructor the program provides is a modeled type:
// not where an object of it is destroyed at a point no statement names, and
// at the top of a local whose verified destructor the body runs where its
// lifetime ends (SPEC.md CLASS-005, CLASS-015).
// A proof binder only observes an existing value. It creates no object
// and cannot schedule any destructor.
enum class DestructorModel : std::uint8_t { Refused, Scoped, ProofBinder };

Type convert_type(CXType type, unsigned depth = 0, ReferenceModel references = ReferenceModel::Opaque,
                  const std::vector<Selection::Refinement>* known = nullptr,
                  DestructorModel destructors = DestructorModel::Refused);

std::optional<CXCursor> provided_destructor(CXCursor record);

bool requires_program_destruction(CXType type);
bool destroys_program_object(CXType type, unsigned depth = 0);
std::optional<std::string> destroyed_part(CXCursor record, bool include_bases = true);

// While one lives, `wchar_t` is converted as `wide` resolves it, on this
// thread; before and after, it is not modeled. One parse sets it for the types
// it converts.
class WideCharacterScope {
  public:
    explicit WideCharacterScope(const std::optional<WideCharacter>& wide);
    ~WideCharacterScope();
    WideCharacterScope(const WideCharacterScope&) = delete;
    WideCharacterScope& operator=(const WideCharacterScope&) = delete;
    WideCharacterScope(WideCharacterScope&&) = delete;
    WideCharacterScope& operator=(WideCharacterScope&&) = delete;

  private:
    std::optional<WideCharacter> previous_;
};

// Sets whether `float` and `double` are modeled for the parse on this thread,
// for as long as it lives (SPEC.md FLOAT-004).
class FloatingTargetScope {
  public:
    explicit FloatingTargetScope(FloatingTarget target);
    ~FloatingTargetScope();
    FloatingTargetScope(const FloatingTargetScope&) = delete;
    FloatingTargetScope& operator=(const FloatingTargetScope&) = delete;
    FloatingTargetScope(FloatingTargetScope&&) = delete;
    FloatingTargetScope& operator=(FloatingTargetScope&&) = delete;

  private:
    FloatingTarget previous_;
};

std::string qualified_name_of(CXCursor cursor);

Expr unsupported_expression(CXCursor cursor, std::string reason);

} // namespace cppl::clangbridge::detail
