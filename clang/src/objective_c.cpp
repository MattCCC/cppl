#include "objective_c.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "places.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

// Objective-C in checked code (RFC 0032 CLI-012, CLI-016, CLI-017, CLI-018).
//
// Checked code is C++: Objective-C++ units are verified by the rules C++ units
// are (CLI-011), and no Objective-C construct has a model in them. A message
// send runs a method the receiver chooses at run time; a block captures storage
// and runs whenever it is called; an Objective-C object pointer is retained and
// released implicitly under ARC; `@try`, `@throw`, `@synchronized` and
// `@autoreleasepool` add exceptional paths and cleanup of their own. None of it
// is a C++ call, a C++ value or a C++ path, so none of it may be read as one,
// or skipped as if it did nothing.
//
// The first in each function, and the first in each of its contract clauses,
// is refused by name where it stands, in the signature, the body and the
// clauses alike, an unsafe block included: the unsafe rules follow what C++
// code can write (TRUST.md TCB-UNSAFE-002), and an Objective-C message or block
// writes by means those rules do not read. Objective-C belongs outside
// checked code, in ordinary functions and methods, which call checked code as
// native code does.
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

namespace {

// What Objective-C a type is, or holds.
enum class Held : std::uint8_t { None, Object, Class, Selector, Block, TooDeep };

// How far a type is followed through pointers, references, arrays, function
// types and the members and bases of records. A type nested deeper is refused
// as one that may hold Objective-C, rather than taken to hold none.
constexpr unsigned kMaxTypeDepth = 64;

struct Found {
    Held held = Held::None;
    // Through a member, a base or a function type's parameter or result,
    // rather than as the type itself, a pointer or reference to it, or an array
    // of it.
    bool inside = false;
};

Held direct(CXType canonical) {
    switch (canonical.kind) {
        case CXType_ObjCId:
        case CXType_ObjCInterface:
        case CXType_ObjCObjectPointer:
        case CXType_ObjCObject:
        case CXType_ObjCTypeParam:
            return Held::Object;
        case CXType_ObjCClass:
            return Held::Class;
        case CXType_ObjCSel:
            return Held::Selector;
        case CXType_BlockPointer:
            return Held::Block;
        default:
            return Held::None;
    }
}

class Scan {
  public:
    std::vector<Diagnostic> refusals;

    // What Objective-C `type` is or holds. A record is followed once: while
    // its own members are followed it counts as holding none, which only a
    // member that does hold some can change.
    Found find(CXType type, unsigned depth = 0) {
        const CXType canonical = clang_getCanonicalType(type);
        if (const Held held = direct(canonical); held != Held::None) {
            return {held, false};
        }
        if (depth > kMaxTypeDepth) {
            return {Held::TooDeep, true};
        }
        switch (canonical.kind) {
            case CXType_Pointer:
            case CXType_LValueReference:
            case CXType_RValueReference:
            case CXType_MemberPointer:
                return find(clang_getPointeeType(canonical), depth + 1);
            case CXType_ConstantArray:
            case CXType_IncompleteArray:
            case CXType_VariableArray:
            case CXType_DependentSizedArray:
            case CXType_Vector:
            case CXType_ExtVector:
                return find(clang_getElementType(canonical), depth + 1);
            case CXType_Atomic:
                return find(clang_Type_getValueType(canonical), depth + 1);
            case CXType_FunctionProto:
            case CXType_FunctionNoProto:
                return inside(function_held(canonical, depth));
            case CXType_Record:
                return inside(record_held(canonical, depth));
            default:
                return {};
        }
    }

    void refuse(CXCursor at, std::string message) {
        const source::SourceLocation location = presumed_location(clang_getCursorLocation(at));
        for (const Diagnostic& known : refusals) {
            if (known.message == message && known.location == location) {
                return;
            }
        }
        refusals.push_back({Severity::Error, Category::UnsupportedSemantics, std::move(message), location});
    }

  private:
    static Found inside(Held held) {
        return {held, held != Held::None};
    }

    Held function_held(CXType function, unsigned depth) {
        if (const Found result = find(clang_getResultType(function), depth + 1); result.held != Held::None) {
            return result.held;
        }
        const int count = clang_getNumArgTypes(function);
        for (int index = 0; index < count; ++index) {
            if (const Found parameter = find(clang_getArgType(function, static_cast<unsigned>(index)), depth + 1);
                parameter.held != Held::None) {
                return parameter.held;
            }
        }
        return Held::None;
    }

    Held record_held(CXType record, unsigned depth) {
        // Named by its declaration as well as its spelling: two local classes
        // of one name in different functions are different records.
        const std::string key =
            take(clang_getCursorUSR(clang_getTypeDeclaration(record))) + " " + take(clang_getTypeSpelling(record));
        if (const auto known = records_.find(key); known != records_.end()) {
            return known->second;
        }
        records_[key] = Held::None;
        struct Visit {
            Scan* scan = nullptr;
            unsigned depth = 0;
            Held held = Held::None;
        } visit{this, depth};
        clang_Type_visitFields(
            record,
            [](CXCursor field, CXClientData data) {
                auto& found = *static_cast<Visit*>(data);
                found.held = found.scan->find(clang_getCursorType(field), found.depth + 1).held;
                return found.held == Held::None ? CXVisit_Continue : CXVisit_Break;
            },
            &visit);
        if (visit.held == Held::None) {
            clang_visitChildren(
                clang_getTypeDeclaration(record),
                [](CXCursor child, CXCursor, CXClientData data) {
                    auto& found = *static_cast<Visit*>(data);
                    if (clang_getCursorKind(child) != CXCursor_CXXBaseSpecifier) {
                        return CXChildVisit_Continue;
                    }
                    found.held = found.scan->find(clang_getCursorType(child), found.depth + 1).held;
                    return found.held == Held::None ? CXChildVisit_Continue : CXChildVisit_Break;
                },
                &visit);
        }
        records_[key] = visit.held;
        return visit.held;
    }

    std::unordered_map<std::string, Held> records_;
};

// Why each Objective-C construct is not modeled, by the cursor Clang gives it.
struct Construct {
    const char* name;
    const char* reason;
};

std::optional<Construct> construct_of(CXCursorKind kind) {
    constexpr const char* kDispatch = "the method it runs is chosen at run time, by the receiver, and may do "
                                      "anything (RFC 0032 CLI-016)";
    constexpr const char* kExceptional = "its paths end in Objective-C exceptions and their cleanup, which "
                                         "this implementation does not follow (RFC 0032 CLI-018)";
    switch (kind) {
        case CXCursor_ObjCMessageExpr:
            return Construct{"an Objective-C message send", kDispatch};
        case CXCursor_ObjCForCollectionStmt:
            return Construct{"an Objective-C for-in loop",
                             "it enumerates a collection through messages (RFC 0032 CLI-016)"};
        case CXCursor_BlockExpr:
            return Construct{"a block", "it captures storage and runs whenever it is called, with copies, "
                                        "retains and releases of its own (RFC 0032 CLI-017)"};
        case CXCursor_ObjCAtTryStmt:
        case CXCursor_ObjCAtCatchStmt:
        case CXCursor_ObjCAtFinallyStmt:
            return Construct{"an Objective-C '@try'", kExceptional};
        case CXCursor_ObjCAtThrowStmt:
            return Construct{"an Objective-C '@throw'", kExceptional};
        case CXCursor_ObjCAtSynchronizedStmt:
            return Construct{"an Objective-C '@synchronized'",
                             "it locks an object through the runtime and unlocks it on every exit, an "
                             "exception's included (RFC 0032 CLI-018)"};
        case CXCursor_ObjCAutoreleasePoolStmt:
            return Construct{"an Objective-C '@autoreleasepool'",
                             "it releases every object autoreleased in it when it ends (RFC 0032 CLI-017)"};
        case CXCursor_ObjCStringLiteral:
            return Construct{"an Objective-C string literal", "it is an Objective-C object (RFC 0032 CLI-016)"};
        case CXCursor_ObjCSelectorExpr:
            return Construct{"an Objective-C '@selector'",
                             "a selector names a method chosen at run time (RFC 0032 CLI-016)"};
        case CXCursor_ObjCProtocolExpr:
            return Construct{"an Objective-C '@protocol'", "it is an Objective-C object (RFC 0032 CLI-016)"};
        case CXCursor_ObjCEncodeExpr:
            return Construct{"an Objective-C '@encode'", "it is the runtime's encoding of a type (RFC 0032 CLI-012)"};
        case CXCursor_ObjCBridgedCastExpr:
            return Construct{"an ARC bridged cast",
                             "it moves an object into or out of ARC's ownership (RFC 0032 CLI-017)"};
        case CXCursor_ObjCBoolLiteralExpr:
            return Construct{"an Objective-C boolean literal",
                             "Objective-C's 'BOOL' is not modeled (RFC 0032 CLI-012)"};
        case CXCursor_ObjCSelfExpr:
            return Construct{"Objective-C 'self'", kDispatch};
        case CXCursor_ObjCAvailabilityCheckExpr:
            return Construct{"an Objective-C '@available'",
                             "it asks the platform the program runs on, at run time (RFC 0032 CLI-012)"};
        default:
            return std::nullopt;
    }
}

// What a type found to be or hold Objective-C is, and why that is not
// modeled.
std::string described(Found found) {
    const char* what = "";
    const char* why = "";
    switch (found.held) {
        case Held::Object:
            what = "an Objective-C object";
            why = "under ARC it is retained and released implicitly, and a message to it runs a method chosen at run "
                  "time (RFC 0032 CLI-016, CLI-017)";
            break;
        case Held::Class:
            what = "an Objective-C class";
            why = "a message to it runs a method chosen at run time (RFC 0032 CLI-016)";
            break;
        case Held::Selector:
            what = "an Objective-C selector";
            why = "it names a method chosen at run time (RFC 0032 CLI-016)";
            break;
        case Held::Block:
            what = "a block";
            why = "it runs whenever it is called, on storage it captured, and is copied and released implicitly "
                  "(RFC 0032 CLI-017)";
            break;
        case Held::TooDeep:
            return "a type nested too deeply to tell whether it holds Objective-C, which checked code does not "
                   "model (RFC 0032 CLI-012)";
        case Held::None:
            break;
    }
    return std::string(found.inside ? "a type holding " : "") + what + ", which checked code does not model: " + why;
}

constexpr const char* kOutside = "; Objective-C belongs outside checked code, in ordinary functions and methods";

// The type a cursor gives a value, a declaration or a reference to a type, or
// nothing for any other cursor and for a function, whose parameters and result
// are followed apart.
std::optional<CXType> type_of(CXCursor cursor) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_FunctionDecl || kind == CXCursor_CXXMethod || kind == CXCursor_Constructor ||
        kind == CXCursor_Destructor || kind == CXCursor_ConversionFunction || kind == CXCursor_FunctionTemplate) {
        return std::nullopt;
    }
    if (kind == CXCursor_TypeRef || kind == CXCursor_ObjCClassRef || kind == CXCursor_ObjCSuperClassRef) {
        const CXType referenced = clang_getCursorType(clang_getCursorReferenced(cursor));
        return referenced.kind != CXType_Invalid ? referenced : clang_getCursorType(cursor);
    }
    if (clang_isExpression(kind) != 0 || clang_isDeclaration(kind) != 0) {
        return clang_getCursorType(cursor);
    }
    return std::nullopt;
}

// Refuses the first Objective-C in a function, in source order, and stops: what
// follows it is refused with it, and one refusal names the reason.
CXChildVisitResult visit(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    auto& scan = *static_cast<Scan*>(data);
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_ObjCProtocolRef) {
        scan.refuse(cursor, "Objective-C protocol '" + take(clang_getCursorSpelling(cursor)) +
                                "' is not modeled in checked code: it is an Objective-C object (RFC 0032 CLI-016)" +
                                kOutside);
        return CXChildVisit_Break;
    }
    if (const std::optional<Construct> construct = construct_of(kind)) {
        scan.refuse(cursor,
                    std::string(construct->name) + " is not modeled in checked code: " + construct->reason + kOutside);
        return CXChildVisit_Break;
    }
    if (const std::optional<CXType> type = type_of(cursor)) {
        if (const Found found = scan.find(*type); found.held != Held::None) {
            const std::string spelling = take(clang_getCursorSpelling(cursor));
            const std::string type_spelling = take(clang_getTypeSpelling(*type));
            const std::string subject =
                clang_isDeclaration(kind) != 0 && !spelling.empty() ? "'" + spelling + "' has type '" + type_spelling
                : clang_isExpression(kind) != 0                     ? "an expression has type '" + type_spelling
                                                                    : "type '" + type_spelling + "' is written here";
            scan.refuse(cursor, subject +
                                    (clang_isDeclaration(kind) != 0 || clang_isExpression(kind) != 0 ? "', " : ", ") +
                                    described(found) + kOutside);
            return CXChildVisit_Break;
        }
    }
    return CXChildVisit_Recurse;
}

} // namespace

std::vector<Diagnostic> objective_c_refusals(const std::vector<CXCursor>& functions,
                                             const std::vector<std::string>& clause_probes) {
    Scan scan;
    for (const CXCursor function : functions) {
        const CXType result = clang_getCursorResultType(function);
        if (const Found found = scan.find(result); found.held != Held::None) {
            scan.refuse(function, "the result of '" + take(clang_getCursorSpelling(function)) + "' has type '" +
                                      take(clang_getTypeSpelling(result)) + "', " + described(found) + kOutside);
            continue;
        }
        if (std::ranges::find(clause_probes, take(clang_getCursorSpelling(function))) == clause_probes.end()) {
            clang_visitChildren(function, visit, &scan);
            continue;
        }
        // A clause probe's own parameters are its function's, refused there;
        // the clause in it is looked at as in any function.
        struct Generated {
            Scan* scan = nullptr;
            CXCursor function = clang_getNullCursor();
        } generated{&scan, function};
        clang_visitChildren(
            function,
            [](CXCursor cursor, CXCursor parent, CXClientData data) {
                const auto& within = *static_cast<Generated*>(data);
                if (clang_getCursorKind(cursor) == CXCursor_ParmDecl &&
                    clang_equalCursors(parent, within.function) != 0) {
                    return CXChildVisit_Continue;
                }
                return visit(cursor, parent, within.scan);
            },
            &generated);
    }
    return std::move(scan.refusals);
}

} // namespace cppl::clangbridge::detail
