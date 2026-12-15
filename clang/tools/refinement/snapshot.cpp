// Standalone, read-only cursor extractor. Not linked into cppl, never
// produces a verification verdict. Libclang exposes a cursor view, not all
// implicit C++ operations. The output must be independently validated against
// the complete instantiated AST and C++ execution semantics before any proof
// about production source is claimed. No source-spelling parser is used.
#include <algorithm>
#include <clang-c/CXDiagnostic.h>
#include <clang-c/CXErrorCode.h>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <exception>
#include <fstream>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {
constexpr std::size_t max_nodes = 200000;
constexpr unsigned max_depth = 512;

struct OwnedString {
    CXString value;
    explicit OwnedString(CXString s) : value(s) {}
    ~OwnedString() {
        clang_disposeString(value);
    }
    OwnedString(const OwnedString&) = delete;
    OwnedString& operator=(const OwnedString&) = delete;
};
std::string str(CXString s) {
    const OwnedString owned(s);
    const char* text = clang_getCString(owned.value);
    return text ? text : "";
}
std::string usr(CXCursor c) {
    return clang_Cursor_isNull(c) ? "" : str(clang_getCursorUSR(clang_getCanonicalCursor(c)));
}
std::string hex(std::string_view s) {
    constexpr char digits[] = "0123456789abcdef";
    std::string result;
    for (const char byte : s) {
        const auto c = static_cast<unsigned char>(byte);
        result.push_back(digits[c >> 4]);
        result.push_back(digits[c & 15]);
    }
    return result;
}
struct Index {
    CXIndex value = clang_createIndex(0, 0);
    ~Index() {
        if (value)
            clang_disposeIndex(value);
    }
};
struct Unit {
    CXTranslationUnit value = nullptr;
    ~Unit() {
        if (value)
            clang_disposeTranslationUnit(value);
    }
};
struct Target {
    CXTargetInfo value;
    ~Target() {
        if (value)
            clang_TargetInfo_dispose(value);
    }
};
struct Diagnostic {
    CXDiagnostic value;
    ~Diagnostic() {
        if (value)
            clang_disposeDiagnostic(value);
    }
};
struct Location {
    std::string file;
    unsigned line = 0, column = 0, offset = 0;
};
Location location(CXSourceLocation loc, bool spelling) {
    CXFile f = nullptr;
    Location result;
    if (spelling)
        clang_getSpellingLocation(loc, &f, &result.line, &result.column, &result.offset);
    else
        clang_getExpansionLocation(loc, &f, &result.line, &result.column, &result.offset);
    if (f)
        result.file = str(clang_getFileName(f));
    return result;
}
void print_location(std::ostream& out, const Location& loc) {
    out << '\t' << hex(loc.file) << '\t' << loc.line << '\t' << loc.column << '\t' << loc.offset;
}

// Collect the complete direct cursor child list in Clang's visitation order.
// A callback may not allow a C++ exception to cross a C API boundary.
struct Children {
    std::vector<CXCursor> values;
    bool failed = false;
};
CXChildVisitResult add_child(CXCursor c, CXCursor, CXClientData data) noexcept {
    auto& out = *static_cast<Children*>(data);
    try {
        if (out.values.size() >= max_nodes) {
            out.failed = true;
            return CXChildVisit_Break;
        }
        out.values.push_back(c);
        return CXChildVisit_Continue;
    } catch (...) {
        out.failed = true;
        return CXChildVisit_Break;
    }
}
std::vector<CXCursor> children_of(CXCursor c) {
    Children children;
    if (clang_visitChildren(c, add_child, &children) || children.failed)
        throw std::runtime_error("incomplete cursor child inventory");
    return std::move(children.values);
}
// The cursor walk of a function does not necessarily visit declarations of
// its receiver's type. Export these separately, retaining the canonical USRs
// and target layout observations. Negative offsets and unresolved identities
// are retained as failures, never converted into unsigned offsets.
struct DeclarationList {
    std::vector<CXCursor> values;
    bool failed = false;
};
CXVisitorResult append_declaration(CXCursor cursor, CXClientData data) noexcept {
    auto& list = *static_cast<DeclarationList*>(data);
    try {
        if (list.values.size() >= max_nodes) {
            list.failed = true;
            return CXVisit_Break;
        }
        list.values.push_back(cursor);
        return CXVisit_Continue;
    } catch (...) {
        list.failed = true;
        return CXVisit_Break;
    }
}
void print_overrides(std::ostream& out, CXCursor method) {
    struct Overrides {
        CXCursor* values = nullptr;
        unsigned count = 0;
        ~Overrides() {
            if (values)
                clang_disposeOverriddenCursors(values);
        }
    } overrides;
    clang_getOverriddenCursors(method, &overrides.values, &overrides.count);
    if (overrides.count > max_nodes || (overrides.count != 0 && !overrides.values))
        throw std::runtime_error("incomplete overridden-method inventory");
    out << "method\t" << hex(usr(method)) << '\t' << hex(usr(clang_getCursorSemanticParent(method))) << '\t'
        << clang_CXXMethod_isVirtual(method) << '\t' << clang_CXXMethod_isPureVirtual(method) << '\t'
        << clang_getCursorExceptionSpecificationType(method) << '\t' << overrides.count;
    for (unsigned i = 0; i < overrides.count; ++i)
        out << '\t' << hex(usr(overrides.values[i]));
    out << '\n';
}
// Special-member classification is a cursor observation, not an inventory
// of implicit invocations. In particular defaulted operations may perform
// additional base/member operations that LibClang does not expose here.
void print_special_member(std::ostream& out, CXCursor method) {
    const auto kind = clang_getCursorKind(method);
    const bool ctor = kind == CXCursor_Constructor;
    const bool dtor = kind == CXCursor_Destructor;
    const bool member = kind == CXCursor_CXXMethod;
    if (!ctor && !dtor && !member)
        return;
    const bool copy_ctor = ctor && clang_CXXConstructor_isCopyConstructor(method) != 0;
    const bool move_ctor = ctor && clang_CXXConstructor_isMoveConstructor(method) != 0;
    const bool default_ctor = ctor && clang_CXXConstructor_isDefaultConstructor(method) != 0;
    const bool copy_assign = member && clang_CXXMethod_isCopyAssignmentOperator(method) != 0;
    const bool move_assign = member && clang_CXXMethod_isMoveAssignmentOperator(method) != 0;
    if (!ctor && !dtor && !copy_assign && !move_assign)
        return;
    out << "special-member\t" << hex(usr(method)) << '\t' << hex(usr(clang_getCursorSemanticParent(method))) << '\t'
        << copy_ctor << '\t' << move_ctor << '\t' << default_ctor << '\t' << dtor << '\t' << copy_assign << '\t'
        << move_assign << '\t' << clang_CXXMethod_isDefaulted(method) << '\t' << clang_CXXMethod_isDeleted(method)
        << '\t' << clang_getCursorExceptionSpecificationType(method) << '\n';
}

class RecordInventory {
    std::vector<std::string> seen;

  public:
    void print(std::ostream& out, CXType written, unsigned depth = 0) {
        auto type = clang_getCanonicalType(written);
        if (type.kind == CXType_Pointer || type.kind == CXType_LValueReference || type.kind == CXType_RValueReference)
            type = clang_getCanonicalType(clang_getPointeeType(type));
        if (type.kind != CXType_Record)
            return;
        const auto declaration = clang_getTypeDeclaration(type);
        const auto identity = usr(declaration);
        if (identity.empty()) {
            out << "unresolved-record\t" << hex(str(clang_getTypeSpelling(type))) << '\n';
            return;
        }
        if (std::find(seen.begin(), seen.end(), identity) != seen.end())
            return;
        if (depth >= max_depth || seen.size() >= max_nodes)
            throw std::runtime_error("record inventory limit exceeded");
        seen.push_back(identity);
        const auto definition = clang_getCursorDefinition(declaration);
        out << "record\t" << hex(identity) << '\t' << clang_Type_getSizeOf(type) << '\t' << clang_Type_getAlignOf(type)
            << '\t' << (clang_Cursor_isNull(definition) == 0) << '\n';
        if (clang_Cursor_isNull(definition))
            return;
        DeclarationList fields, bases;
        const auto fields_stopped = clang_Type_visitFields(type, append_declaration, &fields);
        const auto bases_stopped = clang_visitCXXBaseClasses(type, append_declaration, &bases);
        if (fields_stopped || bases_stopped || fields.failed || bases.failed)
            throw std::runtime_error("incomplete record layout inventory");
        for (std::size_t i = 0; i < fields.values.size(); ++i) {
            const auto field = fields.values[i];
            const auto ft = clang_getCanonicalType(clang_getCursorType(field));
            const bool bitfield = clang_Cursor_isBitField(field) != 0;
            out << "field\t" << hex(identity) << '\t' << i << '\t' << hex(usr(field)) << '\t'
                << hex(usr(clang_getTypeDeclaration(ft))) << '\t' << hex(str(clang_getTypeSpelling(ft))) << '\t'
                << clang_Cursor_getOffsetOfField(field) << '\t' << clang_Type_getSizeOf(ft) << '\t'
                << clang_Type_getAlignOf(ft) << '\t' << bitfield << '\t'
                << (bitfield ? clang_getFieldDeclBitWidth(field) : -1) << '\t' << clang_isConstQualifiedType(ft) << '\t'
                << clang_isVolatileQualifiedType(ft) << '\n';
        }
        for (std::size_t i = 0; i < bases.values.size(); ++i) {
            const auto base = bases.values[i];
            const auto bt = clang_getCanonicalType(clang_getCursorType(base));
            out << "base\t" << hex(identity) << '\t' << i << '\t' << hex(usr(clang_getTypeDeclaration(bt))) << '\t'
                << clang_getOffsetOfBase(definition, base) << '\t' << clang_isVirtualBase(base) << '\n';
        }
        for (const auto child : children_of(definition)) {
            const auto kind = clang_getCursorKind(child);
            if (kind == CXCursor_CXXMethod || kind == CXCursor_Destructor)
                print_overrides(out, child);
            print_special_member(out, child);
            if (kind == CXCursor_Constructor || kind == CXCursor_Destructor)
                out << "lifetime-method\t" << hex(identity) << '\t' << hex(usr(child)) << '\t'
                    << static_cast<unsigned>(kind) << '\t' << clang_getCursorExceptionSpecificationType(child) << '\n';
        }
        for (const auto field : fields.values)
            print(out, clang_getCursorType(field), depth + 1);
        for (const auto base : bases.values)
            print(out, clang_getCursorType(base), depth + 1);
    }
};
struct Search {
    std::string_view wanted;
    std::vector<CXCursor> matches;
    bool failed = false;
};
CXChildVisitResult find_function(CXCursor c, CXCursor, CXClientData data) noexcept {
    auto& search = *static_cast<Search*>(data);
    try {
        // Initial fragment is limited to free functions. Methods, lambdas,
        // templates and constructors need dedicated lifetime/call contracts.
        if (clang_getCursorKind(c) == CXCursor_FunctionDecl && clang_isCursorDefinition(c) && usr(c) == search.wanted) {
            if (std::none_of(search.matches.begin(), search.matches.end(),
                             [c](CXCursor old) { return clang_equalCursors(old, c) != 0; }))
                search.matches.push_back(c);
        }
        return CXChildVisit_Recurse;
    } catch (...) {
        search.failed = true;
        return CXChildVisit_Break;
    }
}

// These are structural *candidate* roles. CExpression is intentionally an
// opaque leaf, NOT a whitelist of safe C++ expressions. Its entire cursor
// subtree is still emitted; even a literal or implicit conversion needs a
// semantic contract at the declared target and dialect.
std::string_view role(CXCursorKind k) {
    switch (k) {
        case CXCursor_CompoundStmt:
            return "CCompound";
        case CXCursor_IfStmt:
            return "CIf";
        case CXCursor_WhileStmt:
            return "CWhile";
        case CXCursor_ReturnStmt:
            return "CReturn";
        case CXCursor_BreakStmt:
            return "CBreak";
        case CXCursor_ContinueStmt:
            return "CContinue";
        case CXCursor_NullStmt:
            return "CNull";
        default:
            return clang_isExpression(k) ? "CExpression" : "CUnsupported";
    }
}
// A deliberately narrow integral type view. The eight-bit-byte assumption
// is a target contract; these annotations are never a proof of the ABI.
struct ScalarType {
    unsigned width;
    bool is_signed;
    std::string rocq() const {
        return "(IntType " + std::to_string(width) + (is_signed ? " true)" : " false)");
    }
};
std::optional<ScalarType> scalar_type(CXType written) {
    const auto t = clang_getCanonicalType(written);
    if (clang_isVolatileQualifiedType(written) || clang_isVolatileQualifiedType(t))
        return std::nullopt;
    if (t.kind == CXType_Bool)
        return ScalarType{1, false};
    bool sign = false;
    switch (t.kind) {
        case CXType_Char_S:
        case CXType_SChar:
        case CXType_Short:
        case CXType_Int:
        case CXType_Long:
        case CXType_LongLong:
            sign = true;
            break;
        case CXType_Char_U:
        case CXType_UChar:
        case CXType_UShort:
        case CXType_UInt:
        case CXType_ULong:
        case CXType_ULongLong:
            break;
        default:
            return std::nullopt;
    }
    const auto bytes = clang_Type_getSizeOf(t);
    if (bytes <= 0 || bytes > 8)
        return std::nullopt;
    return ScalarType{static_cast<unsigned>(bytes) * 8U, sign};
}
struct EvaluatedInteger {
    CXEvalResult value;
    ~EvaluatedInteger() {
        if (value)
            clang_EvalResult_dispose(value);
    }
};
std::optional<std::string> integer_literal(CXCursor cursor) {
    const EvaluatedInteger result{clang_Cursor_Evaluate(cursor)};
    if (!result.value || clang_EvalResult_getKind(result.value) != CXEval_Int)
        return std::nullopt;
    if (clang_EvalResult_isUnsignedInt(result.value))
        return std::to_string(clang_EvalResult_getAsUnsigned(result.value));
    return std::to_string(clang_EvalResult_getAsLongLong(result.value));
}
struct Node {
    CXCursor cursor;
    std::vector<std::size_t> children;
};
class Inventory {
  public:
    std::vector<Node> nodes;
    std::size_t add(CXCursor c, unsigned depth = 0) {
        if (depth > max_depth || nodes.size() >= max_nodes)
            throw std::runtime_error("cursor inventory exceeds explicit extraction bounds");
        const auto id = nodes.size();
        nodes.push_back(Node{c, {}});
        for (const auto child : children_of(c)) {
            const auto child_id = add(child, depth + 1);
            // Recursion may reallocate nodes. Never hold a reference across it.
            nodes[id].children.push_back(child_id);
        }
        return id;
    }
    std::size_t body_root() const {
        std::optional<std::size_t> result;
        for (const auto id : nodes.at(0).children) {
            if (clang_getCursorKind(nodes.at(id).cursor) != CXCursor_CompoundStmt)
                continue;
            if (result)
                throw std::runtime_error("ambiguous function body");
            result = id;
        }
        if (!result)
            throw std::runtime_error("no compound function body");
        return *result;
    }
    std::optional<std::size_t> parameter_slot(CXCursor c) const {
        if (clang_Cursor_isNull(c) || clang_getCursorKind(c) != CXCursor_ParmDecl)
            return std::nullopt;
        for (const auto i : nodes.at(0).children) {
            if (clang_getCursorKind(nodes[i].cursor) == CXCursor_ParmDecl &&
                clang_equalCursors(clang_getCanonicalCursor(nodes[i].cursor), clang_getCanonicalCursor(c)))
                return i;
        }
        return std::nullopt;
    }
    std::optional<std::string> annotation(std::size_t id) const {
        const auto& node = nodes.at(id);
        const auto c = node.cursor;
        const auto kind = clang_getCursorKind(c);
        if (!clang_isExpression(kind))
            return std::nullopt;
        const auto type = scalar_type(clang_getCursorType(c));
        if (!type)
            return std::nullopt;
        const auto t = type->rocq();
        const auto arity = node.children.size();
        if (kind == CXCursor_IntegerLiteral || kind == CXCursor_CXXBoolLiteralExpr) {
            if (arity != 0)
                return std::nullopt;
            const auto v = integer_literal(c);
            if (v)
                return "ALiteral " + t + " (" + *v + ")%Z";
            return std::nullopt;
        }
        if (kind == CXCursor_DeclRefExpr) {
            if (arity != 0)
                return std::nullopt;
            const auto decl = clang_getCursorReferenced(c);
            const auto slot = parameter_slot(decl);
            if (!slot || !scalar_type(clang_getCursorType(decl)))
                return std::nullopt;
            if (!clang_equalTypes(clang_getCanonicalType(clang_getCursorType(c)),
                                  clang_getCanonicalType(clang_getCursorType(decl))))
                return std::nullopt;
            return "ALocal " + t + " " + std::to_string(*slot);
        }
        if (kind == CXCursor_ParenExpr || kind == CXCursor_UnexposedExpr) {
            if (arity != 1)
                return std::nullopt;
            const auto child = nodes[node.children[0]].cursor;
            const auto child_type = scalar_type(clang_getCursorType(child));
            if (!child_type)
                return std::nullopt;
            const bool same = clang_equalTypes(clang_getCanonicalType(clang_getCursorType(c)),
                                               clang_getCanonicalType(clang_getCursorType(child)));
            if (same)
                return "ATransparent " + t;
            // Integral contextual conversion to bool is a truth test, not narrowing.
            if (kind == CXCursor_UnexposedExpr && type->width == 1 && child_type->width != 1)
                return "AToBool";
            if (kind == CXCursor_UnexposedExpr && type->width != 1)
                return "AWiden " + t;
            return std::nullopt;
        }
        if (kind == CXCursor_UnaryOperator && arity == 1 && type->width == 1 &&
            clang_getCursorUnaryOperatorKind(c) == CXUnaryOperator_LNot)
            return "ANot";
        if (kind == CXCursor_ConditionalOperator && arity == 3)
            return "ASelect " + t;
        if (kind != CXCursor_BinaryOperator || arity != 2)
            return std::nullopt;
        const auto op = clang_getCursorBinaryOperatorKind(c);
        const char* arithmetic = nullptr;
        const char* relation = nullptr;
        switch (op) {
            case CXBinaryOperator_Assign: {
                // Only a direct write to a non-const scalar value parameter is
                // supported. Assignment remains a statement effect, never a pure
                // operand. Nested assignments and aliased lvalues are refused.
                const auto lhs = nodes[node.children[0]].cursor;
                if (clang_getCursorKind(lhs) != CXCursor_DeclRefExpr)
                    return std::nullopt;
                const auto decl = clang_getCursorReferenced(lhs);
                if (!parameter_slot(decl) || clang_isConstQualifiedType(clang_getCursorType(decl)))
                    return std::nullopt;
                if (!clang_equalTypes(clang_getCanonicalType(clang_getCursorType(lhs)),
                                      clang_getCanonicalType(clang_getCursorType(c))))
                    return std::nullopt;
                return "AAssign " + t;
            }
            case CXBinaryOperator_Add:
                arithmetic = "Add";
                break;
            case CXBinaryOperator_Sub:
                arithmetic = "Subtract";
                break;
            case CXBinaryOperator_Mul:
                arithmetic = "Multiply";
                break;
            case CXBinaryOperator_Div:
                arithmetic = "Divide";
                break;
            case CXBinaryOperator_Rem:
                arithmetic = "Remainder";
                break;
            case CXBinaryOperator_Shl:
                arithmetic = "ShiftLeft";
                break;
            case CXBinaryOperator_Shr:
                arithmetic = "ShiftRight";
                break;
            case CXBinaryOperator_EQ:
                relation = "Equal";
                break;
            case CXBinaryOperator_NE:
                relation = "NotEqual";
                break;
            case CXBinaryOperator_LT:
                relation = "Less";
                break;
            case CXBinaryOperator_LE:
                relation = "LessEqual";
                break;
            case CXBinaryOperator_GT:
                relation = "Greater";
                break;
            case CXBinaryOperator_GE:
                relation = "GreaterEqual";
                break;
            case CXBinaryOperator_LAnd:
                if (type->width == 1)
                    return "AAnd";
                break;
            case CXBinaryOperator_LOr:
                if (type->width == 1)
                    return "AOr";
                break;
            default:
                break;
        }
        if (relation && type->width == 1)
            return std::string("ACompare ") + relation;
        if (arithmetic && type->width != 1)
            return "ABinary " + t + " CoreMachineOperations." + arithmetic;
        return std::nullopt;
    }
    std::optional<std::string> function_signature() const {
        const auto function = nodes.at(0).cursor;
        if (clang_getCursorKind(function) != CXCursor_FunctionDecl || clang_Cursor_isVariadic(function))
            return std::nullopt;
        const auto result = scalar_type(clang_getCursorResultType(function));
        const int count = clang_Cursor_getNumArguments(function);
        if (!result || count < 0)
            return std::nullopt;
        std::string signature = "FunctionSignature [";
        for (int i = 0; i < count; ++i) {
            const auto arg = clang_Cursor_getArgument(function, static_cast<unsigned>(i));
            const auto slot = parameter_slot(arg);
            const auto type = scalar_type(clang_getCursorType(arg));
            if (!slot || !type || !nodes.at(*slot).children.empty())
                return std::nullopt;
            if (i != 0)
                signature += "; ";
            signature += "ParameterDecl " + std::to_string(*slot) + " " + type->rocq();
        }
        return signature + "] " + result->rocq();
    }
    // Accept only a direct, resolved free-function designator, possibly
    // wrapped in same-target parentheses or the implicit function-to-pointer
    // conversion. No arbitrary pointer expression or overloaded operator.
    bool direct_designator(std::size_t id, CXCursor declaration) const {
        const auto& n = nodes.at(id);
        const auto k = clang_getCursorKind(n.cursor);
        if (k == CXCursor_DeclRefExpr) {
            const auto referenced = clang_getCursorReferenced(n.cursor);
            return n.children.empty() && !clang_Cursor_isNull(referenced) &&
                   clang_equalCursors(clang_getCanonicalCursor(referenced), clang_getCanonicalCursor(declaration));
        }
        if ((k == CXCursor_ParenExpr || k == CXCursor_UnexposedExpr) && n.children.size() == 1)
            return direct_designator(n.children.front(), declaration);
        return false;
    }
    std::optional<std::string> call_annotation(std::size_t id) const {
        const auto& n = nodes.at(id);
        const auto c = n.cursor;
        if (clang_getCursorKind(c) != CXCursor_CallExpr || !scalar_type(clang_getCursorType(c)))
            return std::nullopt;
        const auto decl = clang_getCursorReferenced(c);
        if (clang_Cursor_isNull(decl) || clang_getCursorKind(decl) != CXCursor_FunctionDecl)
            return std::nullopt;
        const auto ft = clang_getCursorType(decl);
        const auto arity = clang_Cursor_getNumArguments(c);
        const auto declared_arity = clang_Cursor_getNumArguments(decl);
        const auto symbol = usr(decl);
        if (symbol.empty() || arity < 0 || declared_arity != arity || clang_isFunctionTypeVariadic(ft) ||
            n.children.size() != static_cast<std::size_t>(arity) + 1U || !direct_designator(n.children.front(), decl) ||
            !clang_equalTypes(clang_getCanonicalType(clang_getCursorType(c)),
                              clang_getCanonicalType(clang_getResultType(ft))))
            return std::nullopt;
        // Call arguments are identified by Clang, not merely by their order
        // in a token list. Extra/missing children refuse the candidate.
        std::string args = "[";
        for (int j = 0; j < arity; ++j) {
            const auto arg = clang_Cursor_getArgument(c, static_cast<unsigned>(j));
            const auto param = clang_Cursor_getArgument(decl, static_cast<unsigned>(j));
            const auto child = n.children[static_cast<std::size_t>(j) + 1U];
            if (clang_Cursor_isNull(arg) || clang_Cursor_isNull(param) ||
                !clang_equalCursors(arg, nodes.at(child).cursor) || !scalar_type(clang_getCursorType(arg)) ||
                !scalar_type(clang_getCursorType(param)) ||
                !clang_equalTypes(clang_getCanonicalType(clang_getCursorType(arg)),
                                  clang_getCanonicalType(clang_getCursorType(param))))
                return std::nullopt;
            if (j != 0)
                args += ';';
            args += std::to_string(child);
        }
        args += ']';
        return "ClangCallSites.DirectCall \"" + hex(symbol) + "\"%string " + std::to_string(n.children.front()) + " " +
               args;
    }
    void print_rocq(std::ostream& out, std::size_t root) const {
        out << "(* Untrusted Clang cursor snapshot. Structural candidate, no proof verdict. *)\n"
               "From Stdlib Require Import List ZArith String.\n"
               "From CppL Require Import NativeClangFragment NativeClangInventory NativeClangExpressions "
               "NativeArithmeticExecution CoreMachineOperations NativeClangFunction NativeScalarCallExecution "
               "NativeScalarControlLowering NativeClangCallSites.\n"
               "Import ListNotations ClangFragmentRefinement ArithmeticExecution ClangExpressionLowering "
               "ClangFunction.\n"
               "Local Open Scope nat_scope.\n" // An imported module leaves Z_scope open.
               "Definition extracted_nodes : snapshot := [\n";
        for (std::size_t i = 0; i < nodes.size(); ++i) {
            const Node& n = nodes[i];
            if (i)
                out << ";\n";
            out << "  mk_node " << role(clang_getCursorKind(n.cursor)) << " [";
            for (std::size_t j = 0; j < n.children.size(); ++j) {
                if (j)
                    out << ';';
                out << n.children[j];
            }
            out << ']';
        }
        out << "\n].\nDefinition extracted_root : nat := " << root
            << ".\n"
               "Definition extracted_shape := ClangInventoryRefinement.tree_inventory extracted_nodes.\n"
               "Definition extracted_candidate := translate_root extracted_nodes extracted_root.\n";
        out << "Definition extracted_annotations : annotations := [\n";
        for (std::size_t i = 0; i < nodes.size(); ++i) {
            if (i)
                out << ";\n";
            const auto a = annotation(i);
            if (a)
                out << "  Some (" << *a << ')';
            else
                out << "  None";
        }
        out << "\n].\nDefinition extracted_typed_candidate := "
               "translate_pure_body extracted_nodes extracted_annotations extracted_root.\n";
        out << "Definition extracted_calls : ClangCallSites.calls := [\n";
        for (std::size_t i = 0; i < nodes.size(); ++i) {
            if (i)
                out << ";\n";
            const auto a = call_annotation(i);
            if (a)
                out << "  Some (" << *a << ')';
            else
                out << "  None";
        }
        out << "\n].\n";
        const auto signature = function_signature();
        out << "Definition extracted_signature : option function_signature := ";
        if (signature)
            out << "Some (" << *signature << ')';
        else
            out << "None";
        out << ".\nDefinition extracted_bound_candidate := match extracted_signature with\n"
               "| Some sig => translate_function extracted_nodes extracted_annotations extracted_root sig\n"
               "| None => None end.\n"
               "Definition extracted_invoke (args : list Z) (fuel : nat) := match extracted_signature with\n"
               "| Some sig => invoke extracted_nodes extracted_annotations extracted_root sig args fuel\n"
               "| None => RefusedCandidate end.\n";
        const auto function = nodes.at(0).cursor;
        const auto exception_spec = clang_getCursorExceptionSpecificationType(function);
        const bool noexcept_function = exception_spec == CXCursor_ExceptionSpecificationKind_BasicNoexcept;
        const bool supported =
            signature.has_value() && (exception_spec == CXCursor_ExceptionSpecificationKind_None || noexcept_function);
        out << "Definition extracted_function : option ClangCallSites.function_source := ";
        if (!supported)
            out << "None.\n";
        else
            out << "match extracted_signature with Some sig => Some (ClangCallSites.FunctionSource \""
                << hex(usr(function))
                << "\"%string extracted_nodes extracted_annotations extracted_calls extracted_root sig"
                << (noexcept_function ? " true)" : " false)") << " | None => None end.\n";
        out << "Definition extracted_linked_candidate := match extracted_function with "
               "Some f => ClangCallSites.compile_linked [f] | None => None end.\n"
               "Definition extracted_executable_candidate : option ScalarCallExecution.function_body := "
               "match extracted_linked_candidate with Some [f] => Some f | _ => None end.\n";
    }
    // Describe the visible call designator without claiming its runtime target.
    // In particular a pointer's static function type does not identify a
    // callee. Missing or non-prototype designators remain unresolved.
    void print_call_designator(std::ostream& out, std::size_t id) const {
        const auto& n = nodes.at(id);
        const auto c = n.cursor;
        if (clang_getCursorKind(c) != CXCursor_CallExpr)
            return;
        const int arity = clang_Cursor_getNumArguments(c);
        if (arity < 0 || n.children.size() != static_cast<std::size_t>(arity) + 1U) {
            out << "call-designator-unresolved\t" << id << '\n';
            return;
        }
        const auto designator_id = n.children.front();
        const auto designator = nodes.at(designator_id).cursor;
        const auto written = clang_getCanonicalType(clang_getCursorType(designator));
        const bool pointer = written.kind == CXType_Pointer;
        const auto ft = pointer ? clang_getCanonicalType(clang_getPointeeType(written)) : written;
        const auto decl = clang_getCursorReferenced(c);
        const bool direct = !clang_Cursor_isNull(decl) && clang_getCursorKind(decl) == CXCursor_FunctionDecl &&
                            direct_designator(designator_id, decl);
        for (int j = 0; j < arity; ++j) {
            const auto arg = clang_Cursor_getArgument(c, static_cast<unsigned>(j));
            if (clang_Cursor_isNull(arg) ||
                !clang_equalCursors(arg, nodes.at(n.children[static_cast<std::size_t>(j) + 1U]).cursor)) {
                out << "call-designator-unresolved\t" << id << '\n';
                return;
            }
        }
        out << "call-designator\t" << id << '\t' << designator_id << '\t' << direct << '\t' << pointer << '\t'
            << hex(usr(decl)) << '\t' << static_cast<unsigned>(ft.kind) << '\t' << arity;
        if (ft.kind == CXType_FunctionProto || ft.kind == CXType_FunctionNoProto) {
            const int count = clang_getNumArgTypes(ft);
            out << '\t' << static_cast<unsigned>(clang_getFunctionTypeCallingConv(ft)) << '\t'
                << clang_isFunctionTypeVariadic(ft) << '\t' << clang_getExceptionSpecificationType(ft) << '\t'
                << hex(str(clang_getTypeSpelling(clang_getResultType(ft)))) << '\t' << count;
            for (int j = 0; j < count; ++j)
                out << '\t' << hex(str(clang_getTypeSpelling(clang_getArgType(ft, static_cast<unsigned>(j)))));
        } else {
            out << "\t-1\t-1\t-1\t\t-1";
        }
        out << '\n';
    }
    // Metadata is audit/debug input, not a certificate. In particular USRs,
    // offsets and type spellings are not proofs of identity or equality.
    void print_metadata(std::ostream& out, CXTranslationUnit tu, std::size_t root) const {
        out << "root\t" << root << '\n';
        RecordInventory records;
        for (std::size_t id = 0; id < nodes.size(); ++id) {
            const auto c = nodes[id].cursor;
            const auto k = clang_getCursorKind(c);
            const auto type = clang_getCursorType(c);
            const auto canonical = clang_getCanonicalType(type);
            const auto referenced = clang_getCursorReferenced(c);
            const auto extent = clang_getCursorExtent(c);
            const auto begin = clang_getRangeStart(extent), end = clang_getRangeEnd(extent);
            out << "node\t" << id << '\t' << static_cast<unsigned>(k) << '\t' << role(k) << '\t'
                << hex(str(clang_getCursorKindSpelling(k))) << '\t' << hex(str(clang_getCursorSpelling(c))) << '\t'
                << hex(usr(c)) << '\t' << hex(usr(referenced)) << '\t' << hex(usr(clang_getCursorSemanticParent(c)))
                << '\t' << hex(usr(clang_getCursorLexicalParent(c))) << '\t' << static_cast<unsigned>(type.kind) << '\t'
                << static_cast<unsigned>(canonical.kind) << '\t' << hex(str(clang_getTypeSpelling(type))) << '\t'
                << hex(str(clang_getTypeSpelling(canonical))) << '\t' << clang_Type_getSizeOf(canonical) << '\t'
                << clang_Type_getAlignOf(canonical) << '\t' << clang_isConstQualifiedType(type) << '\t'
                << clang_isVolatileQualifiedType(type) << '\t' << clang_getCursorExceptionSpecificationType(c) << '\t'
                << clang_isCursorDefinition(c);
            print_location(out, location(begin, true));
            print_location(out, location(end, true));
            print_location(out, location(begin, false));
            print_location(out, location(end, false));
            out << '\t' << nodes[id].children.size();
            for (const auto child : nodes[id].children)
                out << '\t' << child;
            out << '\n';
            print_call_designator(out, id);
            records.print(out, type);
            if (!clang_Cursor_isNull(referenced)) {
                records.print(out, clang_getCursorType(clang_getCursorSemanticParent(referenced)));
                const auto ref_kind = clang_getCursorKind(referenced);
                print_special_member(out, referenced);
                if (ref_kind == CXCursor_FieldDecl || ref_kind == CXCursor_CXXMethod ||
                    ref_kind == CXCursor_Constructor || ref_kind == CXCursor_Destructor)
                    out << "member-ref\t" << id << '\t' << hex(usr(referenced)) << '\t'
                        << hex(usr(clang_getCursorSemanticParent(referenced))) << '\n';
            }
            // Token spellings are retained only as supplementary evidence.
            // The caller must also preserve the actual source/header bytes.
            if (!clang_Range_isNull(extent)) {
                CXToken* tokens = nullptr;
                unsigned count = 0;
                clang_tokenize(tu, extent, &tokens, &count);
                struct Tokens {
                    CXTranslationUnit tu;
                    CXToken* values;
                    unsigned count;
                    ~Tokens() {
                        if (values)
                            clang_disposeTokens(tu, values, count);
                    }
                } cleanup{tu, tokens, count};
                out << "tokens\t" << id << '\t' << count;
                for (unsigned i = 0; i < count; ++i)
                    out << '\t' << static_cast<unsigned>(clang_getTokenKind(tokens[i])) << '\t'
                        << hex(str(clang_getTokenSpelling(tu, tokens[i])));
                out << '\n';
            }
        }
    }
};
struct InclusionWriter {
    std::ostream& out;
    bool failed = false;
};
void inclusion(CXFile file, CXSourceLocation* stack, unsigned count, CXClientData data) noexcept {
    auto& w = *static_cast<InclusionWriter*>(data);
    try {
        w.out << "include\t" << hex(str(clang_getFileName(file))) << '\t' << count;
        for (unsigned i = 0; i < count; ++i)
            print_location(w.out, location(stack[i], false));
        w.out << '\n';
        if (!w.out)
            w.failed = true;
    } catch (...) {
        w.failed = true;
    }
}
int run(int argc, char** argv) {
    if (argc < 5 || std::string_view(argv[4]) != "--") {
        std::cerr << "usage: cppl-clang-snapshot SOURCE FUNCTION_USR METADATA -- CLANG_ARGS...\n";
        return 2;
    }
    // Use the actual build's flags, target, headers, macros and language mode.
    // Argument list excludes compiler executable, input and output filenames.
    Index index;
    Unit unit;
    if (!index.value)
        throw std::runtime_error("cannot create Clang index");
    std::vector<const char*> args;
    for (int i = 5; i < argc; ++i)
        args.push_back(argv[i]);
    if (clang_parseTranslationUnit2(index.value, argv[1], args.data(), static_cast<int>(args.size()), nullptr, 0,
                                    CXTranslationUnit_DetailedPreprocessingRecord, &unit.value) != CXError_Success ||
        !unit.value)
        throw std::runtime_error("Clang failed to parse translation unit");
    for (unsigned i = 0; i < clang_getNumDiagnostics(unit.value); ++i) {
        const Diagnostic d{clang_getDiagnostic(unit.value, i)};
        const auto severity = clang_getDiagnosticSeverity(d.value);
        if (severity >= CXDiagnostic_Error) {
            throw std::runtime_error(str(clang_formatDiagnostic(d.value, clang_defaultDiagnosticDisplayOptions())));
        }
    }
    Search search{argv[2], {}, false};
    if (search.wanted.empty())
        throw std::runtime_error("empty function USR");
    if (clang_visitChildren(clang_getTranslationUnitCursor(unit.value), find_function, &search) || search.failed ||
        search.matches.size() != 1)
        throw std::runtime_error("expected one complete, unambiguous free-function definition for USR");
    Inventory inventory;
    inventory.add(search.matches.front());
    const auto root = inventory.body_root();
    const Target target{clang_getTranslationUnitTargetInfo(unit.value)};
    if (!target.value)
        throw std::runtime_error("missing target information");
    std::ofstream meta(argv[3], std::ios::binary | std::ios::trunc);
    if (!meta)
        throw std::runtime_error("cannot open metadata output");
    meta << "CPPL_CLANG_CURSOR_CANDIDATE_V3\n"
         << "clang\t" << hex(str(clang_getClangVersion())) << '\n'
         << "source\t" << hex(argv[1]) << '\n'
         << "usr\t" << hex(argv[2]) << '\n'
         << "target\t" << hex(str(clang_TargetInfo_getTriple(target.value))) << '\t'
         << clang_TargetInfo_getPointerWidth(target.value) << '\n';
    for (const auto arg : args)
        meta << "arg\t" << hex(arg) << '\n';
    InclusionWriter writer{meta};
    clang_getInclusions(unit.value, inclusion, &writer);
    if (writer.failed)
        throw std::runtime_error("incomplete inclusion inventory");
    inventory.print_metadata(meta, unit.value, root);
    meta.flush();
    if (!meta)
        throw std::runtime_error("incomplete metadata output");
    inventory.print_rocq(std::cout, root);
    if (!std::cout)
        throw std::runtime_error("incomplete Rocq snapshot output");
    return 0;
}
} // namespace
int main(int argc, char** argv) {
    try {
        return run(argc, argv);
    } catch (const std::exception& e) {
        std::cerr << "cursor extraction refused: " << e.what() << '\n';
        return 1;
    }
}
