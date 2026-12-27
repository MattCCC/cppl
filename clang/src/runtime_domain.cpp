#include "cppl/clang/runtime_domain.hpp"

#include "collect.hpp"
#include "constant_values.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "dispatch.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"
#include "resource_member_summaries.hpp"
#include "symbol_refusals.hpp"

#include <algorithm>
#include <array>
#include <clang-c/CXDiagnostic.h>
#include <clang-c/CXErrorCode.h>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

// The runtime-bearing definitions of a unit (runtime_domain.hpp, RFC 0031
// MSP-041). Every rule below errs toward listing: a definition listed that
// runs no code is refused needlessly, while one passed over that runs code
// would be claimed checked when nothing checked it.
namespace cppl::clangbridge {

namespace {

using detail::bridge::children_of;
using detail::bridge::presumed_location;
using detail::bridge::qualified_name_of;
using detail::bridge::take;
using detail::bridge::written_children_of;

// How deep an initializer, or a chain of variables one refers to, is read.
// Deeper is refused, never guessed at.
constexpr unsigned kMaxDepth = 256;
constexpr unsigned kMaxVariableChain = 16;
constexpr unsigned kMaxNamedTokens = 32;
constexpr std::size_t kMaxBoundarySites = 65536;

// The spellings of the tokens of `range`.
std::vector<std::string> spellings(CXTranslationUnit unit, CXSourceRange range) {
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, range, &tokens, &count);
    std::vector<std::string> result;
    result.reserve(count);
    for (unsigned index = 0; index < count; ++index) {
        result.push_back(take(clang_getTokenSpelling(unit, tokens[index])));
    }
    clang_disposeTokens(unit, tokens, count);
    return result;
}

// The tokens of a declaration before the name it declares: its specifiers,
// attributes written before it, and its type.
std::vector<std::string> specifiers(CXTranslationUnit unit, CXCursor declaration) {
    const CXSourceRange extent = clang_getCursorExtent(declaration);
    return spellings(unit, clang_getRange(clang_getRangeStart(extent), clang_getCursorLocation(declaration)));
}

bool has_word(const std::vector<std::string>& words, std::string_view word) {
    return std::ranges::contains(words, word);
}

bool is_function(CXCursorKind kind) {
    return kind == CXCursor_FunctionDecl || kind == CXCursor_CXXMethod || kind == CXCursor_Constructor ||
           kind == CXCursor_Destructor || kind == CXCursor_ConversionFunction;
}

// SPEC: FFI-008, FFI-011. An external definition with a plain native
// symbol can be entered without a checked call site. This observation is
// about possible callers, independent of the status of the function body.
// Match the target's linkage name, including the Mach-O prefix. No SDK
// spelling or attribute is evidence of a particular calling environment.
bool native_entry(CXCursor function) {
    if (clang_getCursorLinkage(function) != CXLinkage_External || !clang_isCursorDefinition(function))
        return false;
    const auto scope = clang_getCursorKind(detail::bridge::enclosing_scope(function));
    if (scope != CXCursor_TranslationUnit && scope != CXCursor_Namespace)
        return false;
    const auto name = take(clang_getCursorSpelling(function));
    if (name.empty() || name == "main")
        return false;
    const auto symbol = take(clang_Cursor_getMangling(function));
    return symbol == name || symbol == "_" + name;
}

// Inspect the runtime AST only. A reference to a pointer variable is not
// a direct call to a function of the same spelling. A virtual call can
// cross a boundary even when the static target has a visible definition.
CXChildVisitResult boundary_site(CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
    const auto at = clang_getCursorLocation(cursor);
    if (clang_Location_isInSystemHeader(at) != 0)
        return CXChildVisit_Continue;
    const auto kind = clang_getCursorKind(cursor);
    BoundaryKind boundary{};
    CXCursor target = clang_getNullCursor();
    if (kind == CXCursor_CallExpr) {
        target = clang_getCursorReferenced(cursor);
        if (detail::dispatched_dynamically(cursor, target))
            boundary = BoundaryKind::DynamicCall;
        else if (!is_function(clang_getCursorKind(target)))
            boundary = BoundaryKind::IndirectCall;
        else if (clang_Cursor_isNull(clang_getCursorDefinition(target)) != 0)
            boundary = BoundaryKind::ExternalCall;
        else
            return CXChildVisit_Recurse;
    } else if (kind == CXCursor_FunctionDecl && native_entry(cursor)) {
        boundary = BoundaryKind::NativeEntry;
        target = cursor;
    } else if (kind == CXCursor_ObjCMessageExpr) {
        boundary = BoundaryKind::ObjectiveCMessage;
        target = clang_getCursorReferenced(cursor);
    } else if (kind == CXCursor_GCCAsmStmt || kind == CXCursor_MSAsmStmt) {
        boundary = BoundaryKind::Assembly;
    } else {
        return CXChildVisit_Recurse;
    }

    auto& domain = *static_cast<RuntimeDomain*>(data);
    if (domain.boundaries.size() >= kMaxBoundarySites) {
        domain.truncated = true;
        return CXChildVisit_Break;
    }
    RuntimeBoundary site{boundary, presumed_location(at), {}, {}};
    if (clang_Cursor_isNull(target) == 0) {
        site.name = qualified_name_of(target);
        site.symbol = take(clang_getCursorUSR(target));
    }
    domain.boundaries.push_back(std::move(site));
    return CXChildVisit_Recurse;
}

// Declarations that can make no code run however the unit uses them: what
// they declare is a type, a name, a constant or a template, which runs only
// once instantiated, and an instantiation is emitted only where a listed
// definition brings it in.
bool runs_nothing(CXCursorKind kind) {
    switch (kind) {
        case CXCursor_FunctionTemplate:
        case CXCursor_ClassTemplate:
        case CXCursor_ClassTemplatePartialSpecialization:
        case CXCursor_TypeAliasTemplateDecl:
        case CXCursor_ConceptDecl:
        case CXCursor_TypedefDecl:
        case CXCursor_TypeAliasDecl:
        case CXCursor_EnumDecl:
        case CXCursor_EnumConstantDecl:
        case CXCursor_FieldDecl:
        case CXCursor_CXXAccessSpecifier:
        case CXCursor_CXXBaseSpecifier:
        case CXCursor_StaticAssert:
        case CXCursor_UsingDeclaration:
        case CXCursor_UsingDirective:
        case CXCursor_NamespaceAlias:
        case CXCursor_TemplateTypeParameter:
        case CXCursor_NonTypeTemplateParameter:
        case CXCursor_TemplateTemplateParameter:
            return true;
        default:
            // An expression standing directly in a scope is a template
            // argument of a specialization or another constant the declaration
            // is written with; an initializer is its variable's child.
            return clang_isAttribute(kind) != 0 || clang_isReference(kind) != 0 || clang_isExpression(kind) != 0;
    }
}

// Whether a declaration belongs to a template, as an out-of-line member of a
// class template does wherever it is written: it is a pattern, which runs
// nothing until instantiated (MSP-041).
bool in_template(CXCursor cursor) {
    for (CXCursor scope = clang_getCursorSemanticParent(cursor);
         clang_Cursor_isNull(scope) == 0 && clang_getCursorKind(scope) != CXCursor_TranslationUnit &&
         clang_isInvalid(clang_getCursorKind(scope)) == 0;
         scope = clang_getCursorSemanticParent(scope)) {
        switch (clang_getCursorKind(scope)) {
            case CXCursor_ClassTemplate:
            case CXCursor_ClassTemplatePartialSpecialization:
            case CXCursor_FunctionTemplate:
            case CXCursor_TypeAliasTemplateDecl:
                return true;
            default:
                break;
        }
    }
    return false;
}

CXType element_of(CXType type) {
    type = clang_getCanonicalType(type);
    while (type.kind == CXType_ConstantArray || type.kind == CXType_IncompleteArray ||
           type.kind == CXType_VariableArray || type.kind == CXType_DependentSizedArray) {
        type = clang_getCanonicalType(clang_getArrayElementType(type));
    }
    return type;
}

// Whether destroying an object of a type runs no code: its destructor is
// trivial, neither provided by the program nor virtual, and so is that of
// every base and member ([class.dtor]). Read from the type, so an implicit
// instantiation, whose members libclang does not show as children, is read
// like any other class. A kind of type the profile does not list is taken to
// run code.
bool destroyed_trivially(CXType type, unsigned depth) {
    if (depth > kMaxDepth) {
        return false;
    }
    type = element_of(type);
    if ((type.kind >= CXType_FirstBuiltin && type.kind <= CXType_LastBuiltin) || type.kind == CXType_Pointer ||
        type.kind == CXType_MemberPointer || type.kind == CXType_Enum || type.kind == CXType_LValueReference ||
        type.kind == CXType_RValueReference) {
        return true;
    }
    // A type libclang gives no kind of its own, such as `char8_t`, is read by
    // what Clang says of it: a POD type is destroyed trivially, and a
    // dependent one is not known to be.
    if (type.kind == CXType_Unexposed) {
        return clang_isPODType(type) != 0;
    }
    if (type.kind != CXType_Record) {
        return false;
    }
    struct Walk {
        unsigned depth = 0;
        bool trivial = true;
    } walk{depth};
    // A destructor written in the class and defaulted there is trivial where
    // the bases and members are; one defaulted later is provided.
    clang_visitCXXMethods(
        type,
        [](CXCursor method, CXClientData data) {
            auto& state = *static_cast<Walk*>(data);
            if (clang_getCursorKind(method) == CXCursor_Destructor &&
                (clang_CXXMethod_isDefaulted(method) == 0 || clang_CXXMethod_isVirtual(method) != 0)) {
                state.trivial = false;
                return CXVisit_Break;
            }
            return CXVisit_Continue;
        },
        &walk);
    const CXFieldVisitor part = [](CXCursor cursor, CXClientData data) {
        auto& state = *static_cast<Walk*>(data);
        if (!destroyed_trivially(clang_getCursorType(cursor), state.depth + 1)) {
            state.trivial = false;
            return CXVisit_Break;
        }
        return CXVisit_Continue;
    };
    if (walk.trivial) {
        clang_visitCXXBaseClasses(type, part, &walk);
    }
    if (walk.trivial) {
        clang_Type_visitFields(type, part, &walk);
    }
    return walk.trivial;
}

bool contains(const CXSourceRange& range, const source::SourceLocation& at) {
    const source::SourceLocation start = presumed_location(clang_getRangeStart(range));
    const source::SourceLocation end = presumed_location(clang_getRangeEnd(range));
    if (at.file != start.file || at.file != end.file) {
        return false;
    }
    return std::tie(start.line, start.column) <= std::tie(at.line, at.column) &&
           std::tie(at.line, at.column) <= std::tie(end.line, end.column);
}

class Scan {
  public:
    // A definition is lowered given the summaries derived from verified
    // contracts and those of the unit's constructors, destructors and member
    // functions (SPEC.md MEM-059, MEM-065, MEM-067).
    Scan(CXTranslationUnit unit, const RuntimeDomainRequest& request)
        : unit_(unit),
          request_(request),
          summaries_(request.certify_runtime
                         ? detail::resource_unit_summaries(unit, request.resource_summaries, request.terminating_loops)
                         : request.resource_summaries) {}

    bool scan_unit(CXIndex index) {
        return detail::visit_declarations(
            index, unit_,
            [](CXCursor item, CXCursor, CXClientData data) {
                static_cast<Scan*>(data)->declaration(item);
                return CXChildVisit_Continue;
            },
            this);
    }

    void declarations_of(CXCursor scope) {
        for (const CXCursor child : children_of(scope)) {
            declaration(child);
        }
    }

    // Each `template` that begins an explicit instantiation definition: a
    // `template` not followed by `<`, not a disambiguator after `.`, `->` or
    // `::`, and not after `extern`, which makes it a declaration that
    // instantiates nothing here. libclang shows no cursor for one.
    // What an explicit instantiation names, as written up to its `;`: "int
    // twice<int>(int)". A space stands only between two words.
    [[nodiscard]] std::string instantiated(const CXToken* tokens, unsigned first, unsigned count) const {
        std::string name;
        bool word_before = false;
        for (unsigned index = first; index < count && index < first + kMaxNamedTokens; ++index) {
            const std::string spelling = take(clang_getTokenSpelling(unit_, tokens[index]));
            if (spelling == ";") {
                break;
            }
            const bool word = clang_getTokenKind(tokens[index]) != CXToken_Punctuation;
            if (word && word_before) {
                name += ' ';
            }
            name += spelling;
            word_before = word;
        }
        return name;
    }

    void explicit_instantiations() {
        CXFile file = clang_getFile(unit_, request_.path.c_str());
        if (file == nullptr) {
            return;
        }
        std::size_t size = 0;
        if (clang_getFileContents(unit_, file, &size) == nullptr) {
            return;
        }
        const CXSourceRange whole =
            clang_getRange(clang_getLocationForOffset(unit_, file, 0),
                           clang_getLocationForOffset(unit_, file, static_cast<unsigned>(size)));
        CXToken* tokens = nullptr;
        unsigned count = 0;
        clang_tokenize(unit_, whole, &tokens, &count);
        for (unsigned index = 0; index < count; ++index) {
            if (clang_getTokenKind(tokens[index]) != CXToken_Keyword ||
                take(clang_getTokenSpelling(unit_, tokens[index])) != "template") {
                continue;
            }
            const std::string next = index + 1 < count ? take(clang_getTokenSpelling(unit_, tokens[index + 1])) : "";
            const std::string before = index > 0 ? take(clang_getTokenSpelling(unit_, tokens[index - 1])) : "";
            static constexpr std::array<std::string_view, 4> kNotInstantiating{".", "->", "::", "extern"};
            if (next == "<" || std::ranges::contains(kNotInstantiating, before)) {
                continue;
            }
            const CXSourceLocation at = clang_getTokenLocation(unit_, tokens[index]);
            RuntimeDefinition definition;
            definition.kind = RuntimeDefinitionKind::ExplicitInstantiation;
            definition.name = instantiated(tokens, index + 1, count);
            definition.location = presumed_location(at);
            definition.system_header = clang_Location_isInSystemHeader(at) != 0;
            definition.reason = "it is an explicit instantiation definition, which emits the definitions it "
                                "instantiates";
            found_.push_back(std::move(definition));
        }
        clang_disposeTokens(unit_, tokens, count);
    }

    [[nodiscard]] std::vector<RuntimeDefinition> finish(const std::vector<detail::TakenDefinition>& taken) {
        for (RuntimeDefinition& definition : found_) {
            if (definition.kind == RuntimeDefinitionKind::Function && !definition.symbol.empty() &&
                unsafe_symbols_.contains(definition.symbol)) {
                definition.unsafe = true;
                definition.resource_program.reset();
            }
        }
        for (const detail::TakenDefinition& definition : taken) {
            refuse(definition);
        }
        std::ranges::stable_sort(found_, {}, [](const RuntimeDefinition& definition) {
            return std::tie(definition.location.file, definition.location.line, definition.location.column);
        });
        return std::move(found_);
    }

  private:
    // A definition under a symbol the compiler takes for the library's or for
    // its own is covered by nothing: code the unit does not show calls it, and
    // a call of it need not run it. It is listed whatever it does, a variable
    // that runs no code and a function declared `unsafe` among them.
    void refuse(const detail::TakenDefinition& taken) {
        const std::string symbol = take(clang_getCursorUSR(taken.declaration));
        auto listed = std::ranges::find_if(found_, [&symbol](const RuntimeDefinition& definition) {
            return !symbol.empty() && definition.symbol == symbol;
        });
        if (listed == found_.end()) {
            RuntimeDefinition definition;
            definition.kind = clang_Cursor_hasVarDeclGlobalStorage(taken.declaration) == 1
                                  ? RuntimeDefinitionKind::StaticStorage
                                  : RuntimeDefinitionKind::Function;
            definition.name = qualified_name_of(taken.declaration);
            definition.symbol = symbol;
            definition.location = presumed_location(clang_getCursorLocation(taken.declaration));
            listed = found_.insert(found_.end(), std::move(definition));
        }
        listed->reason =
            "it has a symbol that is not the program's to give: " + taken.clause + " (SPEC.md DECLCOVER-031)";
        listed->unsafe = false;
        listed->resource_program.reset();
    }

    void declaration(CXCursor cursor) {
        const CXCursorKind kind = clang_getCursorKind(cursor);
        if (is_function(kind)) {
            note_unsafe(cursor);
            function(cursor);
            return;
        }
        if (kind == CXCursor_VarDecl ||
            (kind == CXCursor_UnexposedDecl && clang_Cursor_hasVarDeclGlobalStorage(cursor) == 1)) {
            variable(cursor);
            return;
        }
        switch (kind) {
            // A class's member functions and static data members, its nested
            // classes, and the functions its friend declarations define. A
            // class template's are templates; a specialization is a class like
            // any other.
            case CXCursor_Namespace:
            case CXCursor_LinkageSpec:
            case CXCursor_FriendDecl:
            case CXCursor_StructDecl:
            case CXCursor_ClassDecl:
            case CXCursor_UnionDecl:
                declarations_of(cursor);
                return;
            case CXCursor_UnexposedDecl:
                unexposed(cursor);
                return;
            default:
                break;
        }
        if (runs_nothing(kind)) {
            return;
        }
        const CXSourceLocation at = clang_getCursorLocation(cursor);
        RuntimeDefinition definition;
        definition.kind = RuntimeDefinitionKind::Unclassified;
        definition.name = take(clang_getCursorKindSpelling(kind));
        definition.location = presumed_location(at);
        definition.system_header = clang_Location_isInSystemHeader(at) != 0;
        definition.reason = "it is a declaration of a kind the profile does not classify";
        found_.push_back(std::move(definition));
    }

    // A declaration libclang does not expose: a variable template, an empty
    // declaration, a namespace-scope `asm`, or something else.
    void unexposed(CXCursor cursor) {
        const std::vector<std::string> words = spellings(unit_, clang_getCursorExtent(cursor));
        if (words.empty() || words.front() == ";" || words.front() == "template") {
            return; // an empty declaration, or a template, which runs nothing until instantiated
        }
        const CXSourceLocation at = clang_getCursorLocation(cursor);
        RuntimeDefinition definition;
        definition.location = presumed_location(at);
        definition.system_header = clang_Location_isInSystemHeader(at) != 0;
        if (words.front() == "asm" || words.front() == "__asm" || words.front() == "__asm__") {
            definition.kind = RuntimeDefinitionKind::FileScopeAssembly;
            definition.name = "asm";
            definition.reason = "it is assembly, which nothing in C++ semantics describes";
            found_.push_back(std::move(definition));
            return;
        }
        definition.kind = RuntimeDefinitionKind::Unclassified;
        definition.name = take(clang_getCursorSpelling(cursor));
        definition.reason = "it is a declaration of a kind the profile does not classify";
        found_.push_back(std::move(definition));
    }

    // Each declaration naming a function an `unsafe` declaration names, so a
    // definition of that function is known for a declared boundary wherever
    // it stands (SPEC.md UNSAFE-001).
    void note_unsafe(CXCursor cursor) {
        const source::SourceLocation at = presumed_location(clang_getCursorLocation(cursor));
        if (std::ranges::contains(request_.unsafe_functions, at)) {
            unsafe_symbols_.insert(take(clang_getCursorUSR(cursor)));
        }
    }

    void function(CXCursor cursor) {
        if (clang_isCursorDefinition(cursor) == 0 || in_template(cursor)) {
            return;
        }
        const std::vector<std::string> words = specifiers(unit_, cursor);
        // An immediate function runs only during translation (MSP-051).
        if (has_word(words, "consteval")) {
            return;
        }
        const CXSourceLocation at = clang_getCursorLocation(cursor);
        const bool system = clang_Location_isInSystemHeader(at) != 0;
        std::string reason = "its runtime operations are not modeled by the profile yet";
        if (system) {
            // A system header's inline function is emitted only where emitted
            // code refers to it, and only a listed definition can.
            const bool kept = std::ranges::any_of(children_of(cursor), [this](CXCursor child) {
                if (clang_isAttribute(clang_getCursorKind(child)) == 0) {
                    return false;
                }
                const std::vector<std::string> attribute = spellings(unit_, clang_getCursorExtent(child));
                return std::ranges::any_of(attribute, [](const std::string& word) {
                    static constexpr std::array<std::string_view, 8> kEmitted{
                        "used",        "__used__",        "retain",     "__retain__",
                        "constructor", "__constructor__", "destructor", "__destructor__"};
                    return std::ranges::contains(kEmitted, word);
                });
            });
            if (clang_Cursor_isFunctionInlined(cursor) != 0 && !kept) {
                return;
            }
            reason = kept ? "a system header defines it with an attribute that emits it in every unit"
                          : "a system header defines it out of line, so every unit including the header emits it";
        }
        RuntimeDefinition definition;
        definition.kind = RuntimeDefinitionKind::Function;
        definition.name = qualified_name_of(cursor);
        definition.symbol = take(clang_getCursorUSR(cursor));
        definition.location = presumed_location(at);
        definition.system_header = system;
        definition.reason = std::move(reason);
        const CXLinkageKind linkage = clang_getCursorLinkage(cursor);
        definition.external = linkage == CXLinkage_External || linkage == CXLinkage_UniqueExternal;
        definition.main = clang_getCursorKind(cursor) == CXCursor_FunctionDecl && definition.name == "main";
        const CXSourceRange extent = clang_getCursorExtent(cursor);
        for (const source::SourceLocation& block : request_.unsafe_blocks) {
            if (contains(extent, block)) {
                definition.unsafe_blocks.push_back(block);
            }
        }
        if (request_.certify_runtime && !system && definition.unsafe_blocks.empty() &&
            !unsafe_symbols_.contains(definition.symbol)) {
            auto modeled = detail::lower_runtime_resource_program(cursor, definition.symbol, summaries_,
                                                                  request_.terminating_loops);
            if (modeled) {
                const auto proven = request_.terminating_loops.find(definition.symbol);
                if (proven != request_.terminating_loops.end() && detail::resource_iteration(modeled->program)) {
                    definition.terminating_loops = proven->second.loops;
                }
                definition.resource_program = std::move(*modeled);
            } else {
                definition.reason = std::move(modeled.error().message);
            }
        }
        found_.push_back(std::move(definition));
    }

    void variable(CXCursor cursor) {
        if (clang_isCursorDefinition(cursor) == 0 || clang_Cursor_hasVarDeclGlobalStorage(cursor) != 1 ||
            in_template(cursor)) {
            return;
        }
        // A variable template's partial specialization is a pattern, which
        // runs nothing until instantiated. libclang shows it as a variable,
        // and marks it only in its USR, as `@VP>`. An instantiation, implicit
        // or explicit, and an explicit specialization, `template <>`, are
        // variables like any other. Were the mark to change, a pattern would
        // be refused, never an instantiation admitted.
        if (take(clang_getCursorUSR(cursor)).find("@VP>") != std::string::npos) {
            return;
        }
        std::set<std::string> seen;
        std::optional<std::string> reason = runtime_initialization(cursor, 0, seen);
        if (!reason.has_value()) {
            return;
        }
        const CXSourceLocation at = clang_getCursorLocation(cursor);
        RuntimeDefinition definition;
        definition.kind = RuntimeDefinitionKind::StaticStorage;
        definition.name = qualified_name_of(cursor);
        definition.symbol = take(clang_getCursorUSR(cursor));
        definition.location = presumed_location(at);
        definition.system_header = clang_Location_isInSystemHeader(at) != 0;
        definition.reason = std::move(*reason);
        found_.push_back(std::move(definition));
    }

    // Why initializing or destroying a variable of static or thread storage
    // duration may run code, or nothing when it cannot. It runs none where
    // destroying its type, or the object it refers to, runs nothing, and its
    // initializer is a constant the program image holds: one the language
    // requires to be constant (`constexpr`, `constinit`), the default
    // initialization of a trivial class (a POD), or one with no call and no
    // side effect that Clang evaluates to a number. An initializer that names a function, other than as
    // the function a constant evaluation calls, puts a way to reach it in the
    // program, and one that refers to another such variable brings that
    // variable's initialization in with it.
    std::optional<std::string> runtime_initialization(CXCursor variable, unsigned chain, std::set<std::string>& seen) {
        if (chain > kMaxVariableChain) {
            return "its initializer refers to variables further than the profile follows";
        }
        if (!seen.insert(take(clang_getCursorUSR(variable))).second) {
            return std::nullopt;
        }
        CXType type = clang_getCanonicalType(clang_getCursorType(variable));
        if (type.kind == CXType_LValueReference || type.kind == CXType_RValueReference) {
            // The object a reference is bound to, a temporary whose lifetime
            // the reference extends among them.
            type = clang_getPointeeType(type);
        }
        type = element_of(type);
        if (!destroyed_trivially(type, 0)) {
            return "its type has a destructor that is not trivial, which runs when the program ends";
        }
        const CXCursor initializer = clang_Cursor_getVarDeclInitializer(variable);
        if (clang_Cursor_isNull(initializer) != 0) {
            return std::nullopt;
        }
        const std::vector<std::string> words = specifiers(unit_, variable);
        const bool constant = has_word(words, "constexpr") || has_word(words, "constinit");
        // Default initialization of a trivial class: its constructor does
        // nothing, and the object is zero-initialized in the program image.
        const CXCursor constructor = clang_getCursorReferenced(initializer);
        if (!constant && clang_getCursorKind(initializer) == CXCursor_CallExpr &&
            clang_Cursor_getNumArguments(initializer) == 0 && clang_Cursor_isNull(constructor) == 0 &&
            clang_getCursorKind(constructor) == CXCursor_Constructor &&
            clang_CXXConstructor_isDefaultConstructor(constructor) != 0 && clang_isPODType(type) != 0) {
            return std::nullopt;
        }
        if (std::optional<std::string> found = expression(initializer, constant, false, 0, chain, seen)) {
            return found;
        }
        if (!constant) {
            CXEvalResult evaluated = clang_Cursor_Evaluate(initializer);
            if (evaluated == nullptr) {
                return "its initializer is not a constant, so it is evaluated when the program starts";
            }
            clang_EvalResult_dispose(evaluated);
        }
        return std::nullopt;
    }

    // What in an initializer can run code, or reach it, everything its text
    // names included, as the function a template argument hands on. `constant`
    // is whether the language evaluates it during translation; `callee` whether
    // the expression names the function a call calls.
    std::optional<std::string> expression(CXCursor cursor, bool constant, bool callee, unsigned depth, unsigned chain,
                                          std::set<std::string>& seen) {
        if (depth > kMaxDepth) {
            return "its initializer nests deeper than the profile reads";
        }
        const CXCursorKind kind = clang_getCursorKind(cursor);
        // MEM-036. A requires-expression yields only a Boolean. Its
        // requirements do not run and cannot pass a function address
        // to the initializer. Continue checking every sibling expression.
        if (kind == CXCursor_RequiresExpr && clang_getCanonicalType(clang_getCursorType(cursor)).kind == CXType_Bool)
            return std::nullopt;
        switch (kind) {
            case CXCursor_LambdaExpr:
                // A lambda that captures nothing, in a variable the language
                // initializes as a constant: the closure object has no
                // member, is constant-initialized and destroyed trivially, and
                // its call operator is an inline function, emitted only where
                // a definition calls it, and listed as a definition where the
                // program writes it.
                if (constant && captures_nothing(cursor)) {
                    lambda(cursor);
                    return std::nullopt;
                }
                if (constant) {
                    return "its initializer holds a lambda that captures, whose closure the profile does not read";
                }
                return "its initializer holds a lambda, whose body is code";
            case CXCursor_CXXNewExpr:
            case CXCursor_CXXDeleteExpr:
                return "its initializer allocates or releases storage";
            case CXCursor_CXXThrowExpr:
                return "its initializer throws";
            case CXCursor_CXXTypeidExpr:
            case CXCursor_CXXDynamicCastExpr:
                if (!constant) {
                    return "its initializer inspects a dynamic type when the program starts";
                }
                break;
            case CXCursor_CompoundAssignOperator:
                return "its initializer assigns";
            case CXCursor_BinaryOperator:
                if (clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign) {
                    return "its initializer assigns";
                }
                break;
            case CXCursor_UnaryOperator: {
                const CXUnaryOperatorKind unary = clang_getCursorUnaryOperatorKind(cursor);
                if (unary == CXUnaryOperator_PostInc || unary == CXUnaryOperator_PostDec ||
                    unary == CXUnaryOperator_PreInc || unary == CXUnaryOperator_PreDec) {
                    return "its initializer increments or decrements";
                }
                break;
            }
            case CXCursor_CallExpr: {
                const CXCursor called = clang_getCursorReferenced(cursor);
                // MEM-036. A target-width bit count on a defined constant
                // runs no code. Still visit its callee and its whole argument.
                if (!constant && !detail::constant_at_startup(cursor)) {
                    const std::string name = take(clang_getCursorSpelling(cursor));
                    return name.empty() ? "its initializer makes a call when the program starts"
                                        : "its initializer calls '" + name + "' when the program starts";
                }
                // In a constant evaluation the function called runs during
                // translation; only a function named in any other place is
                // reached by the program.
                const bool through_function =
                    clang_Cursor_isNull(called) == 0 &&
                    (is_function(clang_getCursorKind(called)) && clang_getCursorKind(called) != CXCursor_Constructor);
                bool first = true;
                for (const CXCursor child : written_children_of(cursor)) {
                    if (std::optional<std::string> found =
                            expression(child, constant, first && through_function, depth + 1, chain, seen)) {
                        return found;
                    }
                    first = false;
                }
                return std::nullopt;
            }
            case CXCursor_DeclRefExpr:
            case CXCursor_MemberRefExpr:
            case CXCursor_OverloadedDeclRef: {
                const CXCursor referenced = clang_getCursorReferenced(cursor);
                const CXCursorKind referenced_kind =
                    clang_Cursor_isNull(referenced) != 0 ? CXCursor_NoDeclFound : clang_getCursorKind(referenced);
                if (kind == CXCursor_OverloadedDeclRef || is_function(referenced_kind) ||
                    referenced_kind == CXCursor_FunctionTemplate) {
                    if (!callee) {
                        return "its initializer refers to the function '" + take(clang_getCursorSpelling(cursor)) +
                               "', which the program may then call";
                    }
                } else if (clang_isDeclaration(referenced_kind) != 0 &&
                           clang_Cursor_hasVarDeclGlobalStorage(referenced) == 1) {
                    const CXCursor definition = clang_getCursorDefinition(referenced);
                    if (clang_Cursor_isNull(definition) == 0) {
                        if (std::optional<std::string> found = runtime_initialization(definition, chain + 1, seen)) {
                            return "its initializer refers to '" + take(clang_getCursorSpelling(referenced)) +
                                   "', and " + *found;
                        }
                    }
                }
                // The object a member is read from.
                for (const CXCursor child : written_children_of(cursor)) {
                    if (std::optional<std::string> found = expression(child, constant, false, depth + 1, chain, seen)) {
                        return found;
                    }
                }
                return std::nullopt;
            }
            default:
                break;
        }
        // The function a call names, behind parentheses and implicit
        // conversions.
        const bool passes_callee = callee && (kind == CXCursor_UnexposedExpr || kind == CXCursor_ParenExpr);
        for (const CXCursor child : written_children_of(cursor)) {
            if (std::optional<std::string> found = expression(child, constant, passes_callee, depth + 1, chain, seen)) {
                return found;
            }
        }
        // MEM-036. Clang can fold undefined arithmetic, even when a later
        // conversion hides the integer result. Check the operator itself.
        if (!constant && (kind == CXCursor_BinaryOperator || kind == CXCursor_UnaryOperator)) {
            const auto result = clang_getCanonicalType(clang_getCursorType(cursor)).kind;
            if (result >= CXType_Bool && result <= CXType_Int128 && !detail::constant_at_startup(cursor)) {
                return "its initializer contains integer arithmetic not established as a defined constant";
            }
        }
        return std::nullopt;
    }

    // Whether a lambda captures nothing: its introducer is `[]`, with no
    // capture default and no capture, so its closure type has no member.
    [[nodiscard]] bool captures_nothing(CXCursor lambda) const {
        const std::vector<std::string> words = spellings(unit_, clang_getCursorExtent(lambda));
        return words.size() >= 2 && words[0] == "[" && words[1] == "]";
    }

    // The call operator of a lambda a constant holds. A system header's is an
    // inline function like any other it defines, emitted only where emitted
    // code calls it; the program's own is a function definition of the
    // domain, listed once however many variables refer to the constant.
    void lambda(CXCursor cursor) {
        const CXSourceLocation at = clang_getCursorLocation(cursor);
        if (clang_Location_isInSystemHeader(at) != 0) {
            return;
        }
        RuntimeDefinition definition;
        definition.kind = RuntimeDefinitionKind::Function;
        definition.name = "lambda";
        definition.location = presumed_location(at);
        definition.symbol = "lambda@" + definition.location.file + ":" + std::to_string(definition.location.line) +
                            ":" + std::to_string(definition.location.column);
        if (!lambdas_.insert(definition.symbol).second) {
            return;
        }
        definition.reason = "its runtime operations are not modeled by the profile yet";
        const CXSourceRange extent = clang_getCursorExtent(cursor);
        for (const source::SourceLocation& block : request_.unsafe_blocks) {
            if (contains(extent, block)) {
                definition.unsafe_blocks.push_back(block);
            }
        }
        found_.push_back(std::move(definition));
    }

    CXTranslationUnit unit_;
    const RuntimeDomainRequest& request_;
    detail::ResourceSummaries summaries_;
    std::vector<RuntimeDefinition> found_;
    std::set<std::string> unsafe_symbols_;
    std::set<std::string> lambdas_;
};

} // namespace

std::string_view describe(BoundaryKind kind) {
    switch (kind) {
        case BoundaryKind::ExternalCall:
            return "external_call";
        case BoundaryKind::IndirectCall:
            return "indirect_call";
        case BoundaryKind::DynamicCall:
            return "dynamic_call";
        case BoundaryKind::ObjectiveCMessage:
            return "objective_c_message";
        case BoundaryKind::Assembly:
            return "assembly";
        case BoundaryKind::NativeEntry:
            return "native_entry";
    }
    return "unknown";
}

std::expected<RuntimeDomain, std::string> scan_runtime_domain(const RuntimeDomainRequest& request) {
    CXIndex index = clang_createIndex(/*excludeDeclarationsFromPCH=*/0, /*displayDiagnostics=*/0);
    if (index == nullptr) {
        return std::unexpected("could not create a Clang index");
    }
    struct ReleaseIndex {
        CXIndex index;
        ~ReleaseIndex() {
            clang_disposeIndex(index);
        }
    } release_index{index};

    std::vector<std::string> arguments = request.arguments;
    arguments.emplace_back("-w");
    arguments.emplace_back("-x");
    arguments.push_back(request.language);
    std::vector<const char*> argv;
    argv.reserve(arguments.size());
    for (const std::string& argument : arguments) {
        argv.push_back(argument.c_str());
    }
    CXTranslationUnit unit = nullptr;
    const CXErrorCode error =
        clang_parseTranslationUnit2(index, request.path.c_str(), argv.data(), static_cast<int>(argv.size()), nullptr, 0,
                                    CXTranslationUnit_None, &unit);
    if (error != CXError_Success || unit == nullptr) {
        return std::unexpected("Clang failed to parse '" + request.path + "'");
    }
    struct ReleaseUnit {
        CXTranslationUnit unit;
        ~ReleaseUnit() {
            clang_disposeTranslationUnit(unit);
        }
    } release_unit{unit};

    RuntimeDomain domain;
    if (CXTargetInfo target = clang_getTranslationUnitTargetInfo(unit); target != nullptr) {
        domain.target = take(clang_TargetInfo_getTriple(target));
        clang_TargetInfo_dispose(target);
    }
    if (request.certify_runtime) {
        CXFile file = clang_getFile(unit, request.path.c_str());
        if (file != nullptr) {
            std::size_t size = 0;
            if (const char* bytes = clang_getFileContents(unit, file, &size); bytes != nullptr) {
                domain.runtime_digest = source::hash_bytes(std::string_view(bytes, size)).to_hex();
            }
        }
    }
    const unsigned diagnostic_count = clang_getNumDiagnostics(unit);
    for (unsigned position = 0; position < diagnostic_count; ++position) {
        CXDiagnostic diagnostic = clang_getDiagnostic(unit, position);
        const CXDiagnosticSeverity severity = clang_getDiagnosticSeverity(diagnostic);
        if (severity == CXDiagnostic_Error || severity == CXDiagnostic_Fatal) {
            domain.errors.push_back(take(clang_getDiagnosticSpelling(diagnostic)));
        }
        clang_disposeDiagnostic(diagnostic);
    }
    if (!domain.errors.empty()) {
        return domain;
    }

    if (request.observe_boundaries && !detail::visit_declarations(index, unit, boundary_site, &domain))
        return std::unexpected("Clang failed to enumerate exported runtime boundaries in '" + request.path + "'");
    Scan scan(unit, request);
    if (!scan.scan_unit(index))
        return std::unexpected("Clang failed to enumerate runtime declarations in '" + request.path + "'");
    scan.explicit_instantiations();
    const auto taken = detail::taken_definitions(index, unit, Selection{});
    if (!taken)
        return std::unexpected("Clang failed to enumerate the definitions of '" + request.path + "'");
    domain.definitions = scan.finish(*taken);
    if (request.observe_boundaries) {
        for (const auto& definition : domain.definitions) {
            if (definition.kind != RuntimeDefinitionKind::FileScopeAssembly || definition.system_header)
                continue;
            if (domain.boundaries.size() >= kMaxBoundarySites) {
                domain.truncated = true;
                break;
            }
            domain.boundaries.push_back({BoundaryKind::Assembly, definition.location, {}, {}});
        }
    }
    return domain;
}

} // namespace cppl::clangbridge
