#pragma once

#include "cppl/source/digest.hpp"
#include "cppl/source/representation.hpp"
#include "defaulted_members.hpp"
#include "places.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

// A structural snapshot of the ABI observations available through libclang.
// Erasure compares every field directly. Cross-unit statements bind a
// digest of the canonical signature alongside the formal contract. Neither
// check classifies the platform ABI or proves the backend.
class AbiSnapshot {
  public:
    // SPEC: TUBOUND-004. An ordinary function's USR need not include
    // the return type. With C linkage it can omit the parameters too.
    // Use the canonical prototype, including Clang's parameter adjustments.
    // Declaration attributes, names of parameters and body text can differ
    // across translation units. The native type and its layout must agree.
    [[nodiscard]] std::optional<source::Digest> interface_type(CXCursor cursor) {
        crossing_ = true;
        const auto callable = clang_getCanonicalType(clang_getCursorType(cursor));
        if (callable.kind != CXType_FunctionProto || !type(callable, 0))
            return std::nullopt;
        const auto kind = clang_getCursorKind(cursor);
        if (kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction || kind == CXCursor_Constructor ||
            kind == CXCursor_Destructor) {
            if (!type(clang_getCursorType(clang_getCursorSemanticParent(cursor)), 0))
                return std::nullopt;
        }
        source::Hasher hasher;
        hasher.update_field("cppl-clang-signature-v2");
        for (const auto& observed : fields_)
            hasher.update_field(observed);
        return hasher.finish();
    }

    [[nodiscard]] std::optional<std::vector<std::string>> function(CXCursor cursor) {
        const auto kind = clang_getCursorKind(cursor);
        if (!field(std::to_string(static_cast<unsigned>(kind))) || !field(bridge::take(clang_getCursorUSR(cursor))) ||
            !field(bridge::take(clang_Cursor_getMangling(cursor))) ||
            !field(std::to_string(static_cast<unsigned>(clang_getCursorLinkage(cursor)))) ||
            !field(std::to_string(static_cast<unsigned>(clang_getCursorVisibility(cursor)))) ||
            !field(std::to_string(static_cast<unsigned>(clang_Cursor_getStorageClass(cursor)))))
            return std::nullopt;
        if (!attributes(cursor))
            return std::nullopt;
        if (kind == CXCursor_Constructor || kind == CXCursor_Destructor) {
            auto* names = clang_Cursor_getCXXManglings(cursor);
            if (names == nullptr)
                return std::nullopt;
            struct Cleanup {
                CXStringSet* names;
                ~Cleanup() {
                    clang_disposeStringSet(names);
                }
            } cleanup{names};
            if (names->Count > 256 || !field(std::to_string(names->Count)))
                return std::nullopt;
            // The strings are owned by the set, not individually disposable.
            // Manglings form a set, not a layout order. Normalize the provider
            // enumeration order without losing any constructor/destructor variant.
            std::vector<std::string> ordered;
            for (unsigned i = 0; i < names->Count; ++i) {
                const char* text = clang_getCString(names->Strings[i]);
                if (!text)
                    return std::nullopt;
                ordered.emplace_back(text);
            }
            std::ranges::sort(ordered);
            for (const auto& name : ordered)
                if (!field(name))
                    return std::nullopt;
        }
        const auto callable = clang_getCanonicalType(clang_getCursorType(cursor));
        if (!field(bridge::take(clang_getTypeSpelling(callable))) ||
            !field(std::to_string(static_cast<unsigned>(clang_getFunctionTypeCallingConv(callable)))) ||
            !field(std::to_string(clang_getExceptionSpecificationType(callable))) ||
            !field(std::to_string(clang_isFunctionTypeVariadic(callable))) ||
            !field(std::to_string(static_cast<unsigned>(clang_Type_getCXXRefQualifier(callable)))))
            return std::nullopt;
        if (kind != CXCursor_Constructor && kind != CXCursor_Destructor && !type(clang_getCursorResultType(cursor), 0))
            return std::nullopt;
        const int count = clang_Cursor_getNumArguments(cursor);
        // The independently exposed prototype and declaration must agree.
        // Matching error sentinels are not evidence of an ABI signature.
        const int prototype_count = clang_getNumArgTypes(callable);
        if (callable.kind != CXType_FunctionProto || count < 0 || count > 256 || prototype_count != count ||
            !field(std::to_string(count)))
            return std::nullopt;
        if (kind != CXCursor_Constructor && kind != CXCursor_Destructor &&
            !clang_equalTypes(clang_getCanonicalType(clang_getResultType(callable)),
                              clang_getCanonicalType(clang_getCursorResultType(cursor))))
            return std::nullopt;
        for (int i = 0; i < count; ++i) {
            const auto parameter = clang_Cursor_getArgument(cursor, static_cast<unsigned>(i));
            if (clang_Cursor_isNull(parameter) || !attributes(parameter) || !type(clang_getCursorType(parameter), 0))
                return std::nullopt;
            // The prototype supplies the ABI-adjusted type (arrays and
            // functions in parameter declarations decay). Record it too;
            // do not infer an ABI parameter from the unadjusted declarator.
            const auto adjusted = clang_getArgType(callable, static_cast<unsigned>(i));
            if (adjusted.kind == CXType_Invalid || !type(adjusted, 0))
                return std::nullopt;
        }
        if (kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction || kind == CXCursor_Constructor ||
            kind == CXCursor_Destructor) {
            if (!field(std::to_string(clang_CXXMethod_isStatic(cursor))) ||
                !field(std::to_string(clang_CXXMethod_isConst(cursor))) ||
                !field(std::to_string(clang_CXXMethod_isVirtual(cursor))) ||
                !field(std::to_string(clang_CXXMethod_isPureVirtual(cursor))) ||
                !field(std::to_string(clang_CXXMethod_isDefaulted(cursor))) ||
                !field(std::to_string(clang_CXXMethod_isDeleted(cursor))) ||
                !type(clang_getCursorType(clang_getCursorSemanticParent(cursor)), 0))
                return std::nullopt;
        }
        return std::move(fields_);
    }

  private:
    static constexpr std::size_t kMaxFields = 16384;
    static constexpr std::size_t kMaxBytes = std::size_t{2} * 1024 * 1024;
    std::vector<std::string> fields_;
    std::size_t bytes_ = 0;
    bool crossing_ = false;

    bool field(std::string value) {
        if (fields_.size() >= kMaxFields || value.size() > kMaxBytes - bytes_)
            return false;
        bytes_ += value.size();
        fields_.push_back(std::move(value));
        return true;
    }

    bool attributes(CXCursor declaration) {
        std::size_t count = 0;
        for (const auto child : bridge::children_of(declaration)) {
            const auto kind = clang_getCursorKind(child);
            if (!clang_isAttribute(kind))
                continue;
            if (++count > 256 || !field("attribute") || !field(std::to_string(static_cast<unsigned>(kind))) ||
                !field(bridge::take(clang_getCursorSpelling(child))))
                return false;
            const auto unit = clang_Cursor_getTranslationUnit(child);
            CXToken* tokens = nullptr;
            unsigned length = 0;
            clang_tokenize(unit, clang_getCursorExtent(child), &tokens, &length);
            struct Cleanup {
                CXTranslationUnit unit;
                CXToken* tokens;
                unsigned length;
                ~Cleanup() {
                    clang_disposeTokens(unit, tokens, length);
                }
            } cleanup{unit, tokens, length};
            if (length > 4096 || (length != 0 && !tokens) || !field(std::to_string(length)))
                return false;
            for (unsigned i = 0; i < length; ++i) {
                if (!field(std::to_string(static_cast<unsigned>(clang_getTokenKind(tokens[i])))) ||
                    !field(bridge::take(clang_getTokenSpelling(unit, tokens[i]))))
                    return false;
            }
        }
        return field("attributes-end") && field(std::to_string(count));
    }

    // The name of the member of `owner` that declares the unnamed class or
    // enumeration `tag` along with itself, as `range` does in
    // `struct { int low; } range;`.
    static std::string declaring_member(CXCursor owner, CXCursor tag) {
        struct Search {
            CXCursor tag = clang_getNullCursor();
            std::string name;
        } search{tag, {}};
        clang_Type_visitFields(
            clang_getCursorType(owner),
            [](CXCursor member, CXClientData data) {
                auto& wanted = *static_cast<Search*>(data);
                auto held = clang_getCanonicalType(clang_getCursorType(member));
                while (held.kind == CXType_ConstantArray)
                    held = clang_getCanonicalType(clang_getArrayElementType(held));
                if (clang_equalCursors(clang_getTypeDeclaration(held), wanted.tag) == 0)
                    return CXVisit_Continue;
                wanted.name = bridge::take(clang_getCursorSpelling(member));
                return wanted.name.empty() ? CXVisit_Continue : CXVisit_Break;
            },
            &search);
        return search.name;
    }

    // Clang identifies an unnamed class or enumeration that declares a member by
    // its file and offset, which the erased text does not keep. It is identified
    // here by that member of its class, and what it declares by it. Everything
    // else is identified by its USR.
    static std::string identity_of(CXCursor cursor) {
        auto usr = bridge::take(clang_getCursorUSR(cursor));
        const auto parent = clang_getCursorSemanticParent(cursor);
        const auto kind = clang_getCanonicalType(clang_getCursorType(parent)).kind;
        if (kind != CXType_Record && kind != CXType_Enum)
            return usr;
        const auto owner = identity_of(parent);
        const bool unnamed = clang_Cursor_isAnonymous(cursor) != 0;
        if (unnamed) {
            if (const auto member = declaring_member(parent, cursor); !member.empty())
                return owner + "@type-of@" + member;
        }
        if (owner == bridge::take(clang_getCursorUSR(parent)))
            return usr;
        return owner + "@" + std::to_string(static_cast<unsigned>(clang_getCursorKind(cursor))) + "@" +
               (unnamed ? std::string() : bridge::take(clang_getCursorSpelling(cursor)));
    }

    // The spelling of a type, or what identifies it when that is not its USR: the
    // spelling of an unnamed one states where it is written.
    static std::string spelling_of(CXType type) {
        const auto declaration = clang_getTypeDeclaration(type);
        auto known = identity_of(declaration);
        return known == bridge::take(clang_getCursorUSR(declaration)) ? bridge::take(clang_getTypeSpelling(type))
                                                                      : known;
    }

    // Whether the first declaration of `member` writes an exception
    // specification. One whose tokens Clang does not give may do so.
    static bool states_exceptions(CXCursor member) {
        const auto first = clang_getCanonicalCursor(member);
        const auto unit = clang_Cursor_getTranslationUnit(first);
        CXToken* tokens = nullptr;
        unsigned count = 0;
        clang_tokenize(unit, clang_getCursorExtent(first), &tokens, &count);
        struct Cleanup {
            CXTranslationUnit unit;
            CXToken* tokens;
            unsigned count;
            ~Cleanup() {
                clang_disposeTokens(unit, tokens, count);
            }
        } cleanup{unit, tokens, count};
        if (count == 0 || count > 4096 || tokens == nullptr)
            return true;
        for (unsigned i = 0; i < count; ++i) {
            const auto text = bridge::take(clang_getTokenSpelling(unit, tokens[i]));
            if (text == "noexcept" || text == "throw")
                return true;
        }
        return false;
    }

    // The type of a member function and what it says of exceptions. A member
    // defaulted where it is declared gets that from the members and bases of its
    // class, and Clang works it out only once something asks for it, which one of
    // two units may do and the other not. Those members and bases are observed in
    // both, so nothing is lost where it is observed as implied.
    static std::pair<std::string, std::string> signature_of(CXCursor member) {
        auto spelling = bridge::take(clang_getTypeSpelling(clang_getCanonicalType(clang_getCursorType(member))));
        if (!first_defaulted(member) || states_exceptions(member))
            return {std::move(spelling), std::to_string(clang_getCursorExceptionSpecificationType(member))};
        constexpr std::string_view none = " noexcept";
        if (spelling.ends_with(none))
            spelling.resize(spelling.size() - none.size());
        return {std::move(spelling), "implied"};
    }

    // A use in just one unit can instantiate a storage constructor's
    // dependent noexcept. Bind that constructor to its template declaration
    // in both units. Only a nullary constructor inside a library sequence
    // qualifies. The actual boundary prototype and the erasure comparison
    // always retain their full resolved observations (TUBOUND-004).
    bool special_type(CXCursor member, bool sequence_storage) {
        const int exception = clang_getCursorExceptionSpecificationType(member);
        if (sequence_storage && clang_getCursorKind(member) == CXCursor_Constructor &&
            clang_Cursor_getNumArguments(member) == 0 && !clang_Cursor_isVariadic(member) &&
            (exception == CXCursor_ExceptionSpecificationKind_Uninstantiated ||
             exception == CXCursor_ExceptionSpecificationKind_ComputedNoexcept)) {
            const auto pattern = clang_getSpecializedCursorTemplate(member);
            if (clang_getCursorKind(pattern) == CXCursor_Constructor &&
                clang_Location_isInSystemHeader(clang_getCursorLocation(pattern)) &&
                clang_getCursorExceptionSpecificationType(pattern) ==
                    CXCursor_ExceptionSpecificationKind_ComputedNoexcept) {
                const auto origin = identity_of(pattern);
                const auto signature = bridge::take(clang_getTypeSpelling(clang_getCursorType(pattern)));
                return !origin.empty() && !signature.empty() && field("storage-constructor") && field(origin) &&
                       field(signature);
            }
        }
        auto [signature, exceptions] = signature_of(member);
        return field(std::move(signature)) && field(std::move(exceptions));
    }

    bool type(CXType written, unsigned depth, bool direct_argument = false, bool storage = false) {
        if (depth > 32 || written.kind == CXType_Invalid)
            return false;
        const auto canonical = clang_getCanonicalType(written);
        if (canonical.kind == CXType_Invalid)
            return false;
        const auto size = clang_Type_getSizeOf(canonical);
        if (!field(std::to_string(static_cast<unsigned>(canonical.kind))) || !field(spelling_of(canonical)) ||
            !field(std::to_string(size)) || !field(std::to_string(clang_Type_getAlignOf(canonical))) ||
            !field(std::to_string(clang_isConstQualifiedType(canonical))) ||
            !field(std::to_string(clang_isVolatileQualifiedType(canonical))) ||
            !field(std::to_string(clang_isRestrictQualifiedType(canonical))) ||
            !field(std::to_string(clang_getAddressSpace(canonical))))
            return false;
        if (canonical.kind == CXType_Vector || canonical.kind == CXType_ExtVector || canonical.kind == CXType_Complex) {
            const auto element = clang_getElementType(canonical);
            const auto count = clang_getNumElements(canonical);
            if (element.kind == CXType_Invalid || (canonical.kind != CXType_Complex && count <= 0))
                return false;
            return field(std::to_string(count)) && type(element, depth + 1);
        }
        if (canonical.kind == CXType_ConstantArray || canonical.kind == CXType_IncompleteArray) {
            const auto count = clang_getArraySize(canonical);
            if (canonical.kind == CXType_ConstantArray && count < 0)
                return false;
            return field(std::to_string(count)) && type(clang_getArrayElementType(canonical), depth + 1);
        }
        // Dynamic/dependent extents have no fixed observable layout at this
        // declaration. Do not certify them from a matching error sentinel.
        if (canonical.kind == CXType_VariableArray || canonical.kind == CXType_DependentSizedArray)
            return false;
        // Pointers and references to functions carry an ABI of their own.
        // Observe the canonical function type independently. Never traverse
        // recursive object-pointer graphs or infer lifetime from a layout.
        if (canonical.kind == CXType_Pointer || canonical.kind == CXType_LValueReference ||
            canonical.kind == CXType_RValueReference || canonical.kind == CXType_MemberPointer) {
            if (canonical.kind == CXType_MemberPointer) {
                const auto owner = clang_getCanonicalType(clang_Type_getClassType(canonical));
                const auto owner_declaration = clang_getTypeDeclaration(owner);
                if (owner.kind != CXType_Record || clang_Cursor_isNull(owner_declaration) ||
                    !field(spelling_of(owner)) || !field(identity_of(clang_getCanonicalCursor(owner_declaration))) ||
                    !field(std::to_string(clang_Type_getSizeOf(owner))) ||
                    !field(std::to_string(clang_Type_getAlignOf(owner))))
                    return false;
            }
            const auto target = clang_getCanonicalType(clang_getPointeeType(canonical));
            if (target.kind == CXType_FunctionProto || target.kind == CXType_FunctionNoProto)
                return type(target, depth + 1);
            if (target.kind == CXType_Invalid)
                return false;
            const auto declaration = clang_getTypeDeclaration(target);
            // SPEC: ABI-001, ERASE-010. A direct reference or pointer to a
            // complete object exposes the layout used by the caller and
            // callee. Two records can swap fields without changing size,
            // alignment or mangling. Follow this one edge only. The layout
            // walk handles inline subobjects, and recursive links keep
            // their ordinary pointer description. A forward declaration
            // remains an opaque handle on both sides.
            if ((depth == 0 || direct_argument) && canonical.kind != CXType_MemberPointer &&
                (target.kind == CXType_Record || target.kind == CXType_Enum) &&
                !clang_Cursor_isNull(clang_getCursorDefinition(declaration))) {
                return field("complete-referent") && type(target, depth + 1);
            }
            return field(std::to_string(static_cast<unsigned>(target.kind))) && field(spelling_of(target)) &&
                   field(std::to_string(clang_isConstQualifiedType(target))) &&
                   field(std::to_string(clang_isVolatileQualifiedType(target))) &&
                   field(std::to_string(clang_getAddressSpace(target))) &&
                   field(identity_of(clang_getCanonicalCursor(declaration))) &&
                   field(std::to_string(clang_Type_getSizeOf(target))) &&
                   field(std::to_string(clang_Type_getAlignOf(target)));
        }
        if (canonical.kind == CXType_FunctionProto || canonical.kind == CXType_FunctionNoProto) {
            if (!field(std::to_string(static_cast<unsigned>(clang_getFunctionTypeCallingConv(canonical)))) ||
                !field(std::to_string(clang_getExceptionSpecificationType(canonical))) ||
                !field(std::to_string(clang_isFunctionTypeVariadic(canonical))) ||
                !field(std::to_string(static_cast<unsigned>(clang_Type_getCXXRefQualifier(canonical)))) ||
                !type(clang_getResultType(canonical), depth + 1, depth == 0))
                return false;
            const int count = clang_getNumArgTypes(canonical);
            if (!field(std::to_string(count)) || count > 256)
                return false;
            if (canonical.kind == CXType_FunctionProto && count < 0)
                return false;
            for (int i = 0; i < count; ++i)
                if (!type(clang_getArgType(canonical, static_cast<unsigned>(i)), depth + 1, depth == 0))
                    return false;
            return true;
        }
        if (canonical.kind == CXType_Enum) {
            const auto declaration = clang_getTypeDeclaration(canonical);
            if (!field(identity_of(declaration)) || !type(clang_getEnumDeclIntegerType(declaration), depth + 1))
                return false;
            const auto definition = clang_getCursorDefinition(declaration);
            if (clang_Cursor_isNull(definition) || !attributes(definition))
                return false;
            std::size_t count = 0;
            for (const auto enumerator : bridge::children_of(definition)) {
                if (clang_getCursorKind(enumerator) != CXCursor_EnumConstantDecl)
                    continue;
                ++count;
                if (!field("enumerator") || !field(identity_of(enumerator)) ||
                    !field(std::to_string(clang_getEnumConstantDeclValue(enumerator))) ||
                    !field(std::to_string(clang_getEnumConstantDeclUnsignedValue(enumerator))))
                    return false;
            }
            return field("enum-end") && field(std::to_string(count));
        }
        if (canonical.kind != CXType_Record)
            return true;
        const auto declaration = clang_getTypeDeclaration(canonical);
        // Incomplete record declarations are legitimate behind references,
        // but a direct record observation needs a resolved layout. A pair
        // of equal error codes must not be certified as a record ABI.
        if (size < 0 || clang_Cursor_isNull(declaration))
            return false;
        const auto definition = clang_getCursorDefinition(declaration);
        if (clang_Cursor_isNull(definition) || !field(identity_of(clang_getCanonicalCursor(declaration))) ||
            !field(std::to_string(static_cast<unsigned>(clang_getCursorKind(definition)))) ||
            !field(std::to_string(clang_CXXRecord_isAbstract(definition))) ||
            !field(std::to_string(clang_isPODType(canonical))) || !attributes(definition))
            return false;
        const bool sequence_storage = crossing_ &&
                                      clang_Location_isInSystemHeader(clang_getCursorLocation(definition)) &&
                                      (storage || source::is_sequence(library_kind(declaration)));
        struct Visit {
            AbiSnapshot* self = nullptr;
            unsigned depth = 0;
            bool storage = false;
            bool ok = true;
            std::size_t count = 0;
        };
        Visit members{this, depth, sequence_storage};
        // Include direct fields in layout order; unlike record_fields(), this
        // includes unmodeled, mutable and bit-field members. Never substitute
        // the proof-model's leaf numbering for target offsets.
        clang_Type_visitFields(
            canonical,
            [](CXCursor member, CXClientData data) {
                auto& v = *static_cast<Visit*>(data);
                ++v.count;
                const auto offset = clang_Cursor_getOffsetOfField(member);
                v.ok = offset >= 0 && v.self->field("field") &&
                       v.self->field(bridge::take(clang_getCursorSpelling(member))) &&
                       v.self->field(identity_of(member)) &&
                       v.self->field(std::to_string(static_cast<unsigned>(clang_getCXXAccessSpecifier(member)))) &&
                       v.self->field(std::to_string(clang_CXXField_isMutable(member))) &&
                       v.self->field(std::to_string(offset)) &&
                       v.self->field(std::to_string(clang_Cursor_isBitField(member))) &&
                       v.self->field(std::to_string(clang_getFieldDeclBitWidth(member))) &&
                       v.self->attributes(member) &&
                       v.self->type(clang_getCursorType(member), v.depth + 1, false, v.storage);
                return v.ok ? CXVisit_Continue : CXVisit_Break;
            },
            &members);
        if (!members.ok || !field("fields-end") || !field(std::to_string(members.count)))
            return false;
        struct BaseVisit {
            AbiSnapshot* self = nullptr;
            CXCursor parent = clang_getNullCursor();
            unsigned depth = 0;
            bool storage = false;
            bool ok = true;
            std::size_t count = 0;
        };
        BaseVisit bases{this, definition, depth, sequence_storage};
        clang_visitCXXBaseClasses(
            canonical,
            [](CXCursor base, CXClientData data) {
                auto& v = *static_cast<BaseVisit*>(data);
                ++v.count;
                const auto offset = clang_getOffsetOfBase(v.parent, base);
                // No offset is invented for a base Clang does not locate.
                v.ok = offset >= 0 && v.self->field("base") &&
                       v.self->field(std::to_string(clang_isVirtualBase(base))) &&
                       v.self->field(std::to_string(static_cast<unsigned>(clang_getCXXAccessSpecifier(base)))) &&
                       v.self->field(std::to_string(offset)) &&
                       v.self->type(clang_getCursorType(base), v.depth + 1, false, v.storage);
                return v.ok ? CXVisit_Continue : CXVisit_Break;
            },
            &bases);
        if (!bases.ok || !field("bases-end") || !field(std::to_string(bases.count)))
            return false;
        // A nontrivial special member may affect the target's passing and
        // return ABI without adding a field or changing size/alignment.
        // Capture the declarations and first-declaration defaulting state;
        // this is not a substitute for the backend's ABI classification.
        std::size_t specials = 0;
        for (const auto member : bridge::children_of(definition)) {
            const auto kind = clang_getCursorKind(member);
            const auto spelling = bridge::take(clang_getCursorSpelling(member));
            if (kind != CXCursor_Constructor && kind != CXCursor_Destructor &&
                (kind != CXCursor_CXXMethod || spelling != "operator="))
                continue;
            if (++specials > 256 || !field("special-member") || !field(std::to_string(static_cast<unsigned>(kind))) ||
                !field(identity_of(clang_getCanonicalCursor(member))) || !special_type(member, sequence_storage) ||
                !field(std::to_string(clang_CXXMethod_isDefaulted(member))) ||
                !field(std::to_string(clang_CXXMethod_isDeleted(member))) ||
                !field(std::to_string(first_defaulted(member))) ||
                !field(std::to_string(clang_CXXMethod_isVirtual(member))) ||
                !field(std::to_string(static_cast<unsigned>(clang_getCXXAccessSpecifier(member)))) ||
                !field(std::to_string(static_cast<unsigned>(clang_getCursorAvailability(member)))) ||
                !field(std::to_string(static_cast<unsigned>(clang_getCursorLinkage(member)))) ||
                !field(std::to_string(
                    static_cast<unsigned>(clang_getFunctionTypeCallingConv(clang_getCursorType(member))))) ||
                !attributes(member))
                return false;
            if (kind == CXCursor_CXXMethod &&
                (!field(std::to_string(clang_CXXMethod_isCopyAssignmentOperator(member))) ||
                 !field(std::to_string(clang_CXXMethod_isMoveAssignmentOperator(member))) ||
                 !field(std::to_string(
                     static_cast<unsigned>(clang_Type_getCXXRefQualifier(clang_getCursorType(member))))) ||
                 !field(std::to_string(clang_CXXMethod_isConst(member)))))
                return false;
            if (kind == CXCursor_Constructor &&
                (!field(std::to_string(clang_CXXConstructor_isDefaultConstructor(member))) ||
                 !field(std::to_string(clang_CXXConstructor_isCopyConstructor(member))) ||
                 !field(std::to_string(clang_CXXConstructor_isMoveConstructor(member)))))
                return false;
        }
        if (!field("special-members-end") || !field(std::to_string(specials)))
            return false;
        // Record the template origin when the specialization's cursor hides
        // its instantiated declarations. Do not equate unrelated primaries
        // merely because they currently have equal layouts.
        const auto primary = clang_getSpecializedCursorTemplate(declaration);
        if (!field(clang_Cursor_isNull(primary) ? "non-specialization" : "specialization"))
            return false;
        if (!clang_Cursor_isNull(primary)) {
            const auto origin = identity_of(clang_getCanonicalCursor(primary));
            if (origin.empty() || !field(origin) || !attributes(primary))
                return false;
            const int count = clang_Type_getNumTemplateArguments(canonical);
            if (count > 256 || !field(std::to_string(count)))
                return false;
            for (int i = 0; i < count; ++i) {
                const auto argument = clang_Type_getTemplateArgumentAsType(canonical, static_cast<unsigned>(i));
                // Non-type arguments are already part of canonical type
                // spelling. Keep this explicit distinction in the snapshot.
                if (argument.kind == CXType_Invalid) {
                    if (!field("non-type-or-unexposed-argument"))
                        return false;
                } else if (!field("type-argument") ||
                           !field(bridge::take(clang_getTypeSpelling(clang_getCanonicalType(argument)))))
                    return false;
            }
        }
        // Capture every virtual declaration (including destructors) and the
        // exact direct override identities. This is not a vtable-slot ABI
        // classifier, but erasure may not change these dispatch inputs.
        std::size_t virtual_count = 0;
        for (const auto member : bridge::children_of(definition)) {
            const auto kind = clang_getCursorKind(member);
            if (kind != CXCursor_CXXMethod && kind != CXCursor_Destructor && kind != CXCursor_ConversionFunction)
                continue;
            if (!clang_CXXMethod_isVirtual(member))
                continue;
            ++virtual_count;
            auto [type_of_member, exceptions] = signature_of(member);
            if (!field("virtual") || !field(identity_of(member)) ||
                !field(bridge::take(clang_Cursor_getMangling(member))) || !field(std::move(type_of_member)) ||
                !field(std::to_string(clang_CXXMethod_isPureVirtual(member))) || !attributes(member))
                return false;
            const auto signature = clang_getCanonicalType(clang_getCursorType(member));
            if (signature.kind != CXType_FunctionProto ||
                !field(std::to_string(static_cast<unsigned>(clang_getFunctionTypeCallingConv(signature)))) ||
                !field(std::move(exceptions)) ||
                !field(std::to_string(static_cast<unsigned>(clang_Type_getCXXRefQualifier(signature)))) ||
                !field(std::to_string(clang_CXXMethod_isConst(member))) ||
                !field(std::to_string(clang_isFunctionTypeVariadic(signature))))
                return false;
            CXCursor* parents = nullptr;
            unsigned count = 0;
            clang_getOverriddenCursors(member, &parents, &count);
            struct ParentCleanup {
                CXCursor* cursors;
                ~ParentCleanup() {
                    clang_disposeOverriddenCursors(cursors);
                }
            } cleanup{parents};
            if (count > 4096 || (count != 0 && !parents) || !field(std::to_string(count)))
                return false;
            std::vector<std::string> identities;
            identities.reserve(count);
            for (unsigned i = 0; i < count; ++i) {
                auto identity = identity_of(clang_getCanonicalCursor(parents[i]));
                if (identity.empty())
                    return false;
                identities.push_back(std::move(identity));
            }
            std::ranges::sort(identities);
            for (const auto& identity : identities)
                if (!field(identity))
                    return false;
        }
        return field("virtual-end") && field(std::to_string(virtual_count));
    }
};

inline std::optional<std::vector<std::string>> abi_snapshot(CXCursor cursor) {
    return AbiSnapshot{}.function(cursor);
}

} // namespace cppl::clangbridge::detail
