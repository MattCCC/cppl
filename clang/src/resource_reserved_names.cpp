#include "cppl/clang/resource_program.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <span>
#include <string>
#include <string_view>

// Names a program may not give its own declarations (SPEC.md MEM-052,
// MEM-058).
//
// [extern.names]/3-4 reserve each name the C standard library declares with
// external linkage, at namespace scope in the global namespace and as a
// function signature of either language linkage, and [extern.names]/1 each
// object name it declares. A program declaring one there is undefined
// ([reserved.names.general]), whatever its linkage; a compiler may give such
// a declaration the library function's meaning, as Clang does, in C++, to one
// with C language linkage (which `resource_reserved` refuses by its linkage).
// libclang reports no builtin (its C API has no counterpart of
// `FunctionDecl::getBuiltinID`), so the lowering refuses by name, whatever
// the signature and linkage: a function, or an unscoped enumerator, at
// global namespace scope, through linkage specifications, inline and unnamed
// namespaces, whose name is in the table below. A member, a function of a
// named namespace of the program's and a local are not reserved by it.
//
// [lex.name]/3 reserves every identifier that contains a double underscore or
// begins with an underscore and an uppercase letter, for any use, and every
// one that begins with an underscore in the global namespace; a program using
// one otherwise is ill-formed, no diagnostic required (C++17: undefined,
// [reserved.names]/2).
//
// The table is the C standard library's names with external linkage, as
// clause 7 of ISO/IEC 9899:2018 (C17) declares them and its Annex B
// summarizes them, for C++17, C++20 and C++23 ([intro.refs], [headers]), and
// the names ISO/IEC 9899:2024 (C23) adds to the headers C++26 incorporates
// ([headers], [support.c.headers]). It holds every header of clause 7, also
// those C++ does not incorporate (<complex.h>, <threads.h>, <stdatomic.h>),
// so that it never misses one. Every function of <math.h> and <complex.h>
// has a `float` and a `long double` form, its name followed by `f` or `l`;
// every function of <stdbit.h> a form for each unsigned type, its name
// followed by `_uc`, `_us`, `_ui`, `_ul` or `_ull`. The decimal
// floating-point forms of C23 (`d32`, `d64`, `d128`), which C++ does not
// have, and Annex K's bounds-checking interfaces, which no C++ header
// declares, are not in it.
namespace cppl::clangbridge::detail {

using bridge::take;

namespace {

// Each list holds names separated by one space.

// The functions of <math.h> (C17 7.12, then C23 7.12) and <complex.h> (C17
// 7.3), which have `f` and `l` forms.
constexpr auto kFloating = std::to_array<std::string_view>({
    "acos asin atan atan2 cos sin tan acosh asinh atanh cosh sinh tanh exp exp2 expm1 frexp ilogb ldexp log log10 "
    "log1p log2 logb modf scalbn scalbln cbrt fabs hypot pow sqrt erf erfc lgamma tgamma ceil floor nearbyint rint "
    "lrint llrint round lround llround trunc fmod remainder remquo copysign nan nextafter nexttoward fdim fmax fmin "
    "fma",
    "acospi asinpi atanpi atan2pi cospi sinpi tanpi exp10 exp10m1 exp2m1 compoundn log10p1 log2p1 logp1 pown powr "
    "rootn rsqrt roundeven fromfp ufromfp fromfpx ufromfpx fmaximum fminimum fmaximum_mag fminimum_mag fmaximum_num "
    "fminimum_num fmaximum_mag_num fminimum_mag_num nextup nextdown canonicalize llogb getpayload setpayload "
    "setpayloadsig totalorder totalordermag fadd dadd fsub dsub fmul dmul fdiv ddiv ffma dfma fsqrt dsqrt",
    "cacos casin catan ccos csin ctan cacosh casinh catanh ccosh csinh ctanh cexp clog cabs cpow csqrt carg cimag "
    "conj cproj creal CMPLX",
});

// The functions of <stdbit.h> (C23 7.18), each with a form per unsigned type.
constexpr std::string_view kBits =
    "stdc_leading_zeros stdc_leading_ones stdc_trailing_zeros stdc_trailing_ones stdc_first_leading_zero "
    "stdc_first_leading_one stdc_first_trailing_zero stdc_first_trailing_one stdc_count_zeros stdc_count_ones "
    "stdc_has_single_bit stdc_bit_width stdc_bit_floor stdc_bit_ceil";
constexpr auto kBitSuffixes = std::to_array<std::string_view>({"_uc", "_us", "_ui", "_ul", "_ull"});

// Every other name, by header.
constexpr auto kNames = std::to_array<std::string_view>({
    // <math.h>: classification and comparison, which C names as macros and
    // C++ declares as functions; `math_errhandling` may be an identifier
    // with external linkage.
    "fpclassify isfinite isinf isnan isnormal signbit isgreater isgreaterequal isless islessequal islessgreater "
    "isunordered iscanonical issignaling issubnormal iszero iseqsig math_errhandling",
    // <ctype.h>
    "isalnum isalpha isblank iscntrl isdigit isgraph islower isprint ispunct isspace isupper isxdigit tolower toupper",
    // <errno.h>, <setjmp.h>, <stdarg.h>: names that may be identifiers with
    // external linkage ([extern.names]/1 names `errno`, `setjmp`, `va_end`).
    "errno setjmp longjmp va_start va_arg va_copy va_end",
    // <fenv.h>
    "feclearexcept fegetexceptflag feraiseexcept fesetexceptflag fetestexcept fegetround fesetround fegetenv "
    "feholdexcept fesetenv feupdateenv fegetmode fesetmode fesetexcept fetestexceptflag",
    // <inttypes.h>, <locale.h>, <signal.h>, <stdckdint.h>
    "imaxabs imaxdiv strtoimax strtoumax wcstoimax wcstoumax setlocale localeconv signal raise ckd_add ckd_sub ckd_mul",
    // <stdatomic.h>
    "atomic_init atomic_thread_fence atomic_signal_fence atomic_is_lock_free atomic_store atomic_store_explicit "
    "atomic_load atomic_load_explicit atomic_exchange atomic_exchange_explicit atomic_compare_exchange_strong "
    "atomic_compare_exchange_strong_explicit atomic_compare_exchange_weak atomic_compare_exchange_weak_explicit "
    "atomic_fetch_add atomic_fetch_add_explicit atomic_fetch_sub atomic_fetch_sub_explicit atomic_fetch_or "
    "atomic_fetch_or_explicit atomic_fetch_xor atomic_fetch_xor_explicit atomic_fetch_and atomic_fetch_and_explicit "
    "atomic_flag_test_and_set atomic_flag_test_and_set_explicit atomic_flag_clear atomic_flag_clear_explicit "
    "kill_dependency",
    // <stdio.h>
    "remove rename tmpfile tmpnam fclose fflush fopen freopen setbuf setvbuf fprintf fscanf printf scanf snprintf "
    "sprintf sscanf vfprintf vfscanf vprintf vscanf vsnprintf vsprintf vsscanf fgetc fgets fputc fputs getc getchar "
    "gets putc putchar puts ungetc fread fwrite fgetpos fseek fsetpos ftell rewind clearerr feof ferror perror",
    // <stdlib.h>
    "atof atoi atol atoll strtod strtof strtold strtol strtoll strtoul strtoull strfromd strfromf strfroml rand srand "
    "aligned_alloc calloc free free_sized free_aligned_sized malloc memalignment realloc abort atexit at_quick_exit "
    "exit _Exit getenv quick_exit system bsearch qsort abs labs llabs div ldiv lldiv mblen mbtowc wctomb mbstowcs "
    "wcstombs",
    // <string.h>
    "memcpy memccpy memmove strcpy strncpy strdup strndup strcat strncat memcmp strcmp strcoll strncmp strxfrm memchr "
    "strchr strcspn strpbrk strrchr strspn strstr strtok memset memset_explicit strerror strlen",
    // <threads.h>
    "call_once cnd_broadcast cnd_destroy cnd_init cnd_signal cnd_timedwait cnd_wait mtx_destroy mtx_init mtx_lock "
    "mtx_timedlock mtx_trylock mtx_unlock thrd_create thrd_current thrd_detach thrd_equal thrd_exit thrd_join "
    "thrd_sleep thrd_yield tss_create tss_delete tss_get tss_set",
    // <time.h>, <uchar.h>
    "clock difftime mktime timegm time timespec_get timespec_getres asctime ctime gmtime gmtime_r localtime "
    "localtime_r strftime mbrtoc8 c8rtomb mbrtoc16 c16rtomb mbrtoc32 c32rtomb",
    // <wchar.h>
    "fwprintf fwscanf swprintf swscanf vfwprintf vfwscanf vswprintf vswscanf vwprintf vwscanf wprintf wscanf fgetwc "
    "fgetws fputwc fputws fwide getwc getwchar putwc putwchar ungetwc wcstod wcstof wcstold wcstol wcstoll wcstoul "
    "wcstoull wcscpy wcsncpy wmemcpy wmemmove wcscat wcsncat wcscmp wcscoll wcsncmp wcsxfrm wmemcmp wcschr wcscspn "
    "wcspbrk wcsrchr wcsspn wcsstr wcstok wmemchr wcslen wmemset wcsftime btowc wctob mbsinit mbrlen mbrtowc wcrtomb "
    "mbsrtowcs wcsrtombs",
    // <wctype.h>
    "iswalnum iswalpha iswblank iswcntrl iswdigit iswgraph iswlower iswprint iswpunct iswspace iswupper iswxdigit "
    "iswctype wctype towlower towupper towctrans wctrans",
});

bool listed(std::string_view list, std::string_view name) {
    for (std::size_t at = 0; at < list.size();) {
        const std::size_t end = std::min(list.find(' ', at), list.size());
        if (list.substr(at, end - at) == name) {
            return true;
        }
        at = end + 1;
    }
    return false;
}

bool any_listed(std::span<const std::string_view> lists, std::string_view name) {
    return std::ranges::any_of(lists, [name](std::string_view list) { return listed(list, name); });
}

bool c_library_name(std::string_view name) {
    if (name.empty()) {
        return false;
    }
    if (any_listed(kNames, name) || any_listed(kFloating, name)) {
        return true;
    }
    if ((name.ends_with('f') || name.ends_with('l')) && any_listed(kFloating, name.substr(0, name.size() - 1))) {
        return true;
    }
    if (listed(kBits, name)) {
        return true;
    }
    return std::ranges::any_of(kBitSuffixes, [name](std::string_view suffix) {
        return name.ends_with(suffix) && listed(kBits, name.substr(0, name.size() - suffix.size()));
    });
}

bool identifier(std::string_view name) {
    return !name.empty() && std::ranges::all_of(name, [](char c) {
        return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_';
    });
}

// Whether `declaration` is declared at namespace scope in the global
// namespace, or in a scope whose names unqualified lookup finds as the
// global namespace's: a linkage specification, an export declaration, an
// inline or an unnamed namespace, an unscoped enumeration ([namespace.def],
// [namespace.unnamed], [dcl.enum]).
bool global_namespace_scope(CXCursor declaration) {
    for (CXCursor parent = clang_getCursorSemanticParent(declaration); clang_Cursor_isNull(parent) == 0;
         parent = clang_getCursorSemanticParent(parent)) {
        switch (clang_getCursorKind(parent)) {
            case CXCursor_TranslationUnit:
                return true;
            case CXCursor_LinkageSpec:
            case CXCursor_UnexposedDecl:
                break;
            case CXCursor_Namespace:
                if (clang_Cursor_isInlineNamespace(parent) == 0 && clang_Cursor_isAnonymous(parent) == 0) {
                    return false;
                }
                break;
            case CXCursor_EnumDecl:
                if (clang_EnumDecl_isScoped(parent) != 0) {
                    return false;
                }
                break;
            default:
                return false;
        }
    }
    return false;
}

// What one declaration of a function says of its returning.
struct Returning {
    // It is declared `noreturn`: by the attribute `[[noreturn]]` or
    // `_Noreturn`, which libclang exposes by its tokens alone, or by the GNU
    // attribute, which Clang makes part of its type.
    bool never = false;
    // It has an attribute whose tokens could not be read: one a macro defined
    // in another file expands to, since libclang reads no tokens across
    // files. What such an attribute declares is not known, `noreturn` among
    // what it may.
    bool unread = false;
};

Returning returning(CXCursor function) {
    Returning found;
    const CXType type = clang_getCanonicalType(clang_getCursorType(function));
    if (take(clang_getTypeSpelling(type)).find("noreturn") != std::string::npos) {
        found.never = true;
        return found;
    }
    clang_visitChildren(
        function,
        [](CXCursor child, CXCursor, CXClientData data) {
            if (clang_isAttribute(clang_getCursorKind(child)) == 0) {
                return CXChildVisit_Continue;
            }
            auto* said = static_cast<Returning*>(data);
            CXTranslationUnit unit = clang_Cursor_getTranslationUnit(child);
            CXToken* tokens = nullptr;
            unsigned count = 0;
            clang_tokenize(unit, clang_getCursorExtent(child), &tokens, &count);
            if (count == 0) {
                said->unread = true;
            }
            for (unsigned index = 0; index < count; ++index) {
                const std::string spelling = take(clang_getTokenSpelling(unit, tokens[index]));
                if (spelling == "noreturn" || spelling == "_Noreturn" || spelling == "__noreturn__") {
                    said->never = true;
                }
            }
            if (tokens != nullptr) {
                clang_disposeTokens(unit, tokens, count);
            }
            return CXChildVisit_Continue;
        },
        &found);
    return found;
}

// Why `function` may not be defined or, where `called`, called as the
// resource program follows functions: this declaration of it or its first
// declares it `noreturn`, or has an attribute the lowering could not read,
// which may; or it is `main`, which a program may not use. None where it may.
std::optional<std::string> unusable_as(CXCursor function, bool called) {
    const Returning own = returning(function);
    const Returning first = returning(clang_getCanonicalCursor(function));
    if (own.never || first.never) {
        return std::string("it is declared 'noreturn', and returning from it is undefined ([dcl.attr.noreturn]), "
                           "while the resource program follows every function and call as returning");
    }
    if (own.unread || first.unread) {
        return std::string("it has an attribute a macro defined in another file expands to, which the lowering "
                           "could not read and which may declare it 'noreturn'; returning from a function declared "
                           "so is undefined ([dcl.attr.noreturn]), while the resource program follows every function "
                           "and call as returning");
    }
    if (called && clang_getCursorKind(function) == CXCursor_FunctionDecl &&
        take(clang_getCursorSpelling(function)) == "main" && global_namespace_scope(function)) {
        return std::string("the function 'main' shall not be used within a program ([basic.start.main])");
    }
    return std::nullopt;
}

} // namespace

std::optional<ResourceRefusal> resource_definition_refusal(CXCursor definition) {
    if (const std::optional<std::string> reserved = resource_reserved(definition)) {
        return resource_refusal(definition, "MEM-052",
                                "a function reserved to the implementation is not modeled by the resource program: " +
                                    *reserved);
    }
    if (const std::optional<std::string> unusable = unusable_as(definition, false)) {
        return resource_refusal(definition, "MEM-052",
                                "this function is not modeled by the resource program: " + *unusable);
    }
    return std::nullopt;
}

std::optional<std::string> resource_callee_refusal(std::string_view what, CXCursor named, CXCursor definition) {
    if (const std::optional<std::string> reserved = resource_reserved(definition)) {
        return "a call of " + std::string(what) + ", a function reserved to the implementation (" + *reserved +
               "), is not modeled by the resource program";
    }
    // A declaration after the definition may add the GNU attribute, which
    // the calls it precedes are compiled by ([dcl.attr.noreturn]/2 speaks of
    // the declarations before the call): `named` is the one the call found.
    std::optional<std::string> unusable = unusable_as(definition, true);
    if (!unusable.has_value() && clang_Cursor_isNull(named) == 0) {
        unusable = unusable_as(named, true);
    }
    if (unusable.has_value()) {
        return "a call of " + std::string(what) + " is not modeled by the resource program: " + *unusable;
    }
    return std::nullopt;
}

std::optional<std::string> resource_reserved_name(CXCursor declaration) {
    std::string name = take(clang_getCursorSpelling(declaration));
    if (clang_getCursorKind(declaration) == CXCursor_Destructor && name.starts_with('~')) {
        name.erase(0, 1);
    }
    if (!identifier(name)) {
        return std::nullopt;
    }
    if (name.find("__") != std::string::npos ||
        (name.size() > 1 && name[0] == '_' && name[1] >= 'A' && name[1] <= 'Z')) {
        return "its name '" + name +
               "' contains a double underscore or begins with an underscore and an uppercase letter, which C++ "
               "reserves to the implementation for any use ([lex.name])";
    }
    if (!global_namespace_scope(declaration)) {
        return std::nullopt;
    }
    if (name.starts_with('_')) {
        return "its name '" + name +
               "' begins with an underscore, which C++ reserves to the implementation in the global namespace "
               "([lex.name])";
    }
    if (c_library_name(name)) {
        return "its name '" + name +
               "' is one the C standard library declares, which C++ reserves to the implementation at global "
               "namespace scope whatever the signature ([extern.names])";
    }
    return std::nullopt;
}

} // namespace cppl::clangbridge::detail
