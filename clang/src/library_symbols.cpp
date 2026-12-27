#include "cppl/clang/library_symbols.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <span>
#include <string>
#include <string_view>

// The names a program may not give a function or an object of its own (SPEC.md
// DECLCOVER-031, MEM-052), and whom each belongs to.
//
// The C standard library's are those with external linkage that clause 7 of
// ISO/IEC 9899:2018 (C17) declares and its Annex B summarizes, for C++17, C++20
// and C++23 ([intro.refs], [headers]), and those ISO/IEC 9899:2024 (C23) adds to
// the headers C++26 incorporates ([headers], [support.c.headers]). Every header
// of clause 7 is there, also those C++ does not incorporate (<complex.h>,
// <threads.h>, <stdatomic.h>), so that it never misses one. The decimal
// floating-point forms of C23 (`d32`, `d64`, `d128`), which C++ does not have,
// and Annex K's bounds-checking interfaces, which no C++ header declares, are
// not in it.
//
// The compiler's are read from three tables of LLVM 22, and
// tests/unit/library_symbols_test.cpp compares them with those of the LLVM the
// build uses, so that a release that knows one more name fails a test:
// TargetLibraryInfo.td, the functions the optimizer knows by symbol and
// signature; RuntimeLibcalls.td, those the code generator calls; and Clang's
// Builtins.td, the library functions its front end knows by name and type. What
// they name by a reserved form (`__divti3`, `_Unwind_Resume`) is told by the
// form, and by the form alone what Clang's own code generation calls beside them
// (`__cxa_throw`, `__dynamic_cast`, `__stack_chk_fail`).
namespace cppl::clangbridge {

namespace {

// Each list holds names separated by one space.

// The functions of <math.h> (C17 7.12, then C23 7.12) and <complex.h> (C17
// 7.3), each with a `float` and a `long double` form, its name followed by `f`
// or `l`.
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

// Every other name of the C standard library, by header.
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

// The functions the code generator calls itself, and the objects it reads, but
// for the C library's.
constexpr auto kCalled = std::to_array<std::string_view>({
    // RuntimeLibcalls.td: BSD's and GNU's libraries, Windows, SPARC,
    // Emscripten and Hexagon.
    "bzero sincos sincosf sincosl sincosf128 sincospi sincospif sincospil _alldiv _allmul _allrem _alloca _aulldiv "
    "_aullrem _chkstk .div .rem .udiv .umul .urem emscripten_return_address hexagon_memcpy_forward_vp4cp4n2",
    // RuntimeLibcalls.td: the vector functions of Apple's Accelerate.
    "vacosf vacoshf vasinf vasinhf vatan2f vatanf vatanhf vceilf vcosf vcoshf vexpf vexpm1f vfabsf vfloorf vlog10f "
    "vlog1pf vlogbf vlogf vsinf vsinhf vsqrtf vtanf vtanhf",
    // In no table: the names of the code generators of Clang and LLVM that
    // have no reserved form, for profiling, thread-local storage, structured
    // exceptions, pure virtual functions, AIX's `atexit` and asynchronous
    // frames.
    "_except_handler3 _fltused _mcount _objc_empty_cache _objc_empty_vtable _purecall _seh_longjmp_unwind "
    "_seh_longjmp_unwind4 _setjmp3 _tls_array _tls_index _tlv_atexit _tlv_bootstrap mcount "
    "swift_async_extendedFramePointerFlags unatexit",
});

// The beginnings of the names of runtime libraries the code generator calls:
// Objective-C's, the vector libraries, and z/OS's. C++ mangles no declaration to
// a name that begins with `_ZGV`: a guard variable's does, and that of a vector
// function.
constexpr auto kCalledFamilies =
    std::to_array<std::string_view>({"objc_", "armpl_", "amd_vr", "Sleef_", "_simd_", "_ZGV", "@@"});

// Clang's own library builtins, but for the C library's: Builtins.td in the
// languages that C++ and Objective-C++ units are read in, then Microsoft's and
// those of x86.
constexpr auto kBuiltins = std::to_array<std::string_view>({
    "alloca bcmp bcopy bzero finite finitef finitel getcontext index memalign mempcpy pthread_create rindex savectx "
    "siglongjmp sigsetjmp sincos sincosf sincosl stpcpy stpncpy strcasecmp strlcat strlcpy strncasecmp vfork _exit "
    "_longjmp _setjmp NSLog NSLogv",
    "_abnormal_termination _alloca _bittest _bittest64 _bittestandcomplement _bittestandcomplement64 "
    "_bittestandreset _bittestandreset64 _bittestandset _bittestandset64 _byteswap_uint64 _byteswap_ulong "
    "_byteswap_ushort _exception_code _exception_info _interlockedbittestandreset _interlockedbittestandreset64 "
    "_interlockedbittestandreset64_acq _interlockedbittestandreset64_nf _interlockedbittestandreset64_rel "
    "_interlockedbittestandreset_acq _interlockedbittestandreset_nf _interlockedbittestandreset_rel "
    "_interlockedbittestandset _interlockedbittestandset64 _interlockedbittestandset64_acq "
    "_interlockedbittestandset64_nf _interlockedbittestandset64_rel _interlockedbittestandset_acq "
    "_interlockedbittestandset_nf _interlockedbittestandset_rel _lrotl _lrotr _rotl _rotl16 _rotl64 _rotl8 _rotr "
    "_rotr16 _rotr64 _rotr8 _setjmpex",
    "_m_prefetch _m_prefetchw _mul128 _umul128 _xgetbv _xsetbv",
});

// The beginnings of the names of x86's intrinsics, some of them builtins, and of
// the functions of OpenMP's runtime, which LLVM knows by name.
constexpr std::string_view kIntrinsics = "_mm_";
constexpr std::string_view kOpenMP = "omp_";

// What the optimizer knows by its symbol and nothing above has: POSIX, BSD, GNU,
// newlib, Apple and AltiVec (TargetLibraryInfo.td).
constexpr auto kKnown = std::to_array<std::string_view>({
    "access chmod chown closedir ctermid execl execle execlp execv execvP execve execvp execvpe fdopen ffs ffsl "
    "ffsll fgetc_unlocked fgets_unlocked fileno fiprintf flockfile fls flsl flsll fopen64 fork fputc_unlocked "
    "fputs_unlocked fread_unlocked fseeko fseeko64 fstat fstat64 fstatvfs fstatvfs64 ftello ftello64 ftrylockfile "
    "funlockfile fwrite_unlocked getc_unlocked getchar_unlocked getitimer getlogin_r getpwnam gettimeofday htonl "
    "htons iprintf isascii lchown lstat lstat64 memrchr memset_pattern16 memset_pattern4 memset_pattern8 mkdir "
    "ntohl ntohs open open64 opendir pclose popen posix_memalign pread putc_unlocked putchar_unlocked pvalloc "
    "pwrite read readlink reallocarray reallocf realpath rmdir setitimer siprintf stat stat64 statvfs statvfs64 "
    "strnlen strtok_r times tmpfile64 toascii uname unlink unsetenv utime utimes valloc vec_calloc vec_free "
    "vec_malloc vec_realloc write _IO_getc _IO_putc",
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

bool begins_with_any(std::string_view name, std::span<const std::string_view> beginnings) {
    return std::ranges::any_of(beginnings, [name](std::string_view beginning) { return name.starts_with(beginning); });
}

bool take_prefix(std::string_view& text, std::string_view prefix) {
    if (!text.starts_with(prefix)) {
        return false;
    }
    text.remove_prefix(prefix.size());
    return true;
}

// Whether `name` is the symbol of one of the allocation and deallocation
// functions the library defines and a new-expression or a delete-expression
// calls ([new.delete]), one of LLVM's that take a hint, or `std::terminate`.
// Another overload the program declares has another symbol. Microsoft's symbols
// are told by the operator and the global scope alone.
bool operator_of_the_library(std::string_view name) {
    if (name == "_ZSt9terminatev") {
        return true;
    }
    static constexpr auto kMicrosoft = std::to_array<std::string_view>({"??2@Y", "??3@Y", "??_U@Y", "??_V@Y"});
    if (begins_with_any(name, kMicrosoft)) {
        return true;
    }
    const auto take_size = [&name] {
        return take_prefix(name, "m") || take_prefix(name, "j") || take_prefix(name, "y");
    };
    const bool allocates = take_prefix(name, "_Znw") || take_prefix(name, "_Zna");
    if (allocates) {
        if (!take_size()) {
            return false;
        }
    } else {
        if ((!take_prefix(name, "_Zdl") && !take_prefix(name, "_Zda")) || !take_prefix(name, "Pv")) {
            return false;
        }
        take_size();
    }
    take_prefix(name, "St11align_val_t");
    take_prefix(name, "RKSt9nothrow_t");
    if (allocates) {
        take_prefix(name, "12__hot_cold_t");
    }
    return name.empty();
}

bool called(std::string_view name) {
    // The `_Float128` form of a function of <math.h>.
    constexpr std::string_view kQuad = "f128";
    return any_listed(kCalled, name) || begins_with_any(name, kCalledFamilies) || operator_of_the_library(name) ||
           (name.ends_with(kQuad) && any_listed(kFloating, name.substr(0, name.size() - kQuad.size())));
}

// Whether `name` has a form C++ reserves to the implementation for any use
// ([lex.name]) or LLVM keeps for its intrinsics. A name with a double underscore
// inside, as those of the Java native interface have, is reserved as well, and
// no compiler takes one for its own.
bool reserved_form(std::string_view name) {
    return name.starts_with("__") || (name.size() > 1 && name[0] == '_' && name[1] >= 'A' && name[1] <= 'Z') ||
           name.starts_with("llvm.");
}

// Whom the lists above have `name` as.
SymbolOwner listed_owner(std::string_view name) {
    take_prefix(name, "#"); // how Windows on Arm names the native form of a function
    if (c_library_name(name)) {
        return SymbolOwner::CLibrary;
    }
    if (called(name)) {
        return SymbolOwner::Compiler;
    }
    const bool known = any_listed(kKnown, name) || library_builtin(name) || name.starts_with(kOpenMP);
    return known ? SymbolOwner::Library : SymbolOwner::Program;
}

// Whom a name in none of the lists belongs to, by its form.
SymbolOwner formed_owner(std::string_view name, SymbolOrigin origin) {
    if (name.starts_with("_Z") || name.starts_with('?')) {
        return origin == SymbolOrigin::Mangled ? SymbolOwner::Program : SymbolOwner::Mangled;
    }
    take_prefix(name, "#");
    return reserved_form(name) ? SymbolOwner::Implementation : SymbolOwner::Program;
}

// What a target puts before every name of C: Mach-O and 32-bit Windows an
// underscore, any other nothing.
std::string_view symbol_prefix(std::string_view triple) {
    const auto names = [triple](std::string_view word) {
        return triple.find(word) != std::string_view::npos;
    };
    const bool mach = names("-apple-") || names("darwin") || names("macho");
    const bool x86 = triple.size() > 4 && triple[0] == 'i' && triple.substr(2, 2) == "86";
    const bool windows = names("windows") || names("win32") || names("mingw") || names("cygwin");
    return mach || (x86 && windows) ? "_" : "";
}

} // namespace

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

bool library_builtin(std::string_view name) {
    return c_library_name(name) || any_listed(kBuiltins, name) || name.starts_with(kIntrinsics) ||
           name.starts_with(kCalledFamilies.front());
}

bool library_operator_symbol(std::string_view symbol) {
    // A native input need not have an interface giving its target.
    // Recognize the unprefixed form, the Mach-O / x86 C prefix and
    // Windows on Arm's native prefix, as in listed_owner.
    return operator_of_the_library(symbol) ||
           ((symbol.starts_with('_') || symbol.starts_with('#')) && operator_of_the_library(symbol.substr(1)));
}

bool new_handler_setter(std::string_view symbol) {
    // Account for import pointers, target prefixes and ELF symbol versions.
    take_prefix(symbol, "__imp_");
    take_prefix(symbol, "#");
    if (symbol.starts_with("?set_new_handler@std@@")) {
        return true;
    }
    if (symbol.starts_with("__Z")) {
        symbol.remove_prefix(1);
    }
    return symbol.substr(0, symbol.find('@')) == "_ZSt15set_new_handlerPFvvE";
}

OwnedSymbol symbol_owner(std::string_view symbol, std::string_view triple, SymbolOrigin origin) {
    take_prefix(symbol, "\1"); // the mark of a symbol the target shall not prefix
    std::string_view name = symbol;
    take_prefix(name, symbol_prefix(triple));
    SymbolOwner owner = listed_owner(name);
    if (owner == SymbolOwner::Program) {
        owner = formed_owner(name, origin);
    }
    // LLVM compares a label with its names as it is written, and has no regard
    // for the prefix the target gives others.
    if (owner == SymbolOwner::Program && origin == SymbolOrigin::Labelled) {
        name = symbol;
        owner = listed_owner(name);
        if (owner == SymbolOwner::Program && name.starts_with("__")) {
            owner = SymbolOwner::Implementation;
        }
    }
    return {owner, std::string(name)};
}

std::string describe(const OwnedSymbol& owned) {
    switch (owned.owner) {
        case SymbolOwner::Program:
            break;
        case SymbolOwner::CLibrary:
            return "C++ reserves the symbol '" + owned.name +
                   "' to the C library ([extern.names]) and the compiler takes what has it for the library's";
        case SymbolOwner::Compiler:
            return "the compiler itself calls what has the symbol '" + owned.name + "', as the library's or its own";
        case SymbolOwner::Library:
            return "the compiler takes a function with the symbol '" + owned.name + "' for the library's";
        case SymbolOwner::Implementation:
            return "C++ reserves the symbol '" + owned.name +
                   "' to the implementation ([lex.name]) and the compiler may call what has it as its own";
        case SymbolOwner::Mangled:
            return "C++ gives the symbol '" + owned.name + "' to another declaration, whose uses then reach this one";
    }
    return "nobody but the program has the symbol '" + owned.name + "'";
}

} // namespace cppl::clangbridge
