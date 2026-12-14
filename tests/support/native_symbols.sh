# What the native toolchain of this host makes of fixtures/link_binding/, for
# the tests of contract evidence bound to its implementation (SPEC.md BIND-001
# to BIND-008). Sourced, not run.
#
#   native_host                 elf, apple or windows: the object format and
#                               toolchain the host's default target uses
#   native_symbol <function>    the symbol Clang gives a function of
#                               fixtures/link_binding/ there
#   format_symbol <format> <function>
#                               the symbol Clang gives it for a target of that
#                               format, elf, apple or windows: the Itanium name
#                               on ELF, with Mach-O's `_` before it on Apple,
#                               and the Microsoft name on Windows
#   native_pattern <text>       <text> as an extended regular expression
#                               matching itself, for a symbol in a pattern

case "$(uname -s)" in
    Darwin) native_host=apple ;;
    MINGW* | MSYS* | CYGWIN*) native_host=windows ;;
    *) native_host=elf ;;
esac

native_symbol() {
    format_symbol "$native_host" "$1"
}

format_symbol() {
    local format="$1" parameters
    shift
    case "$1" in
        bounded_add | bounded_sub | capped_sum) parameters=2 ;;
        halve | capped | relay | relayed_half | fallback) parameters=1 ;;
        fallback_calls)
            # unsigned fallback_calls: a global variable, whose name only
            # Windows mangles, and Mach-O prefixes as it does every name.
            case "$format" in
                windows) printf '?fallback_calls@@3IA\n' ;;
                apple) printf '_fallback_calls\n' ;;
                *) printf 'fallback_calls\n' ;;
            esac
            return
            ;;
        *)
            echo "format_symbol: no symbol is known for '$1'" >&2
            return 1
            ;;
    esac
    if [ "$format" = windows ]; then
        # unsigned f(unsigned[, unsigned]): a global __cdecl function whose
        # result and parameters are each `I`.
        if [ "$parameters" = 2 ]; then
            printf '?%s@@YAIII@Z\n' "$1"
        else
            printf '?%s@@YAII@Z\n' "$1"
        fi
        return
    fi
    local itanium
    if [ "$parameters" = 2 ]; then
        itanium="_Z${#1}${1}jj"
    else
        itanium="_Z${#1}${1}j"
    fi
    if [ "$format" = apple ]; then
        itanium="_$itanium"
    fi
    printf '%s\n' "$itanium"
}

native_pattern() {
    printf '%s\n' "$1" | sed 's/[][\.*^$?+(){}|/]/\\&/g'
}
