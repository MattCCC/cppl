#!/usr/bin/env bash
# TRUST.md TCB-REPRO-001; docs/INSTALL.md
#
# A user installs C++L and uses it without the repository.
#
# The build is installed to a fresh prefix, the prefix is moved somewhere else,
# and from there, in an environment that holds nothing but a minimal PATH and
# its own home and temporary directories, the installed tools, which name no
# file of the source or build tree, must:
#
#   - print the release record, with one Clang release for analysis and code;
#   - compile ordinary C++ and verified C++L into programs that run;
#   - refuse a false Law, with the kernel's reason, and produce no program;
#   - format a file with the canonical C++L style, which the formatter carries
#     rather than reading from the source tree;
#   - serve an editor: initialize, publish the same refusal for an open
#     document, shut down and exit cleanly, over standard input and output.
#
# Package the same build twice, checking the bytes, SHA-256 record and
# correspondence with the relocated install.
set -euo pipefail
export LC_ALL=C

CMAKE="$1"
CPACK="$2"
BUILD="$3"
SOURCE="$4"
WORK="$5"
KIND="$6"

fail() {
    echo "$1" >&2
    exit 1
}
case "$KIND" in
    plain | instrumented) ;;
    *) fail "unknown build kind '$KIND'" ;;
esac

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/installed-package.XXXXXX")
mkdir -p "$run/home" "$run/tmp" "$run/project"

# Installed, then moved: nothing may depend on where it was installed.
"$CMAKE" --install "$BUILD" --prefix "$run/staged" --strip > "$run/install.log"
mv "$run/staged" "$run/prefix"
prefix="$run/prefix"
tools=(cppl cppl-lsp cppl-format cppl-recheck)
case "$(uname -s)" in
    MINGW* | MSYS* | CYGWIN*) ;; # the developer tools are POSIX only
    *) tools+=(cppl-dev cppl-mcp) ;;
esac
for tool in "${tools[@]}"; do
    [ -x "$prefix/bin/$tool" ] || fail "the install holds no executable '$tool'"
done
[ -f "$prefix/share/doc/cppl/INSTALL.md" ] || fail "the install holds no installation guide"
[ -f "$prefix/share/cppl/cmake/CpplVerification.cmake" ] || fail "the incremental verification module is missing"

for name in LICENSE.md NOTICE.md; do
    cmp "$SOURCE/$name" "$prefix/share/doc/cppl/$name" || fail "missing or altered $name"
done
for name in NOTICE.md LEAN-NOTICES.md third_party/Apache-2.0.txt third_party/CeCILL-B.txt third_party/LGPL-2.1.txt; do
    cmp "$SOURCE/stdlib/include/cppl/math/$name" "$prefix/include/cppl/math/$name" || fail "missing math notice $name"
done
[ -f "$prefix/share/cppl/vir/sdk/c/cppl_vir.h" ] || fail "missing VIR C API"
[ -f "$prefix/share/cppl/vir/schema/module.json" ] || fail "missing VIR module schema"

# Nothing installed names the tree it was built from, so nothing installed can
# read a file of it: a style, a header, a model, a script. A sanitizer writes
# the path of every instrumented file into the binary, which stripping keeps,
# so an instrumented build names its tree by construction. It is never a
# release artifact; every uninstrumented profile runs this check.
if [ "$KIND" = plain ]; then
    for tool in "${tools[@]}"; do
        for tree in "$SOURCE" "$BUILD"; do
            if grep -aFq "$tree" "$prefix/bin/$tool"; then
                fail "the installed $tool names '$tree', the tree it was built in"
            fi
        done
    done
else
    echo "the build is instrumented, so whether its tools name their tree is checked by uninstrumented profiles only"
fi

# A clean environment: no LLVM on PATH, no library path, no compiler flags.
clean() {
    (cd "$run/project" && env -i HOME="$run/home" TMPDIR="$run/tmp" PATH=/usr/bin:/bin LC_ALL=C "$@")
}

# The release record.
clean "$prefix/bin/cppl" --cppl-version > "$run/version" 2> "$run/version.err" ||
    fail "the installed cppl cannot print its release record: $(cat "$run/version.err")"
[ ! -s "$run/version.err" ] || fail "the installed cppl warned about its toolchain: $(cat "$run/version.err")"
analysis=$(sed -n 's/^Clang: *//p' "$run/version")
driver=$(sed -n 's/^Clang driver: *//p' "$run/version")
[ -n "$analysis" ] && [ "$analysis" = "$driver" ] ||
    fail "the installed cppl pairs libclang '$analysis' with the driver '$driver'"
grep -Eq '^Target: +[^ ]+-[^ ]+$' "$run/version" || fail "the installed cppl names no target"

# Ordinary C++.
cat > "$run/project/hello.cpp" << 'EOF'
#include <iostream>

int main() {
    std::cout << "hello\n";
    return 0;
}
EOF
clean "$prefix/bin/cppl" -std=c++20 hello.cpp -o hello || fail "the installed cppl did not compile ordinary C++"
[ "$(clean ./hello)" = hello ] || fail "the ordinary program the installed cppl compiled does not run as written"

# Machine arithmetic headers travel with the installed compiler.
cat > "$run/project/policies.cpp" << 'EOF'
#include <cppl/checked.hpp>
#include <cppl/saturating.hpp>
#include <cppl/wrapping.hpp>

verified unsigned clamp_sum(unsigned a, unsigned b)
    ensures (result >= a)
{
    return cppl::Saturating<unsigned>::add(a, b);
}

int main() {
    unsigned residue = 0;
    using Check = cppl::Checked<unsigned>;
    return Check::add(~0u, 1u, residue) && residue == cppl::Wrapping<unsigned>::add(~0u, 1u) &&
           Check::sub(0u, 1u, residue) && residue == ~0u && Check::mul(~0u, 2u, residue) &&
           clamp_sum(~0u, 1u) == ~0u ? 0 : 1;
}
EOF
clean "$prefix/bin/cppl" -std=c++20 "-I$prefix/include" policies.cpp -o policies --cppl-emit-evidence=policies.evidence ||
    fail "the installed arithmetic headers did not verify"
clean "$prefix/bin/cppl-recheck" policies.evidence || fail "the installed arithmetic evidence failed replay"
clean ./policies || fail "the installed arithmetic headers computed the wrong result"

# The standard property Laws travel with it too, and their evidence replays.
cat > "$run/project/properties.cpp" << 'EOF'
#include <cppl/laws.hpp>

pure int max_of(int a, int b) {
    return a < b ? b : a;
}

CPPL_LAW_COMMUTATIVE(max_commutes, int, max_of);
CPPL_LAW_ASSOCIATIVE(max_associates, int, max_of);

int main() {
    return max_of(2, 1) == 2 ? 0 : 1;
}
EOF
clean "$prefix/bin/cppl" -std=c++20 "-I$prefix/include" properties.cpp -o properties \
    --cppl-emit-evidence=properties.evidence || fail "the installed property Laws did not verify"
clean "$prefix/bin/cppl-recheck" properties.evidence || fail "the installed property Law evidence failed replay"
clean ./properties || fail "the program declaring the installed property Laws does not run as written"

# Verified C++L.
cat > "$run/project/verified.cpp" << 'EOF'
#include <iostream>

pure unsigned twice(unsigned x) {
    return x + x;
}

law twice_is_a_sum(unsigned x)
    proves (twice(x) == x + x);

type Small = unsigned where (self < 10u);

verified Small clamp(unsigned x)
    ensures (result < 10u)
{
    if (x < 10u) {
        return x;
    }
    return 9u;
}

int main() {
    std::cout << twice(21u) << ' ' << clamp(3u) << ' ' << clamp(40u) << '\n';
    return 0;
}
EOF
clean "$prefix/bin/cppl" -std=c++20 verified.cpp -o verified --cppl-trust-report > "$run/report" ||
    fail "the installed cppl did not verify a correct C++L program"
grep -Eq '^Laws proven: +1$' "$run/report" || fail "the installed cppl did not prove the Law"
grep -Eq '^Function contracts proven: +1$' "$run/report" || fail "the installed cppl did not prove the contract"
grep -Eq '^Unresolved obligations: +0$' "$run/report" || fail "the installed cppl left an obligation unresolved"
[ "$(clean ./verified)" = '42 3 9' ] || fail "the verified program does not run as written"

# Its proofs are checked again by the installed rechecker, with the kernel alone.
clean "$prefix/bin/cppl" -std=c++20 -c verified.cpp -o verified.o --cppl-emit-evidence=verified.evidence ||
    fail "the installed cppl did not write the proof evidence of a correct C++L program"
clean "$prefix/bin/cppl-recheck" verified.evidence > "$run/recheck" 2>&1 ||
    fail "the installed cppl-recheck did not accept the evidence: $(cat "$run/recheck")"
grep -Eq ' 0 rejected of [1-9][0-9]* obligations' "$run/recheck" ||
    fail "the installed cppl-recheck checked nothing: $(cat "$run/recheck")"

# A false Law is refused, with the kernel's reason, and no program is written.
cat > "$run/project/false_law.cpp" << 'EOF'
pure unsigned add_one(unsigned x) {
    return x + 1u;
}

law add_one_changes_nothing(unsigned x)
    proves (add_one(x) == x);

int main() {
    return 0;
}
EOF
if clean "$prefix/bin/cppl" false_law.cpp -o false_law 2> "$run/false.err"; then
    fail "the installed cppl accepted a false Law"
fi
grep -q "law 'add_one_changes_nothing' is not proven" "$run/false.err" ||
    fail "the installed cppl refused the false Law without saying why: $(cat "$run/false.err")"
grep -q 'status UNRESOLVED' "$run/false.err" || fail "the refusal does not report the obligation UNRESOLVED"
[ ! -e "$run/project/false_law" ] || fail "the installed cppl wrote a program for a false Law"

# Formatting, in the canonical style the formatter carries.
printf 'verified int f(int x) ensures (result >= 0) {\n    return x < 0 ? 0 : x;\n}\n' > "$run/project/format.cpp"
if clean "$prefix/bin/cppl-format" --check format.cpp 2> /dev/null; then
    fail "the installed cppl-format accepted a clause on its declaration's line"
fi
clean "$prefix/bin/cppl-format" -i format.cpp || fail "the installed cppl-format could not format a file"
clean "$prefix/bin/cppl-format" --check format.cpp || fail "the installed cppl-format does not accept its own output"
expected_format=$'verified int f(int x)\n    ensures (result >= 0)\n{\n    return x < 0 ? 0 : x;\n}'
[ "$(cat "$run/project/format.cpp")" = "$expected_format" ] ||
    fail "the installed cppl-format wrote $(cat "$run/project/format.cpp")"

# The language server, over standard input and output.
coproc LSP { clean "$prefix/bin/cppl-lsp" 2> "$run/lsp.err"; }
lsp_in=${LSP[1]}
lsp_out=${LSP[0]}

send() {
    printf 'Content-Length: %d\r\n\r\n%s' "${#1}" "$1" >&"$lsp_in"
}

# Reads one message into MESSAGE, giving up after a minute.
receive() {
    local line length=""
    while IFS= read -r -t 60 line <&"$lsp_out"; do
        line=${line%$'\r'}
        if [ -z "$line" ]; then
            break
        fi
        case "$line" in
            Content-Length:*) length=${line#Content-Length: } ;;
        esac
    done
    [ -n "$length" ] || return 1
    IFS= read -r -N "$length" -t 60 MESSAGE <&"$lsp_out" || return 1
    printf '%s\n' "$MESSAGE" >> "$run/lsp.messages"
}

# Reads until a message matches the extended regular expression.
await() {
    local pattern="$1" what="$2"
    while receive; do
        if grep -Eq "$pattern" <<< "$MESSAGE"; then
            return 0
        fi
    done
    fail "the installed cppl-lsp never sent $what; it sent $(cat "$run/lsp.messages" 2> /dev/null) and said $(cat "$run/lsp.err")"
}

root="file://$run/project"
send '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":null,"rootUri":"'"$root"'","capabilities":{}}}'
await '"id": ?1[,}].*"capabilities"|"capabilities".*"id": ?1[,}]' 'its capabilities'
grep -q '"textDocumentSync"' <<< "$MESSAGE" || fail "the installed cppl-lsp offers no document sync"
send '{"jsonrpc":"2.0","method":"initialized","params":{}}'

text=$(sed 's/\\/\\\\/g; s/"/\\"/g' "$run/project/false_law.cpp" | awk '{ printf "%s\\n", $0 }')
send '{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"'"$root"'/false_law.cpp","languageId":"cpp","version":1,"text":"'"$text"'"}}}'
await 'publishDiagnostics.*add_one_changes_nothing.*is not proven' 'the kernel refusal for the open document'

send '{"jsonrpc":"2.0","id":2,"method":"shutdown"}'
await '"id": ?2[,}]' 'a response to shutdown'
send '{"jsonrpc":"2.0","method":"exit"}'
exec {lsp_in}>&-
lsp_status=0
wait "$LSP_PID" || lsp_status=$?
[ "$lsp_status" -eq 0 ] || fail "the installed cppl-lsp exited with status $lsp_status after shutdown and exit"

# The release archive: its checksum, and what it holds.
SOURCE_DATE_EPOCH=1234567890 TZ=UTC0 "$CPACK" --config "$BUILD/CPackConfig.cmake" -B "$run/package" > "$run/cpack.log" ||
    fail "CPack could not write the release archive: $(cat "$run/cpack.log")"
archives=("$run/package"/cppl-*.tar.gz)
[ "${#archives[@]}" -eq 1 ] && [ -f "${archives[0]}" ] || fail "CPack did not write exactly one archive"
archive=${archives[0]}
[ -f "$archive.sha256" ] || fail "the archive has no SHA-256 beside it"
recorded=$(awk '{ print $1 }' "$archive.sha256")
actual=$("$CMAKE" -E sha256sum "$archive" | awk '{ print $1 }')
[ "$recorded" = "$actual" ] || fail "the archive's recorded SHA-256 is $recorded, and it has $actual"
grep -Fq "$(basename "$archive")" "$archive.sha256" || fail "the checksum file does not name the archive"

# Two distinct input epochs make a missing timestamp policy observable even
# when both packaging runs finish within a second. Vary the staging path too.
SOURCE_DATE_EPOCH=1700000000 TZ=EST5 "$CPACK" --config "$BUILD/CPackConfig.cmake" -B "$run/second" > "$run/second.log" ||
    fail "CPack could not repeat the release archive: $(cat "$run/second.log")"
second="$run/second/$(basename "$archive")"
cmp -s "$archive" "$second" || fail "packaging the same installation changed the archive bytes"
cmp -s "$archive.sha256" "$second.sha256" || fail "packaging the same installation changed the checksum record"

mkdir "$run/unpacked"
(cd "$run/unpacked" && "$CMAKE" -E tar xzf "$archive")
unpacked=("$run/unpacked"/*)
[ "${#unpacked[@]}" -eq 1 ] || fail "the archive does not hold one top-level directory"
(cd "$prefix" && find . -type f | sort) > "$run/installed.files"
(cd "${unpacked[0]}" && find . -type f | sort) > "$run/archived.files"
cmp -s "$run/installed.files" "$run/archived.files" || {
    diff "$run/installed.files" "$run/archived.files" >&2 || true
    fail "the archive and the install hold different files"
}
clean "${unpacked[0]}/bin/cppl" --cppl-version > "$run/archived.version" ||
    fail "the cppl in the archive cannot print its release record"
cmp -s "$run/version" "$run/archived.version" || fail "the archive's cppl and the installed one print different records"

echo 'installed and archived C++L compile, verify, refuse, format and serve an editor from a clean environment'
