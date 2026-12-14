# Sourced by the formal entry points before changing directory. $root is the
# checkout root. Legacy COQC/COQDEP overrides remain explicit, never a fallback
# to the system Coq 8.x installation.
. "$root/tools/formal/rocq-versions.sh"
rocq_resolve() {
    rocq_path=$(command -v "$1") || { echo "Missing Rocq tool: $1" >&2; return 1; }
    case "$rocq_path" in /*) ;; *) rocq_path="$PWD/$rocq_path" ;; esac
    printf '%s\n' "$rocq_path"
}
rocq_check_version() {
    # Match the complete version token, not a prefix such as 9.3.01 or 9.3.0+dev.
    if ! printf '%s\n' "$1" | awk -v expected="$CPPL_ROCQ_VERSION" '
        /Rocq/ { for (i=1; i<NF; i++) if ($i=="version" && $(i+1)==expected) ok=1 }
        END { exit !ok }'; then
        printf 'Expected Rocq %s, got:\n%s\n' "$CPPL_ROCQ_VERSION" "$1" >&2
        return 1
    fi
}
ROCQ=$(rocq_resolve "${ROCQ:-rocq}") || {
    echo 'Install the pinned Rocq toolchain (docs/CI.md), or use COQ_DOCKER=1.' >&2
    return 1
}
rocq_version=$("$ROCQ" -v) || return 1
rocq_check_version "$rocq_version" || return 1
COQC=$(rocq_resolve "${COQC:-$root/tools/formal/rocq-compile.sh}") || return 1
COQDEP=$(rocq_resolve "${COQDEP:-$root/tools/formal/rocq-dep.sh}") || return 1
if [ "$COQC" != "$root/tools/formal/rocq-compile.sh" ]; then
    rocq_compiler_version=$("$COQC" --version) || return 1
    rocq_check_version "$rocq_compiler_version" || return 1
fi
export ROCQ COQC COQDEP
