#!/usr/bin/env bash
# Called by cppl-context from the repository root.
set -euo pipefail
mode=$1
shift
src=formal/rocq
build=${CPPL_COQ_BUILD_DIR:-build/formal}
scanner=scripts/rocq-declarations.awk
module_file() {
    [[ $1 =~ ^[A-Za-z][A-Za-z0-9_]*$ && -f $src/$1.v ]] || {
        echo "Unknown Rocq module: $1" >&2
        exit 2
    }
}
case $mode in
    deps|users|impact)
        [[ $# == 1 ]] || exit 2
        module_file "$1"
        awk -v target="$1" -v view="$mode" -v build="$build" \
            -f scripts/rocq-dependencies.awk "$src"/*.v ;;
    module)
        [[ $# == 1 ]] || exit 2
        module_file "$1"
        awk -v mode=module -f "$scanner" "$src/$1.v" ;;
    theorem|proof)
        [[ $# == 1 && $1 =~ ^([A-Za-z][A-Za-z0-9_]*\.)?[A-Za-z_][A-Za-z0-9_\']*$ ]] || exit 2
        target=${1##*.}
        if [[ $1 == *.* ]]; then
            module=${1%%.*}
            module_file "$module"
            files=("$src/$module.v")
        else
            files=()
            while read -r path; do files+=("$path"); done < <(grep -Fl -- "$target" "$src"/*.v)
            ((${#files[@]})) || { echo "Unknown declaration: $target" >&2; exit 1; }
        fi
        awk -v mode="$mode" -v target="$target" -f "$scanner" "${files[@]}" ;;
    changed)
        { git diff --name-only --no-renames HEAD -- "$src/*.v"
          git ls-files --others --exclude-standard -- "$src/*.v"
        } | sort -u ;;
    *) echo 'Expected module, theorem, proof, deps, users, impact or changed' >&2; exit 2 ;;
esac
