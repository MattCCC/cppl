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
    slowest|timing|cache)
        name=''
        limit=10
        report=$build/coq-timing.tsv
        if [[ $mode == timing ]]; then
            name=${1:-}
            [[ $name =~ ^[A-Za-z][A-Za-z0-9_]*$ ]] || exit 2
            shift
        fi
        while (($#)); do
            case $1 in
                --limit)
                    [[ $mode != cache && ${2:-} =~ ^[1-9][0-9]{0,4}$ ]] || exit 2
                    limit=$2
                    shift ;;
                --commands)
                    [[ $mode != cache ]] || exit 2
                    report=${CPPL_COQ_PROFILE_DIR:-build/formal-profile}/coq-command-timing.tsv ;;
                *) exit 2 ;;
            esac
            shift
        done
        [[ -r $report ]] || { echo "Missing scheduler report: $report" >&2; exit 1; }
        echo "Recorded run: $report"
        awk -v mode="$mode" -v name="$name" -v limit="$limit" -f scripts/rocq-timing.awk "$report" ;;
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
    *) echo 'Expected module, theorem, proof, deps, users, impact, changed, slowest, timing or cache' >&2; exit 2 ;;
esac
