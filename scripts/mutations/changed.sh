# The entries a change may have touched, for `test-mutations.sh --changed-since`.
# Sourced by that script, which has read the tables into $mutations.
#
# An entry is selected when, since the commit given,
#   - the file it mutates changed,
#   - its own line in a table changed or is new (any change of multiline.sh
#     selects every entry of several lines), or
#   - a test it names changed: its script, its source, a scenario, or a
#     fixture or helper a test script names.
# Uncommitted and untracked files count as changed.
#
# This is a selection for the work between two whole runs, not a replacement
# of one: a change of one file can leave a check of another file untested
# without touching that file, its entry or its tests, and only a whole run
# sees that (docs/MUTATION_TESTING.md 7).
# shellcheck shell=bash

# The paths that differ from the commit $1, one a line.
changed_paths() {
    {
        git diff --name-only "$1" --
        git ls-files --others --exclude-standard
    } | LC_ALL=C sort -u
}

# The tests whose registration in tests/CMakeLists.txt names the path $1,
# given from the tests directory.
registered_tests() {
    awk -v path="$1" '
        match($0, /(add_test\(NAME |cppl_add_[a-z_]+\()[A-Za-z0-9_]+/) {
            name = substr($0, RSTART, RLENGTH)
            sub(/.*[( ]/, "", name)
        }
        index($0, path) && name != "" { print name }' tests/CMakeLists.txt
}

# The tests the changed paths on stdin belong to, one a line.
changed_tests() {
    local path relative script
    while IFS= read -r path; do
        case "$path" in
            tests/fixtures/scenarios/*/*.cpp)
                relative=${path#tests/fixtures/scenarios/}
                relative=${relative%.cpp}
                printf 'scenario_%s\n' "${relative//\//_}"
                ;;
            tests/fixtures/* | tests/support/*)
                registered_tests "${path#tests/}"
                while IFS= read -r script; do
                    registered_tests "${script#tests/}"
                done < <(grep -rlF --include='*.sh' -- "${path##*/}" tests 2> /dev/null || true)
                ;;
            tests/*)
                registered_tests "${path#tests/}"
                ;;
        esac
    done | LC_ALL=C sort -u
}

# The names of the entries the change since the commit $1 may have touched.
changed_entries() {
    local since="$1" paths tests path name
    paths=$(changed_paths "$since")
    tests=$(changed_tests <<< "$paths")
    {
        # Entries of a changed file.
        awk -F'\t' 'NR == FNR { changed[$0] = 1; next } $2 in changed { print $1 }' \
            <(printf '%s\n' "$paths") <(printf '%s\n' "$mutations")
        for name in "${multiline_names[@]}"; do
            if grep -qxF -- "$(multiline_file "$name")" <<< "$paths"; then printf '%s\n' "$name"; fi
        done
        # Entries whose line changed or is new.
        while IFS= read -r path; do
            case "$path" in
                scripts/mutations/multiline.sh)
                    printf '%s\n' "${multiline_names[@]}"
                    ;;
                scripts/mutations/native/*.tsv | scripts/mutations/replay/*.tsv)
                    [ -f "$path" ] || continue
                    LC_ALL=C comm -13 <(git show "$since:$path" 2> /dev/null | LC_ALL=C sort) <(LC_ALL=C sort "$path") |
                        cut -f1
                    ;;
            esac
        done <<< "$paths"
        # Entries that name a changed test.
        if [ -n "$tests" ]; then
            awk -F'\t' '
                NR == FNR { test[++count] = $0; next }
                {
                    for (i = 1; i <= count; ++i) {
                        if (test[i] ~ $5) { print $1; break }
                    }
                }' <(printf '%s\n' "$tests") <(printf '%s\n' "$mutations")
            for name in "${multiline_names[@]}"; do
                if grep -qE -- "$(multiline_tests "$name")" <<< "$tests"; then printf '%s\n' "$name"; fi
            done
        fi
    } | LC_ALL=C sort -u
}
