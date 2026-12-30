#!/usr/bin/env bash
# Disables one soundness check at a time in a disposable source copy, and
# reports whether the suite noticed.
#
# A test suite that passes says nothing on its own: it may be checking that the
# kernel accepts what it should, while never checking that it rejects what it
# must. Breaking a check on purpose is how that is measured. If a mutation
# survives, some rule of the proof system is going untested (AGENTS.md 24).
#
# No mutation touches the checkout. Each one is applied to a copy, built, tested
# and thrown away. Build failures and timeouts are errors, not kills: only a
# genuine test failure counts as catching a mutation.
#
# Usage: scripts/test-mutations.sh [--only <name>]... [--shard <k>/<n>] [--changed-since <commit>]
#                                   [--jobs <n>] [--list] [--reuse <run directory>] [--check-anchors]
#                                   [--coq-replay | --proof-system]
# --proof-system selects all native kernel mutations (including multiline
# replacements) and requires each one to be caught, without exemptions.
#
# --only selects entries; the control run before them then runs only the tests
# they name, rather than the whole suite.
# --shard k/n selects every n-th entry from the k-th on, as --only would: n runs,
# each in a run directory of its own, cover every entry between them and can
# run side by side.
# --changed-since <commit> selects, as --only would, the entries the change since
# that commit may have touched: those of a changed file, those whose own line
# changed and those that name a changed test (scripts/mutations/changed.sh).
# With --list it prints them. It is for the work between two whole runs.
# --coq-replay selects the optional extracted checker instead of the native
# compiler. The ordinary anchor check covers both without requiring Coq.
#
# --check-anchors only checks that every selected entry has its five fields and
# that its anchor occurs exactly once in its file, and builds nothing. CTest runs
# it (ci_mutation_anchors), so an anchor that stops matching fails the ordinary
# suite, not only the next mutation run.
#
# --reuse builds in the copy an earlier run left, brought up to date with the
# checkout, rather than in a new one: the build is incremental, and no second
# copy is written. A file the copy holds that the checkout no longer does is
# refused, since the copy would then not be the checkout.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
root=$(pwd)

# Each mutation is: name | file | before | after | ctest regex
#
# 'before' is an exact source string, matched once. Anything a mutation cannot
# find is reported before any building starts, because an anchor that no longer
# matches means that check is silently untested.
#
# A tab separates the fields, so the source strings may contain anything else.
#
# The entries are kept beside this script, one table for each file they mutate:
# scripts/mutations/native/<file>.tsv holds every entry of <file>, and
# scripts/mutations/replay/<file>.tsv those of --coq-replay. An entry is found
# by `bash scripts/cppl-context mutations <name or file>` and added by one
# line in the table of its file; nothing else lists it.
#
# The entries of the tables under scripts/mutations/$1, in the order of their
# paths. A table that holds an entry of another file is refused: where an
# entry stands is the only record of which file it belongs to.
table() {
    local directory="scripts/mutations/$1" path misplaced
    local tables=()
    while IFS= read -r path; do
        tables+=("$path")
    done < <(find "$directory" -type f -name '*.tsv' | LC_ALL=C sort)
    if [ ${#tables[@]} -eq 0 ]; then
        echo "no mutation tables under $directory" >&2
        return 1
    fi
    misplaced=$(awk -F'\t' -v prefix="$directory/" '
        { file = substr(FILENAME, length(prefix) + 1); sub(/\.tsv$/, "", file) }
        $2 != file { printf " %s(%s)", $1, FILENAME }' "${tables[@]}")
    if [ -n "$misplaced" ]; then
        echo "Mutation entries stand in the table of the file they mutate:$misplaced" >&2
        return 1
    fi
    cat "${tables[@]}"
}
mutations=$(table native)

# Mutate the executable boundary. Changing a theorem's statement or proof
# until Coq refuses to build it would give a build error, not a caught mutant.
replay_mutations=$(table replay)

# The entries whose anchor or replacement spans several lines: their names and
# the four parts of each (multiline_file, multiline_tests, multiline_before,
# multiline_after).
# shellcheck source=scripts/mutations/multiline.sh
source scripts/mutations/multiline.sh

# changed_entries <commit>: the entries a change since that commit may have
# touched, for --changed-since.
# shellcheck source=scripts/mutations/changed.sh
source scripts/mutations/changed.sh

# A mutation whose removal leaves externally observable behavior
# indistinguishable: the same refusal, the same termination, no crash, and no
# proof that was not there before.
#
# This is a claim about the program, justified by naming the enforcement that
# still holds the invariant. It is never a way to record that this harness
# cannot observe a difference -- a search that stops terminating, or that
# crashes, has observably different behavior and is killed, not equivalent.
#
# Each entry names the tests that state the invariant directly, so removing
# every enforcement of it is still caught. There is no entry today
# (docs/MUTATION_TESTING.md 5).
equivalent_justification() {
    case "$1" in
        *) return 1 ;;
    esac
}

only=()
jobs=4
# A hard backstop only. The in-process transition budget is what should stop a
# search that cannot make progress, and it reports an ordinary failure when it
# does. This exists so a path nothing budgets still ends the run on CI instead
# of hanging it, and so such a path is visible as 'killed (nontermination)'
# rather than passing silently.
ctest_timeout=120
list_only=0
check_only=0
replay=OFF
proof_system=0
reuse=""
shard=""
changed_since=""
while [ $# -gt 0 ]; do
    case "$1" in
        --only) only+=("$2"); shift 2 ;;
        --jobs) jobs="$2"; shift 2 ;;
        --list) list_only=1; shift ;;
        --check-anchors) check_only=1; shift ;;
        --coq-replay) replay=ON; shift ;;
        --proof-system) proof_system=1; shift ;;
        --reuse) reuse="$2"; shift 2 ;;
        --shard) shard="$2"; shift 2 ;;
        --changed-since) changed_since="$2"; shift 2 ;;
        *) echo "unknown argument: $1" >&2; exit 2 ;;
    esac
done

if [ "$replay" = ON ]; then
    mutations="$replay_mutations"
elif [ "$check_only" -eq 1 ]; then
    mutations="$mutations
$replay_mutations"
fi

all_names() {
    printf '%s\n' "$mutations" | cut -f1
    if [ "$replay" = OFF ]; then printf '%s\n' "${multiline_names[@]}"; fi
}

if [ "$proof_system" -eq 1 ]; then
    if [ "$replay" = ON ] || [ ${#only[@]} -ne 0 ]; then
        echo "--proof-system cannot be combined with --only or --coq-replay" >&2
        exit 2
    fi
    while IFS= read -r entry; do
        [ -n "$entry" ] && only+=("$entry")
    done < <(printf '%s\n' "$mutations" | awk -F'\t' '$2 ~ /^kernel\// {print $1}')
    for entry in "${multiline_names[@]}"; do
        case "$(multiline_file "$entry")" in kernel/*) only+=("$entry") ;; esac
    done
    [ ${#only[@]} -gt 0 ] || exit 2
    if [ "$list_only" -eq 1 ]; then
        printf '%s\n' "${only[@]}"
        exit 0
    fi
fi

if [ -n "$changed_since" ]; then
    if [ ${#only[@]} -ne 0 ] || [ -n "$shard" ] || [ "$replay" = ON ]; then
        echo "--changed-since cannot be combined with --only, --shard, --proof-system or --coq-replay" >&2
        exit 2
    fi
    if ! git rev-parse --verify --quiet "$changed_since^{commit}" > /dev/null; then
        echo "--changed-since takes a commit: $changed_since" >&2
        exit 2
    fi
    while IFS= read -r entry; do
        [ -n "$entry" ] && only+=("$entry")
    done < <(changed_entries "$changed_since" | grep -Fxf <(all_names) || true)
    if [ ${#only[@]} -eq 0 ]; then
        echo "no entry is touched by the change since $changed_since" >&2
        exit 0
    fi
    if [ "$list_only" -eq 1 ]; then
        printf '%s\n' "${only[@]}"
        exit 0
    fi
fi

if [ "$list_only" -eq 1 ]; then
    all_names
    exit 0
fi

# Validated here rather than inside the command substitution that collects the
# names, where a failure would exit only the subshell and be lost.
known=$(all_names)
# A name stands for one entry. Two entries of one name would each be read as
# the first of them.
repeated=$(LC_ALL=C sort <<< "$known" | uniq -d | paste -s -d ' ' -)
if [ -n "$repeated" ]; then
    echo "Mutation names are used more than once: $repeated" >&2
    exit 1
fi
if [ -n "$shard" ]; then
    if [ ${#only[@]} -ne 0 ] || ! [[ $shard =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] ||
        [ "${BASH_REMATCH[1]}" -gt "${BASH_REMATCH[2]}" ]; then
        echo "--shard takes k/n with 1 <= k <= n, without --only or --proof-system" >&2
        exit 2
    fi
    while IFS= read -r name; do only+=("$name"); done \
        < <(awk -v k="${BASH_REMATCH[1]}" -v n="${BASH_REMATCH[2]}" 'NR % n == k % n' <<< "$known")
    if [ ${#only[@]} -eq 0 ]; then
        echo "shard $shard holds no entry" >&2
        exit 2
    fi
fi
if [ "$replay" = ON ] && [ ${#only[@]} -eq 0 ]; then
    while IFS= read -r name; do only+=("$name"); done <<< "$known"
fi
for name in ${only+"${only[@]}"}; do
    if ! grep -qx -- "$name" <<< "$known"; then
        echo "no such mutation: $name" >&2
        exit 2
    fi
done

selected() {
    if [ ${#only[@]} -eq 0 ]; then
        printf '%s\n' "$known"
        return
    fi
    printf '%s\n' "${only[@]}"
}

field() {
    printf '%s\n' "$mutations" | awk -F'\t' -v n="$1" -v f="$2" '$1 == n { print $f }'
}

spec_file() {
    if grep -q . <<< "$(field "$1" 2)"; then field "$1" 2; else multiline_file "$1"; fi
}

spec_tests() {
    if grep -q . <<< "$(field "$1" 5)"; then field "$1" 5; else multiline_tests "$1"; fi
}

spec_before() {
    if grep -q . <<< "$(field "$1" 3)"; then field "$1" 3; else multiline_before "$1"; fi
}

spec_after() {
    if grep -q . <<< "$(field "$1" 4)"; then field "$1" 4; else multiline_after "$1"; fi
}

# Substitutes the single occurrence of "$2" with "$3" in the file "$1", writing
# the result to stdout. Both strings are taken literally: \Q..\E keeps every
# character of an anchor (which is C++, full of regex metacharacters) from being
# read as a pattern. -0777 reads the whole file, so an anchor may span lines.
substitute() {
    BEFORE="$2" AFTER="$3" perl -0777 -pe '
        BEGIN { $b = $ENV{BEFORE}; $a = $ENV{AFTER} }
        $n = ($_ =~ s/\Q$b\E/$a/);
        END { exit($n == 1 ? 0 : 1) }
    ' "$1"
}

# Counts occurrences of "$2" in the file "$1" as a literal string.
occurrences() {
    BEFORE="$2" perl -0777 -ne '
        BEGIN { $b = $ENV{BEFORE} }
        my $n = () = /\Q$b\E/g;
        print "$n\n";
    ' "$1"
}

names=$(selected)
# A request for only derived-definition entries needs no front end or
# solver executables. Use the same scoped rebuild and control as the
# full kernel run, preserving the exact CTest selections.
if [ "$replay" = OFF ] && [ ${#only[@]} -gt 0 ] && [ "$proof_system" -eq 0 ]; then
    proof_system=1
    while IFS= read -r entry; do
        case "$(spec_file "$entry")" in kernel/derived/*) ;; *) proof_system=0; break ;; esac
    done <<< "$names"
fi

# An entry that misses a tab takes the tests it names for a part of its
# replacement and names none, while its anchor still matches.
malformed=$(awk -F'\t' '
    NR == FNR { chosen[$0]; next }
    $0 == "" || !($1 in chosen) { next }
    NF != 5 { printf " %s(%d fields)", $1, NF; next }
    { for (i = 1; i <= NF; ++i) if ($i == "") { printf " %s(field %d empty)", $1, i; break } }
' <(printf '%s\n' "$names") <(printf '%s\n' "$mutations"))

if [ -n "$malformed" ]; then
    echo "Mutation entries are five fields separated by tabs, none of them empty:$malformed" >&2
    exit 1
fi

# An anchor is an exact source string, so ordinary reformatting of the code it
# names silently stops that check from being tested. Saying so here costs a file
# read; finding out inside the loop costs a build and a test run.
#
# The entries of the tables are counted in one pass that reads each file once:
# asking for one entry at a time reads the whole table again for each, and
# there are thousands. The few entries held as functions are asked for singly.
stale=$(SELECTED="$names" perl -e '
    my %chosen = map { $_ => 1 } split /\n/, $ENV{SELECTED};
    my %entries;
    while (my $line = <STDIN>) {
        chomp $line;
        my ($name, $file, $before) = split /\t/, $line, -1;
        push @{ $entries{$file} }, [$name, $before] if defined $before && $chosen{$name};
    }
    for my $file (sort keys %entries) {
        my $text;
        if (-f $file && open my $in, "<", $file) {
            local $/;
            $text = <$in>;
        }
        for my $entry (@{ $entries{$file} }) {
            my ($name, $before) = @$entry;
            if (!defined $text) {
                print " $name(no $file)";
                next;
            }
            my $count = () = $text =~ /\Q$before\E/g;
            print " $name($count matches)" if $count != 1;
        }
    }' <<< "$mutations")
if [ "$replay" = OFF ]; then
    for name in "${multiline_names[@]}"; do
        grep -qx -- "$name" <<< "$names" || continue
        file=$(multiline_file "$name")
        if [ ! -f "$file" ]; then
            stale="$stale $name(no $file)"
            continue
        fi
        count=$(occurrences "$file" "$(multiline_before "$name")")
        if [ "$count" != "1" ]; then
            stale="$stale $name($count matches)"
        fi
    done
fi

if [ -n "$stale" ]; then
    echo "Mutation anchors no longer match the source, so these checks are untested:$stale" >&2
    exit 1
fi

if [ "$check_only" -eq 1 ]; then
    echo "every mutation anchor occurs exactly once: $(grep -c . <<< "$names") entries"
    exit 0
fi

artifacts="$root/build/mutations"
mkdir -p "$artifacts"
if [ -n "$reuse" ]; then
    run=$(cd "$reuse" && pwd)
    if [ ! -d "$run/source" ] || [ ! -d "$run/build" ]; then
        echo "$reuse is not a mutation run directory" >&2
        exit 2
    fi
else
    run=$(mktemp -d "$artifacts/run-XXXXXX")
fi
source_copy="$run/source"
build="$run/build"

echo "Mutation artifacts: $run"

# The copy leaves the checkout untouched. find prunes what builds and tools
# write, matching each name at any depth, and tar carries everything else with
# its mode, times and links. Both are on every POSIX host; rsync, which this
# once used, is not, and the Linux CI image does not install it. The pax format
# keeps each time to the nanosecond, so a copied file's time equals the
# checkout's and a reused build rebuilds only what changed.
mkdir -p "$source_copy"
copied() {
    find . \( -name .git -o -name build -o \( -type d -name 'build-*' \) -o -name tmp \
        -o -name .code-review-graph -o -name .claude -o -name .codex \) -prune \
        -o ! -name . "$@"
}
# tar restores the checkout's times, which can be older than an object the
# reused build made from the copy's earlier content, such as a mutation an
# interrupted run left applied. Every file whose content changes is touched
# after the copy, so the build cannot keep that object. So is every file whose
# time differs from the checkout's although its content does not: a run
# interrupted after restoring a mutated file leaves the original content with
# the restore's time, and the object built from the mutation in between is
# older than that time but newer than the checkout's.
changed="$run/changed-files"
: > "$changed"
if [ -n "$reuse" ]; then
    (cd "$root" && copied -type f -print0) | while IFS= read -r -d '' file; do
        if ! cmp -s "$root/$file" "$source_copy/$file" ||
            [ "$root/$file" -nt "$source_copy/$file" ] || [ "$source_copy/$file" -nt "$root/$file" ]; then
            printf '%s\0' "$file" >> "$changed"
        fi
    done
fi
(cd "$root" && copied -print0 | tar --null --no-recursion -T - --format=pax -cf -) |
    (cd "$source_copy" && tar -xf -)
if [ -s "$changed" ]; then
    (cd "$source_copy" && xargs -0 touch < "$changed")
fi
if [ -n "$reuse" ]; then
    stale_files=$(LC_ALL=C comm -13 <(cd "$root" && copied -print | LC_ALL=C sort) \
                           <(cd "$source_copy" && copied -print | LC_ALL=C sort))
    if [ -n "$stale_files" ]; then
        echo "The reused copy holds files the checkout does not:" >&2
        echo "$stale_files" >&2
        exit 2
    fi
fi

# The copy is not a Git checkout. Under the checkout's build directory Git
# would otherwise find the checkout's repository above it, and a commit made
# there during the run would change the source identity the copy's build and
# tests read (integration_release_metadata).
export GIT_CEILING_DIRECTORIES="$run"

# A green control run establishes that a later test failure was introduced by
# the mutation rather than being there all along. An LLVM_ROOT the caller
# names is the LLVM it builds against, as the ci-* presets read it.
#
# The copy is compiled as RelWithDebInfo is, at -O2 with NDEBUG, without the
# debug information: no test reads it, and writing it is over a third of the
# time to compile a large translation unit and most of the time to link each
# of the dozens of executables a one-file change relinks. Every entry rebuilds,
# so that is most of what a run spends.
cmake -S "$source_copy" -B "$build" -G Ninja -DCMAKE_BUILD_TYPE=RelWithDebInfo \
      "-DCPPL_BUILD_COQ_REPLAY=$replay" \
      "-DCMAKE_CXX_FLAGS_RELWITHDEBINFO=-O2 -DNDEBUG" \
      -DCPPL_WARNINGS_AS_ERRORS=ON ${LLVM_ROOT:+"-DLibClang_ROOT=$LLVM_ROOT"} > "$run/configure.log" 2>&1 ||
    { echo "Control configure failed; see $run/configure.log" >&2; exit 1; }
# Rebuild every executable selected by CTest. A new suite must declare
# its build target here before it can count towards kernel coverage.
build_proof_targets() {
    local expression=$1 test_name
    local targets=()
    local listing
    listing=$(ctest --test-dir "$build" -N -R "$expression") || return 1
    while IFS= read -r test_name; do
        case "$test_name" in
            # CMake-only history regression. Keep it in the CTest selection
            # and build the executable whose performance it records.
            kernel_proof_history) targets+=(kernel_model_oracle_test) ;;
            kernel_*|unit_*) targets+=("$test_name") ;;
            negative_signed_arithmetic) targets+=(cppl) ;;
            *) echo "Unknown kernel mutation test $test_name" >&2; return 1 ;;
        esac
    done < <(sed -n 's/^ *Test *#[0-9][0-9]*: //p' <<< "$listing")
    [ ${#targets[@]} -gt 0 ] || return 1
    cmake --build "$build" -j "$jobs" --target "${targets[@]}"
}
proof_tests=""
if [ "$proof_system" -eq 1 ]; then
    proof_tests=$(while IFS= read -r entry; do spec_tests "$entry"; done <<< "$names" | sort -u | paste -sd '|' -)
fi
build_mutation() {
    if [ "$proof_system" -eq 1 ]; then
        build_proof_targets "${1:-$proof_tests}"
        return
    fi
    if [ "$replay" = ON ]; then
        case "${2:-}" in
            # Read by the reference resource checker alone, which the build
            # of every test below makes again from the model of the control.
            formal/rocq/ResourceReference.v) ;;
            formal/rocq/*.v|tools/formal/*.ml)
                cmake --build "$build" -j "$jobs" --target coq-replay-native || return 1
                sh "$source_copy/tests/formal/replay-mutant.sh" "$build"
                return ;;
        esac
        cmake --build "$build" -j "$jobs" --target coq-replay-tests
    else
        cmake --build "$build" -j "$jobs"
    fi
}
build_mutation > "$run/build.log" 2>&1 ||
    { echo "Control build failed; see $run/build.log" >&2; exit 1; }

# What the outcome of a control run depends on (control_inputs), digested to
# tell whether a green one still stands.
# shellcheck source=scripts/mutations/control.sh
source scripts/mutations/control.sh

# A mutation is judged only by the tests its entry names, so a selection needs
# those green before it and no others: its control runs them alone, and the
# whole suite is the control of a run of every entry. Each entry's expression
# selects its tests here as it does when the entry runs, and the control runs
# their union by number: one expression joining them all would exceed the
# groups a CTest expression may hold.
scope=""
if [ ${#only[@]} -gt 0 ]; then
    scope=$(while IFS= read -r name; do
                [ -n "$name" ] || continue
                spec_tests "$name"
            done <<< "$names" | LC_ALL=C sort -u |
                while IFS= read -r expression; do
                    ctest --test-dir "$build" -N -R "$expression" < /dev/null |
                        sed -n 's/^ *Test *#\([0-9][0-9]*\): .*/\1/p'
                done | sort -n -u | paste -s -d, -)
    if [ -z "$scope" ]; then
        echo "The selected entries name no test of this build" >&2
        exit 1
    fi
fi

# The control run is the same experiment whenever its inputs are. A reused copy
# whose inputs are byte for byte those of a green control run, recorded by
# their digest, does not repeat it. Any difference at all, or any input that
# cannot be read, runs it again; it is recorded only once it is green. The
# tests it ran are part of what is recorded: a selection's green control never
# stands in for the whole suite, while the whole suite's covers any selection.
passed="$run/control.passed"
fingerprint=""
whole=""
if inputs=$(control_inputs); then
    whole=$(printf '%s\n' "$inputs" | "${hasher[@]}" | cut -d' ' -f1)
    fingerprint="$whole"
    if [ -n "$scope" ]; then
        fingerprint=$(printf '%s\n%s\n' "$inputs" "$scope" | "${hasher[@]}" | cut -d' ' -f1)
    fi
fi
unset inputs
recorded=""
if [ -f "$passed" ]; then
    recorded=$(cat "$passed")
fi
if [ -n "$fingerprint" ] && { [ "$recorded" = "$fingerprint" ] || [ "$recorded" = "$whole" ]; }; then
    echo "Control run not repeated: its inputs are those of the green run recorded in $passed"
else
    rm -f "$passed"
    if [ -n "$scope" ]; then
        echo "Control run: the tests of the selected entries only"
        ctest --test-dir "$build" --output-on-failure --no-tests=error -j "$jobs" -I "0,0,0,$scope" \
              > "$run/baseline.log" 2>&1 ||
            { echo "Control baseline failed; see $run/baseline.log" >&2; exit 1; }
    else
        ctest --test-dir "$build" --output-on-failure -j "$jobs" > "$run/baseline.log" 2>&1 ||
            { echo "Control baseline failed; see $run/baseline.log" >&2; exit 1; }
    fi
    if [ -n "$fingerprint" ]; then
        printf '%s\n' "$fingerprint" > "$passed"
    fi
fi

caught=0
total=0
survivors=""
equivalents=""
while IFS= read -r name <&3; do
    [ -n "$name" ] || continue
    total=$((total + 1))
    file=$(spec_file "$name")
    target="$source_copy/$file"
    log_dir="$run/$name"
    mkdir -p "$log_dir"
    cp "$target" "$log_dir/original"

    substitute "$target" "$(spec_before "$name")" "$(spec_after "$name")" > "$log_dir/mutated"
    diff -u "$log_dir/original" "$log_dir/mutated" > "$log_dir/mutation.diff" || true
    cp "$log_dir/mutated" "$target"

    # stdin is redirected away from these because the loop reads the remaining
    # mutation names from it, and a child that consumes it ends the run early.
    outcome="unknown"
    if ! build_mutation "$(spec_tests "$name")" "$file" > "$log_dir/build.log" 2>&1 < /dev/null; then
        outcome="build-error"
    else
        status=0
        ctest --test-dir "$build" --output-on-failure --timeout "$ctest_timeout" \
              -R "$(spec_tests "$name")" > "$log_dir/tests.log" 2>&1 < /dev/null || status=$?
        justification=""
        # CTest uses 8 for ordinary test failures. An empty selection tests
        # nothing, so it is an error in the experiment rather than a result.
        if grep -qE '\*\*\*(Timeout|Exception)' "$log_dir/tests.log"; then
            # Turning a terminating program into one that does not terminate,
            # or into one that crashes, is a change in required behavior. It
            # kills the mutation. The in-process budget should reach this first
            # and report an ordinary failure; arriving here instead means some
            # path is still unbudgeted, which is worth seeing rather than
            # hiding.
            outcome="killed (nontermination)"
        elif [ "$status" -eq 0 ] && ! grep -q "No tests were found" "$log_dir/tests.log"; then
            # Passing under mutation is only acceptable where the mutated
            # program's required behavior is genuinely indistinguishable, and
            # the justification has to name what still enforces the invariant.
            if ! grep -q ' Passed ' "$log_dir/tests.log"; then
                # Every selected test was skipped: this host cannot run what
                # the entry needs, so nothing was asked of the mutant here.
                outcome="not-run"
            elif justification=$(equivalent_justification "$name"); then
                outcome="equivalent"
            else
                outcome="survived"
            fi
        elif [ "$status" -eq 8 ] && grep -q '\*\*\*Failed' "$log_dir/tests.log" &&
             ! grep -q '\*\*\*Not Run' "$log_dir/tests.log"; then
            outcome="caught"
        else
            outcome="test-error"
        fi
    fi

    cp "$log_dir/original" "$target"
    # Never carry a focused extraction into a normal build, even if a
    # failed mutant left one checker behind or timestamps are coarse.
    if [ "$replay" = ON ]; then
        case "$file" in
            formal/rocq/*.v|tools/formal/*.ml)
                rm -f "$build/bin/cppl-coq-checker" "$build/bin/cppl-refinement-checker" \
                    "$build/bin/cppl-resource-checker" ;;
            resource/reference/*)
                rm -f "$build/bin/cppl-resource-checker" ;;
        esac
    fi
    case "$outcome" in
        caught|killed*)
            caught=$((caught + 1))
            echo "$name: $outcome" ;;
        equivalent)
            equivalents="$equivalents $name"
            echo "$name: equivalent -- $justification" ;;
        *)
            survivors="$survivors $name($outcome)"
            echo "$name: $outcome" ;;
    esac
done 3<<< "$names"

# Leaves no runnable mutated compiler behind.
build_mutation > "$run/restored-build.log" 2>&1 ||
    { echo "Restoring the unmutated build failed; see $run/restored-build.log" >&2; exit 1; }

echo "$caught/$total mutations caught"
if [ "$proof_system" -eq 1 ] && [ "$caught" -ne "$total" ]; then
    echo "Uncaught kernel mutations:$survivors$equivalents" >&2
    exit 1
fi
if [ -n "$equivalents" ]; then
    echo "equivalent (justified at equivalent_justification):$equivalents"
fi
if [ -n "$survivors" ]; then
    # Every mutation ends in exactly one of: caught, killed (nontermination), or
    # equivalent. A survivor is none of those, and means some rule of the proof
    # system is going untested.
    echo "not caught:$survivors" >&2
    exit 1
fi
