#!/usr/bin/env bash
# SPEC: CASE-004 CASE-006 CASE-017 CONTRACT-003 CONTRACT-024 INDUCT-001 PROOF-008 PROOF-012 PROOF-018 REFINE-001 WORD-003
# Formatting keeps the meaning of a unit (GRAMMAR.md 49). Each unit named here
# is written out of layout under fixtures/negative/format/, so
# `cppl-format --check` refuses it. `cppl-format -i` changes its whitespace
# only and gives a unit that `--check` accepts and a second pass leaves alone,
# and the formatted unit rechecks to the evidence the written one had in every
# standard: only source positions and the identities derived from them may
# move. Each unit once lost letters, a brace, a comment or the value of a
# string to its layout; the lines checked after it are those the layout moves.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"
CPPL_FORMAT="$6"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/format-meaning.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then cat "$2" >&2; fi
    exit 1
}

# What follows the layout in evidence: an obligation's identity, its
# `(at FILE LINE COLUMN)` and the line a loop's obligations name it by.
normalize() {
    sed -e 's/(obligation [0-9]*:[0-9a-f]* /(obligation /' \
        -e 's/(at [0-9]*:[^ ]* [0-9]* [0-9]*)/(at)/g' \
        -e 's/[0-9]*:\([^ ()]* loop\) at line [0-9]* /\1 at line /g' "$1"
}

# evidence NAME STD TAG: NAME.cpp checks in STD, its evidence rechecks with no
# obligation rejected, and its normalized evidence and recheck summary are kept.
evidence() {
    local name=$1 std=$2 tag=$3
    "$CPPL" -std="$std" -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.$tag.$std.ev" \
        > "$name.$tag.$std.log" 2>&1 || fail "$name ($tag) was refused in $std" "$name.$tag.$std.log"
    "$RECHECK" "$name.$tag.$std.ev" > "$name.$tag.$std.report" 2>&1 \
        || fail "$name ($tag) did not recheck in $std" "$name.$tag.$std.report"
    grep -Eq ', 0 rejected of [1-9][0-9]* obligations' "$name.$tag.$std.report" \
        || fail "$name ($tag): an obligation was rejected in $std" "$name.$tag.$std.report"
    grep -E ' rejected of [0-9]+ obligations' "$name.$tag.$std.report" > "$name.$tag.$std.summary"
    normalize "$name.$tag.$std.ev" > "$name.$tag.$std.norm"
}

# roundtrip NAME: fixtures/negative/format/NAME.cpp is out of layout;
# formatting it changes whitespace only, keeps its evidence in every standard,
# and a second pass changes nothing. With every line ending in CR LF it gets the
# same layout, and every line still ends so. `roundtrip NAME STD...` checks a
# unit C++17 cannot read, one with a concept, in the standards named.
roundtrip() {
    local name=$1 std standards=(c++17 c++20 c++23)
    shift
    [ $# -eq 0 ] || standards=("$@")
    cp "$FIXTURES/negative/format/$name.cpp" "$name.cpp"
    if "$CPPL_FORMAT" --check "$name.cpp" > /dev/null 2>&1; then
        fail "$name is already canonical, so formatting it tests nothing"
    fi
    for std in "${standards[@]}"; do
        evidence "$name" "$std" before
    done
    cp "$name.cpp" "$name.original.cpp"
    "$CPPL_FORMAT" -i "$name.cpp" || fail "cppl-format refused $name"
    if [ "$(tr -d ' \t\r\n' < "$name.original.cpp")" != "$(tr -d ' \t\r\n' < "$name.cpp")" ]; then
        diff -u "$name.original.cpp" "$name.cpp" > "$name.layout.diff" || true
        fail "formatting $name changed more than whitespace" "$name.layout.diff"
    fi
    "$CPPL_FORMAT" --check "$name.cpp" || fail "$name is not canonical after -i"
    cp "$name.cpp" "$name.once.cpp"
    "$CPPL_FORMAT" -i "$name.cpp" || fail "cppl-format refused formatted $name"
    cmp -s "$name.cpp" "$name.once.cpp" || fail "a second cppl-format pass changed $name"
    awk '{ printf "%s\r\n", $0 }' "$name.original.cpp" > "$name.crlf.cpp"
    awk '{ printf "%s\r\n", $0 }' "$name.once.cpp" > "$name.crlf.expected"
    "$CPPL_FORMAT" -i "$name.crlf.cpp" || fail "cppl-format refused $name with CR LF"
    cmp -s "$name.crlf.cpp" "$name.crlf.expected" || fail "the layout of $name depends on its line endings"
    for std in "${standards[@]}"; do
        evidence "$name" "$std" after
        diff -u "$name.before.$std.norm" "$name.after.$std.norm" > "$name.$std.diff" \
            || fail "formatting $name changed its evidence in $std" "$name.$std.diff"
        cmp -s "$name.before.$std.summary" "$name.after.$std.summary" \
            || fail "formatting $name changed what rechecks in $std" "$name.after.$std.report"
    done
}

# laid_out NAME COUNT LINE: the formatted NAME holds LINE, whole, COUNT times.
laid_out() {
    local name=$1 count=$2 line=$3
    [ "$(grep -Fxc -- "$line" "$name.cpp")" -eq "$count" ] \
        || fail "$name is not laid out: expected $count of the line '$line'" "$name.cpp"
}

# A case split in a verified body and an induction in a proof, written with
# the brace of the arms below the subject, indented by two columns or too
# deep, one split after another, and with keyword, subject and brace on a line
# each: the keyword keeps every letter and stands with its subject and the
# brace on one line at the statement's indentation. A brace written below a
# line comment stays below it, where it still opens the arms.
roundtrip split_keyword
laid_out split_keyword 4 '    cases f {'
laid_out split_keyword 1 '    cases g {'
laid_out split_keyword 1 '    induction n {'
laid_out split_keyword 1 '    cases f // which way the flag points'
laid_out split_keyword 1 '    {'
laid_out split_keyword 1 '    cases f /* which way */ {'
laid_out split_keyword 6 '        unnamed(v) => {'
laid_out split_keyword 6 '    return 0;'

# A case split behind the brace of its body, where a line break is put before
# the keyword and the header is written anew at one place. The unit is small,
# because how a sort orders equal elements depends on how many it sorts.
roundtrip behind_the_brace
laid_out behind_the_brace 1 '    decompose s {'
laid_out behind_the_brace 1 '    cases b {'

# A binding whose name, annotation and `=` stand on lines of their own, with a
# body and without one, in a proof, in another binding's body and in an arm:
# the `{` of its body is kept and stands on the line of `let`.
roundtrip let_header
laid_out let_header 3 '    let h : x == x = {'
laid_out let_header 1 '    let h : x == x = same(x);'
laid_out let_header 1 '    let outer : x == x = {'
laid_out let_header 1 '        let inner : x == x = {'
laid_out let_header 1 '            let h : x == x = {'
laid_out let_header 4 '    exact h;'

# A case split or an induction inside an arm or a binding's body, written with
# a comment between its subject and the brace of its arms, the brace below the
# subject or a word on a line each: its header is laid out as one at the top
# of a body is, and a brace written below a line comment stays below it.
roundtrip nested_header
laid_out nested_header 1 '            cases b // the second one'
laid_out nested_header 1 '            cases b /* the second one */ {'
laid_out nested_header 1 '        induction n // by its size'
laid_out nested_header 1 '        {'
laid_out nested_header 1 '            cases b {'
laid_out nested_header 1 '            cases g // the second flag'
laid_out nested_header 2 '            {'

# A string literal holding a line break, a raw one or one continued with a
# backslash, in an arm, in a binding's body and in a binding inside an arm:
# its statement is indented and the lines it continues on stay as written, so
# what the proof measures of it is unchanged.
roundtrip arm_strings
laid_out arm_strings 2 '            exact stays(n, sizeof(R"(a'
laid_out arm_strings 1 '        exact stays(n, sizeof(R"(a'
laid_out arm_strings 1 '                exact stays(n, sizeof(R"(a'
laid_out arm_strings 3 'b)"));'
laid_out arm_strings 2 'b)") = {'
laid_out arm_strings 2 '   b'
laid_out arm_strings 1 ' )"));'
laid_out arm_strings 1 '            exact stays(n, sizeof("a\'
laid_out arm_strings 1 '   b"));'

# A macro whose body holds the arrow of a proof arm or of a match arm: the
# directive keeps every byte, so the arms it expands to still parse, while the
# code around it is laid out.
roundtrip macro_arrow
laid_out macro_arrow 1 '#define OTHERS Flag::off => {} unnamed(v) => {}'
laid_out macro_arrow 1 '#define  FLIPPED( c )  match(c) {Red=>Blue, Blue  =>  Red}'
laid_out macro_arrow 1 '    proves (flip(flip(c)) == c);'
laid_out macro_arrow 1 '    ensures (result == 0)'
laid_out macro_arrow 1 '    return f(Flag::on);'

# Comments in every place of a contract, one of them holding an address: none
# is dropped, and each stays on the line it shares, or on a line of its own at
# the indentation of the clauses. What follows a line comment begins a line.
roundtrip clause_comments
laid_out clause_comments 1 'verified int bounded(int x) /* the input */ // as given'
laid_out clause_comments 1 '    // the premise'
laid_out clause_comments 1 '    /* of a caller,'
laid_out clause_comments 1 '       on two lines */'
laid_out clause_comments 1 '    expects /* the caller owes this */ (x > 0) /* see http://example.com/bound */'
laid_out clause_comments 1 '    ensures // what it is worth'
laid_out clause_comments 1 '        (result == x) // no more'
laid_out clause_comments 1 '    // and no less'
laid_out clause_comments 1 '    ;'
laid_out clause_comments 1 '        : level(start)'
laid_out clause_comments 1 '    {}'
laid_out clause_comments 1 '        invariant (true) /* always */'
laid_out clause_comments 1 '    proves /* that */ (x == x) // of itself'

# Comments between the words of a binding's header, around the arrow of an arm
# and among its binders, in an omission and before a refinement's predicate:
# each stays between the words it stands between.
roundtrip header_comments
laid_out header_comments 1 'type Positive = int where /* the bound */ (self > 0);'
laid_out header_comments 1 '    (self < 10 /* strictly */);'
laid_out header_comments 1 '    let /* its name */ h : x == x = same(x);'
laid_out header_comments 1 '        = /* the law */ same(x);'
laid_out header_comments 1 '    let f = // by the law alone'
laid_out header_comments 1 '    let outer : x == x = // by reflexivity'
laid_out header_comments 1 '    {'
laid_out header_comments 1 '        let inner : x == x /* the same */ = {'
laid_out header_comments 1 '        zero /* the base */ => /* at once */ {'
laid_out header_comments 1 '        successor( /* the one before */ pred ) => // the step'
laid_out header_comments 1 '        true // as given'
laid_out header_comments 1 '        omit /* the other */ false by // what was assumed'

# Comments on the line of the `{` or of the `}` of a case analysis, of an arm
# and of a binding, at the top of a proof, inside an arm and in a verified
# body: each stays on that line, and what follows it begins the next one.
roundtrip brace_comments
laid_out brace_comments 1 '    let outer : x == x = { // the claim itself'
laid_out brace_comments 1 '        let inner : x == x = { /* at once */'
laid_out brace_comments 1 '        } // the inner one'
laid_out brace_comments 1 '    } // the outer one'
laid_out brace_comments 1 '    induction n { // on the count'
laid_out brace_comments 1 '        zero => { // the base'
laid_out brace_comments 1 '                     as every closed claim */'
laid_out brace_comments 1 '        } // the base is done'
laid_out brace_comments 1 '    } // every count'
laid_out brace_comments 1 '            cases b { /* the other one */'
laid_out brace_comments 1 '            } // either way'
laid_out brace_comments 1 '    cases f { // which way it points'
laid_out brace_comments 1 '        Flag::off => { // nothing to do'
laid_out brace_comments 1 '    } /* every state */ // and no other'

# A case split below an `if` inside another one, below `else`, under a label,
# behind the `{` of its function and between two statements of a line, a loop
# with an invariant below an `if` and a binding too long for one line: each and
# what follows it stand where any statement of C++ would, so the block after an
# unbraced split is not laid out as its body.
roundtrip around_statements
laid_out around_statements 2 '            cases f {'
laid_out around_statements 1 '        cases f {'
laid_out around_statements 2 '    cases f {'
laid_out around_statements 1 '        y = 9u;'
laid_out around_statements 1 '    y = 0u;'
laid_out around_statements 2 '            break;'
laid_out around_statements 1 '    int y = 0;'
laid_out around_statements 1 '            invariant (i <= n)'
laid_out around_statements 1 '    let the_first_one : first_number == first_number ='
laid_out around_statements 1 '        same_number(first_number, second_number * second_number + second_number + 1u);'

# Statements of an arm and of a binding's body that are too long for a line,
# broken where they need not be or without spaces around their operators: each
# is laid out as one at the top of a proof's body is. A string literal is never
# parted, and what an assumption states is kept as written.
roundtrip arm_statements
laid_out arm_statements 1 '            let the_first_one : first_number == first_number ='
laid_out arm_statements 1 '                same_number(first_number, second_number * second_number + second_number + second_number + 1u);'
laid_out arm_statements 1 '            exact the_first_one;'
laid_out arm_statements 1 '            exact same_number(first_number, second_number * second_number + 1u);'
laid_out arm_statements 1 '        let the_first_one = same_number('
laid_out arm_statements 1 '        exact same_number(first_number, first_number);'
laid_out arm_statements 1 '                exact stays(n, sizeof("a string literal is never parted, however far beyond the end of a line it reaches, in an arm"));'
laid_out arm_statements 1 '                    exact stays(n, 2ul + 2ul);'
laid_out arm_statements 1 '            assume none : n  ==  0u;'

# An assumption in every place one may stand, with a space on one side of its
# colon or on none, over several lines and with comments between its words:
# each is written `assume h : P;`.
roundtrip assumptions
laid_out assumptions 2 '    assume none : n == 0u;'
laid_out assumptions 1 '    assume /* its name */ none // and what it states'
laid_out assumptions 1 '        : /* as given */ n == 0u /* no more */;'
laid_out assumptions 1 '    assume first : n == 0u; // the one the claim follows from'
laid_out assumptions 1 '    assume second : m == 1u;'
laid_out assumptions 2 '            assume none : n == 0u;'
laid_out assumptions 1 '        assume none : n == 0u;'

# Refinements that fit on one line with their `where` on the next one, and that
# do not with their `where` on the first: each has the one layout its length
# gives it, and the predicate of one too long is broken as an expression.
roundtrip refinements
laid_out refinements 1 'type Small = unsigned where (self < 10u && self != 7u);'
laid_out refinements 1 'type Index(unsigned n) = unsigned where (self < n);'
laid_out refinements 1 'type Digit = unsigned // of a decimal number'
laid_out refinements 1 '    where (self <= 9u);'
laid_out refinements 1 'type Reading = unsigned'
laid_out refinements 1 '    where (within(self, 10u, 100u) || within(self, 1000u, 2000u) && self != 1500u || self == 4000u ||'
laid_out refinements 1 '           self == 4500u); // valid'
laid_out refinements 1 'type Calibrated(unsigned lowest, unsigned highest) = unsigned'
laid_out refinements 1 '    where (within(self, lowest, highest) && within(highest, lowest, 4000u));'

# Premises beside a quantified one: names, commas and the premises without a
# quantifier are laid out, and what is quantified stays as written.
roundtrip quantified_premises
laid_out quantified_premises 1 '    expects (a : forall(@N j){j<k ==> P(j)}, b : i < k + @N(1))'
laid_out quantified_premises 1 '    expects (forall(@N j) { j < k ==> P(j) }, i < k + @N(1))'
laid_out quantified_premises 1 '    expects (a : forall(@N j){j<k ==> P(j)})'
laid_out quantified_premises 1 '    proves (exists(@N m){k<m});'
laid_out quantified_premises 1 '            }, // the values below k'
laid_out quantified_premises 1 '             b : i + @N(1) < k)'
laid_out quantified_premises 1 '    expects (mono : forall(@N x,@N y){x<=y ==> f(x)<=f(y)}, h : a <= b)'
laid_out quantified_premises 1 '    expects (i < k, a : forall(@N j){j<k ==> P(j)}, m > k)'
laid_out quantified_premises 1 '    expects (l : a < b, g : c > b)'

# Clauses too long for a line: each further line is aligned behind the `(` of
# its clause, beside a quantified premise too, and the lines of a comment move
# with it.
roundtrip long_clauses
laid_out long_clauses 1 '        expects (first <= second && second <= third && third <= fourth && fourth < 1000u && first < 1000u)'
laid_out long_clauses 1 '                 (result == fourth || result > fourth))'
laid_out long_clauses 1 '                                         above it */'
laid_out long_clauses 1 '                       (left <= start || left > start) && (left > 5u || left <= 5u))'
laid_out long_clauses 1 '             below : i < k, above : k > i, same : i == i)'
laid_out long_clauses 1 '             other : beta < alpha + beta + @N(1))'

# A `=` that C++ joins to the `>` of a type's arguments is a token of its own,
# after the result of a definition and after the annotation of a binding.
roundtrip joined_equals
laid_out joined_equals 1 '@def same(@Seq<@Z> s) : @Seq<@Z> = s;'
laid_out joined_equals 1 '@def nested(@Seq<@Seq<@Z>> s) : @Seq<@Seq<@Z>> = s;'
laid_out joined_equals 1 '@def small(@N n, @Fin<n> i) : @Fin<n> = i;'
laid_out joined_equals 1 '    let t : @Seq<@Z> = same(s);'
laid_out joined_equals 1 '    let u : @Seq<@Seq<@Z>> = nested(@Seq<@Seq<@Z>>{t});'

# The productions no unit above has. A mem-initializer begins a line below the
# clauses, any other text that follows them, `= 0` or a `try` block, stays on the
# line of the last one, and the statement after `by` is kept as written.
roundtrip productions
laid_out productions 1 '        ensures (level == start)'
laid_out productions 1 '        : level(start)'
laid_out productions 1 '        ensures (old(level) <= 10u)'
laid_out productions 1 '    verified unsigned operator[](unsigned index) const'
laid_out productions 1 '    verified explicit operator unsigned() const'
laid_out productions 1 '        ensures (result >= 3u) = 0;'
laid_out productions 1 '    ensures (result <= 8u) try { return throwing(value); } catch (int) {'
laid_out productions 1 '    if (validate<Percentage>(raw)) {'
laid_out productions 1 '    invariant (x <= 20u)'
laid_out productions 1 '    induction x;'
laid_out productions 1 '        contradiction same(x);'
laid_out productions 1 '        omit Flag::off by contradiction  none;'
laid_out productions 1 '        components(count) => {'

# Constraints in a template's header and after a declarator with a contract, and
# explicit instantiations.
roundtrip template_productions c++20 c++23
laid_out template_productions 1 '    requires(sizeof(T) == 4)'
laid_out template_productions 1 '    requires(sizeof(T) <= 8)'
laid_out template_productions 1 '        requires Word<T>'
laid_out template_productions 1 'template unsigned in_the_header<unsigned>(unsigned);'

# Collections written by their elements, a family of types and a function as
# arguments of a mathematical Law.
roundtrip math_terms
laid_out math_terms 1 '    proves (@Seq<T>{a, b}[@N(1)] == b);'
laid_out math_terms 1 '    proves (!contains(@Set<@Z>{}, x) && !contains(@Map<@Z, @N>{}, x));'
laid_out math_terms 1 '    exact family_reflexive(family(@N k) { @Sized<@Z, k> }, n, x);'
laid_out math_terms 1 '    exact applied(lambda(@Z x) { x + @Z(1) }, a);'

echo "cppl-format keeps the meaning of every unit it lays out"
