#!/usr/bin/env bash
# SPEC: VERIFIED-001, VERIFIED-003, FORALL-001, PROOF-002, TU-004, LAW-007,
# TRUSTED-002, TRUSTED-004, UNSAFE-003, CONTRACT-001, CONTRACT-002
# SPEC: LOOP-002, LOOP-005, LOOP-006, LOOP-007, LOOP-008, LOOP-009, TERMINATION-004, TERMINATION-006
# SPEC: CASE-003, CASE-004, CASE-005, CASE-006, CASE-008, CASE-017, STDMODEL-003, STDMODEL-004, STDMODEL-005
# SPEC: MEM-020, MEM-021, MEM-022
set -euo pipefail
tool="$CPPL_TOOL"
examples="$(dirname "$0")/../../tools/cppl-vir/examples"
seed="$(dirname "$0")/../fuzz/corpus/vir_wire/valid"
mkdir -p "$3"
work=$(mktemp -d "$3/interchange.XXXXXX")
refuse() {
    local reason="$1"
    shift
    if "$tool" "$@" > "$work/error"; then
        echo "accepted invalid submission for $reason" >&2
        exit 1
    fi
    grep -F '"success":false' "$work/error" >/dev/null
    if ! grep -Fq "$reason" "$work/error"; then
        cat "$work/error" >&2
        exit 1
    fi
    if grep -Fq '"status":"PROVEN"' "$work/error"; then exit 1; fi
}
digest() {
    sed -n 's/^{"core":"[^"]*","digest":"\([0-9a-f]*\)".*/\1/p' "$1"
}

"$tool" canonical < "$seed" > "$work/first"
"$tool" canonical < "$work/first" > "$work/again"
cmp "$work/first" "$work/again"
"$tool" verify < "$seed" > "$work/report"
grep -Fq '"status":"PROVEN"' "$work/report"
# The archive preserves a VIR module. It cannot authorize a judgment or
# replace the foreign, dependency or request records of a submission.
"$tool" archive < "$seed" > "$work/module.vir"
"$tool" archive < "$work/first" > "$work/canonical.vir"
cmp "$work/module.vir" "$work/canonical.vir"
"$tool" inspect-archive < "$work/module.vir" > "$work/summary"
vir_digest=$(sed -n 's/.*"virDigest":"\([0-9a-f]*\)".*/\1/p' "$work/summary")
test "${#vir_digest}" = 64
grep -Fq "\"virDigest\":\"$vir_digest\"" "$work/report"
grep -Fq '"scope":"structure-only"' "$work/summary"
if grep -Fq '"PROVEN"' "$work/summary"; then exit 1; fi
refuse error verify < "$work/module.vir"
sed 's/cppl-vir-archive-1/cppl-vir-archive-2/' "$work/module.vir" | refuse version inspect-archive
sed 's/ 1 / 9 /' "$work/module.vir" | refuse 'digest mismatch' inspect-archive
"$tool" evidence < "$seed" > "$work/evidence"
"$(dirname "$1")/cppl-recheck" "$work/evidence"
"$tool" capabilities > "$work/info"
{
    printf '%s\n' '{' '{"jsonrpc":"2.0","id":"unknown","method":"run","params":{}}'
    printf '%s\n' '{"jsonrpc":"2.0","id":"bad","method":"verify","params":{"document":{},"imports":[],"path":"x"}}'
    for id in first second; do
        printf '{"jsonrpc":"2.0","id":"%s","method":"verify","params":{"document":%s,"imports":[]}}\n' "$id" "$(cat "$work/first")"
    done
    printf '%s\n' '{"jsonrpc":"2.0","id":"clear","method":"cache.clear","params":{}}'
} | "$tool" serve > "$work/session"
test "$(wc -l < "$work/session")" -eq 6
grep -Fq '"code":-32700' "$work/session"
grep -Fq '"code":-32601' "$work/session"
grep -Fq '"code":-32602' "$work/session"
test "$(grep -Fc '"success":true' "$work/session")" = 2
grep -Fq '"entries":"0"' "$work/session"
cmake "-DVIR=$tool" "-DOUT=$work" -P "$examples/kernel-goals.cmake"
"$(dirname "$1")/cppl-recheck" "$work/pair.proof"
"$(dirname "$1")/cppl-recheck" "$work/indexed.proof"
"$(dirname "$1")/cppl-recheck" "$work/consumer.proof"
"$tool" export-goals product < "$work/pair.proof" > "$work/recovered"
grep -Fq 'evidence://sha256/' "$work/recovered"
"$tool" prove-goals < "$work/recovered" > "$work/reproved"
grep -Fq "$(cmake -E sha256sum "$work/pair.proof" | cut -d' ' -f1)" "$work/reproved"
refuse 'invalid identifier' export-goals unrelated < "$work/pair.proof"
refuse 'failed kernel replay' export-goals product < "$work/forged.proof"
refuse 'kernel rejected portable proof' prove-goals --proof "$work/forged.proof" < "$work/forged-goal.json"
refuse 'unused portable evidence' prove-goals --proof "$work/pair.proof" < "$work/goals.json"
sed 's/4:pair/4:cost/g' "$work/reuse.json" |
    refuse 'does not match' prove-goals --proof "$work/pair.proof"
sed 's/(var 0)/(var 1)/' "$work/goals.json" | refuse 'ill-typed' prove-goals
sed 's/(trusted)/(proof (refl))/' "$work/goals.json" | refuse 'cannot contain evidence' prove-goals
cmake "-DVIR=$tool" "-DEVIDENCE=$work/evidence" "-DOUT=$work" -P "$examples/resource.cmake"
"$tool" bundle < "$seed" > "$work/solo"
sed -e 's/11:sample\/noop/17:portable\/identity/' -e "s/8:sha256:0/71:sha256:$vir_digest/" \
    "$work/nothing.certificate" > "$work/paired.cert"
{
    printf '{"format":"cppl-vir-unit-1","configuration":"external","bundle":%s,"certificate":"' "$(cat "$work/solo")"
    awk '{printf "%s\\n",$0}' "$work/paired.cert"
    printf '"}\n'
} > "$work/unit.json"
"$tool" verify-unit < "$work/unit.json" > "$work/paired"
grep -Fq '"executionCorrespondence":"UNVERIFIED"' "$work/paired"
grep -Fq '"assurance":"CHECKED"' "$work/paired"
# Both the bundle and its certificate contain the name. Alter each in
# isolation so bundle validation cannot mask a certificate failure.
sed 's|17:portable/identity|17:portable/different|' "$work/unit.json" | refuse 'bundle digest mismatch' verify-unit
sed 's|\("certificate":".*17:portable/\)identity|\1different|' "$work/unit.json" | refuse 'certificate' verify-unit
sed 's|\("certificate":".*17:portable/\)identity|\1anotherX|' "$work/unit.json" | refuse 'unit symbol' verify-unit
sed 's/"configuration":"external"/"configuration":"unrelated"/' "$work/unit.json" |
    refuse 'configuration mismatch' verify-unit
"$(dirname "$1")/cppl-recheck" "$work/evidence" --resource "$work/conditional.certificate"
refuse 'nonempty resource certificate' resources --evidence "$work/evidence" < "$work/first"
refuse 'kernel replay' resources --evidence "$work/first" < "$work/nothing.certificate"
sed 's/(edge normal 1)/(edge normal 9)/' "$work/conditional.certificate" |
    refuse 'MEM-' resources --evidence "$work/evidence"
"$tool" pack < "$seed" > "$work/provider"
"$tool" pack < "$work/first" > "$work/again"
cmp "$work/provider" "$work/again"
pin=$(digest "$work/provider")
test "${#pin}" = 64
sed "s/PACKAGE_DIGEST/$pin/" "$2/vir/consumer.json" > "$work/client"
sed 's/"kind": "obligation"/"kind": "law"/' "$work/client" > "$work/middle.json"
"$tool" pack --import "$work/provider" < "$work/middle.json" > "$work/middle"
sed -e 's/"module": "consumer"/"module": "retail"/' -e 's/"portable":/"consumer":/' \
    -e 's|portable/sum_commutes|consumer/use_sum|' -e 's|portable/identity|consumer/call_id|' \
    -e "s/$pin/$(digest "$work/middle")/" "$work/client" > "$work/third"
chain=(--import "$work/middle" --import "$work/provider")
# The root can collide with an indirect provider without importing itself.
sed 's/"module": "retail"/"module": "portable"/' "$work/third" | refuse 'namespace collision' canonical "${chain[@]}"
"$tool" graph "${chain[@]}" < "$work/third" > "$work/chain"
grep -Fq '"references":["consumer/use_sum"]' "$work/chain"
grep -Fq '"references":["portable/sum_commutes"]' "$work/chain"
"$tool" graph --import "$work/provider" --import "$work/middle" < "$work/third" > "$work/reordered"
cmp "$work/chain" "$work/reordered"
"$tool" bundle "${chain[@]}" < "$work/third" > "$work/bundle"
"$tool" bundle --import "$work/provider" --import "$work/middle" < "$work/third" > "$work/bundle2"
cmp "$work/bundle" "$work/bundle2"
"$tool" replay < "$work/bundle" > "$work/replay"
"$tool" verify "${chain[@]}" < "$work/third" > "$work/direct"
cmp "$work/replay" "$work/direct"
"$tool" unbundle < "$work/bundle" > "$work/extracted"
"$tool" canonical "${chain[@]}" < "$work/third" > "$work/normalized"
cmp "$work/normalized" "$work/extracted"
refuse 'bundle digest mismatch' replay --expect "$pin" < "$work/bundle"
sed 's/retail/changed/g' "$work/bundle" | refuse 'bundle digest mismatch' replay
"$tool" verify-archive "$seed" < "$work/module.vir" > "$work/replayed-archive"
refuse 'archive does not match' verify-archive --import "$work/provider" "$work/client" < "$work/module.vir"
refuse 'missing or stale' verify --import "$work/middle" < "$work/third"
refuse 'unexpected dependency' verify "${chain[@]}" < "$seed"
"$tool" pack --select sum_commutes < "$seed" > "$work/selected"
if grep -Fq identity "$work/selected"; then exit 1; fi
refuse 'unknown export' pack --select missing < "$seed"
refuse 'duplicate export' pack --select identity --select identity < "$seed"
sed 's/"requires":null/"requires":["eq","x","y"]/' "$seed" | "$tool" pack > "$work/conditional-law"
sed -e "s/$pin/$(digest "$work/conditional-law")/" -e 's/"laws",/"lawArguments","laws",/' \
    -e 's|"by": "portable/sum_commutes"|"by": {"law":"portable/sum_commutes","arguments":["x","x"]}|' \
    -e 's/"add","x","y"/"add","x","x"/' -e 's/"add","y","x"/"add","x","x"/' "$work/client" > "$work/condition-use"
"$tool" verify --import "$work/conditional-law" < "$work/condition-use" > "$work/condition-result"
sed 's/"arguments":\["x","x"\]/"arguments":["x","y"]/;s/"add","x","x"/"add","x","y"/g' "$work/condition-use" |
    refuse 'algebra.cpp' verify --import "$work/conditional-law"
"$tool" verify --import "$work/provider" < "$work/client" > "$work/report"
grep -Fq '"strategy":"portable portable/sum_commutes"' "$work/report"
grep -Fq '"dependencies":["portable/identity"]' "$work/report"
grep -Fq '"sourceCorrespondence":"UNVERIFIED"' "$work/report"
grep -Fq '"name":"consumer/use_sum","declarationKind":"obligation"' "$work/report"
grep -Fq '"name":"consumer/call_id","declarationKind":"function"' "$work/report"
grep -Fq '"name":"portable/sum_commutes","declarationKind":"law"' "$work/report"
sed -e 's/algebra/portable/g' -e "s/PACKAGE_DIGEST/$pin/" "$examples/discount.json" > "$work/instance"
"$tool" verify --import "$work/provider" < "$work/instance" > "$work/application"
grep -Fq '"name":"checkout/discount_order","declarationKind":"obligation"' "$work/application"
grep -Fq '"dependencies":["portable/sum_commutes"]' "$work/application"
"$tool" evidence --import "$work/provider" < "$work/instance" > "$work/application.evidence"
"$(dirname "$1")/cppl-recheck" "$work/application.evidence"
sed '/"lawArguments",/d' "$work/instance" | refuse 'missing frontend capability' verify --import "$work/provider"
sed '/"arguments"/,$s/\["sub","gross","fee"\]/["literal","bool","0"]/' "$work/instance" |
    refuse 'incompatible Law argument type' verify --import "$work/provider"
sed '/"arguments"/,$s/\["sub","gross","fee"\],//' "$work/instance" |
    refuse 'wrong Law argument count' verify --import "$work/provider"
# The requested goal is true even after the wrong substitution. Search
# must never rescue an exact application whose conclusion does not match.
sed '/"arguments"/,$s/"tax"/"fee"/' "$work/instance" |
    refuse 'discount.ts' verify --import "$work/provider"
sed 's/"sub","gross","fee"/"div","gross","fee"/g' "$work/instance" |
    refuse 'discount.ts' verify --import "$work/provider"
refuse 'duplicate dependency' verify --import "$work/provider" --import "$work/provider" < "$work/client"
sed 's/"n","u32"/"n","i32"/;s/"returns": "u32"/"returns": "i32"/' "$work/client" |
    refuse 'call argument type mismatch' verify --import "$work/provider"
sed 's/"requires":\[\]/"requires":[["ne","n",["literal","u32","0"]]]/' "$seed" | "$tool" pack > "$work/partial"
sed "s/$pin/$(digest "$work/partial")/" "$work/client" |
    refuse 'UNRESOLVED' verify --import "$work/partial"
refuse 'missing or stale' verify < "$work/client"
# The pin is the digest of the package that is imported under the name: the
# digest of another package is a stale pin, though it is a digest.
sed "s/$pin/$(digest "$work/middle")/" "$work/client" | refuse 'missing or stale' verify --import "$work/provider"
sed 's/"Z"/"i32"/g' "$work/client" | refuse 'incompatible signature' verify --import "$work/provider"
sed 's/"add"/"sub"/g' "$work/client" | refuse 'incompatible or rejected' verify --import "$work/provider"
sed 's/cppl-vir-package-1/cppl-vir-package-2/' "$work/provider" > "$work/stale"
refuse 'incompatible package' verify --import "$work/stale" < "$work/client"
for key in kernel core verifier; do
    sed "s/\"$key\":\"[^\"]*\"/\"$key\":\"obsolete\"/" "$work/provider" > "$work/stale"
    refuse 'incompatible package' verify --import "$work/stale" < "$work/client"
done
sed 's/identity/stale/' "$work/provider" > "$work/tampered"
refuse 'digest mismatch' verify --import "$work/tampered" < "$work/client"
# Recompute the public digest after substituting a well-formed proof with a
# free hypothesis. The kernel must still reject it, even for an easy goal.
repin() {
    local forged
    sed "$1" "$work/provider" > "$work/forged"
    sed 's/,"digest":"[0-9a-f]*"//' "$work/forged" | tr -d '\r\n' > "$work/payload"
    forged=$(cmake -E sha256sum "$work/payload" | cut -d' ' -f1)
    test "$pin" != "$forged"
    sed "s/$pin/$forged/" "$work/forged" > "$work/pinned"
    sed "s/$pin/$forged/" "$work/client" > "$work/importer"
    refuse "$2" verify --import "$work/pinned" < "$work/importer"
    refuse 'missing or stale' verify --import "$work/provider" < "$work/importer"
}
repin 's/(refl)/(hyp 0)/' 'rejected portable proof'
repin 's/"body":"n"/"body":["literal","u32","0"]/' 'UNRESOLVED'
repin 's/"proofs":{.*},"verifier"/"proofs":{},"verifier"/' 'missing portable proof'
repin 's/21:portable\/sum_commutes/21:portable\/sum_commutex/' 'rejected portable proof'
repin 's/64:[a-f0-9]\{64\}/64:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/' 'rejected portable proof'
sed 's/consumer/portable/' "$work/client" | refuse 'namespace collision' verify --import "$work/provider"
sed 's/"body":"n"/"body":["literal","u32","0"]/' "$seed" | refuse 'UNRESOLVED' verify
sed 's/"body":"n"/"body":["if",["eq","n","n"],"n","missing"]/' "$seed" | refuse 'unbound' verify
sed 's/"body":"n"/"body":["call","identity",["n"]]/' "$seed" | refuse 'preceding' verify
sed 's/"body":"n"/"body":["at",["original.rs","3","17"],"missing"]/' "$seed" | refuse 'unbound' verify
grep -Fq '"at":["original.rs","3","17"]' "$work/error"
sed 's/"body":"n"/"body":["literal","bool","2"]/' "$seed" | refuse 'exceeds width' verify
sed 's/"body":"n"/"body":["literal","i32","-0"]/' "$seed" | refuse 'out-of-range' verify
sed 's/"body":"n"/"body":["add","n"]/' "$seed" | refuse 'wrong expression arity' verify
sed 's/"body":"n"/"body":["forall",[["z","Z"]],["eq","z","z"]]/' "$seed" | refuse 'quantifier in function' verify
sed 's/"body":"n"/"body":["literal","ptr","0"]/' "$seed" | refuse 'unknown or unsupported scalar' verify
sed 's/"branches",//;s/"body":"n"/"body":["and",["eq","n","n"],["eq","n","n"]]/' "$seed" |
    refuse 'missing frontend capability branches' verify
sed 's/"body":"n"/"body":["convert","u32",["literal","Z","0"]]/' "$seed" | refuse 'unsupported integer conversion' verify
sed 's/"body":"n"/"body":["add","n",["literal","i32","0"]]/' "$seed" | refuse 'incompatible operand' verify
sed 's/"body":"n"/"body":["literal","u32","4294967296"]/' "$seed" | refuse 'exceeds width' verify
sed 's/"body":"n"/"body":["literal","u32",1]/' "$seed" | refuse 'decimal values' verify
sed 's/"body":"n"/"body":["literal","N","-1"]/' "$seed" | refuse 'negative natural' verify
sed 's/"body":"n"/"body":["literal","i8","128"]/' "$seed" | refuse 'signed literal' verify
sed 's/"body":"n"/"body":["literal","u64","18446744073709551616"]/' "$seed" | refuse 'out-of-range' verify
sed 's/"body":"n"/"body":["literal","f32","4294967296"]/' "$seed" | refuse 'floating encoding' verify
sed 's/"body":"n"/"body":["convert","i32","n"]/' "$seed" | refuse 'result type mismatch' verify
sed 's/"body":"n"/"body":["div","n",["literal","u32","0"]]/' "$seed" | refuse 'UNRESOLVED' verify
sed 's/"body":"n"/"body":["if",["eq","n","n"],"n",["literal","i32","0"]]/' "$seed" | refuse 'continuations' verify
sed 's/"machine"/"unknown"/' "$seed" | refuse 'unknown or duplicate' verify
sed 's/"cppl-vir-1"/"cppl-vir-0"/' "$seed" | refuse 'unknown VIR version' verify
sed 's/"math",//' "$seed" | refuse 'missing frontend capability' verify
sed 's/"kind":"law"/"kind":"law","status":"PROVEN"/' "$seed" | refuse 'unexpected field' verify
sed 's/"machine"/"machine","machine"/' "$seed" | refuse 'duplicate capability' verify
sed 's/"memory","exceptions"/"machine","exceptions"/' "$seed" | refuse 'conflicting' verify
sed 's/"Amount":"Z"/"i32":"Z"/' "$seed" | refuse 'invalid scalar alias' verify
sed 's/"module":"portable"/"module":"bad\/name"/' "$seed" | refuse 'invalid identifier' verify
sed 's/"memory":"none"/"memory":"owned"/' "$seed" | refuse 'unsupported or incomplete' verify
sed 's/"ieee754-rne"/"real"/' "$seed" | refuse 'unsupported or incomplete' verify
sed 's/"x","Z"/"y","Z"/' "$seed" | refuse 'duplicate parameter' verify
sed 's/identity/sum_commutes/' "$seed" | refuse 'duplicate or excessive' verify
sed 's/"1","1"/"4294967296","1"/' "$seed" | refuse 'invalid source coordinate' verify
sed 's/"Z"/"i32"/g' "$seed" | refuse 'UNRESOLVED' verify
refuse duplicate verify < "$(dirname "$seed")/duplicate"
refuse 'empty' verify < /dev/null
printf '%131073s' ' ' | refuse 'too large' verify
printf '%s' '{"format":' | refuse 'error' verify
printf '%s' '{"format":"a\u0000"}' | refuse 'wire strings' verify
printf '%0130d' 0 | tr 0 '[' | refuse 'nested' verify
sums="$examples/sums.json"
"$tool" verify < "$sums" > "$work/sums.result"
grep -Fq '"name":"decisions/choose"' "$work/sums.result"
"$tool" evidence < "$sums" > "$work/sums.proof"
"$(dirname "$1")/cppl-recheck" "$work/sums.proof"
"$tool" bundle < "$sums" > "$work/sums.bundle"
"$tool" replay < "$work/sums.bundle" > "$work/sums.replay"
cmp "$work/sums.result" "$work/sums.replay"
"$tool" pack --select present_identity < "$sums" > "$work/sums.pack"
sed 's/"sums",//' "$sums" | refuse 'missing frontend capability sums' verify
sed 's/"some","n","n"/"some","n","other"/' "$sums" | refuse UNRESOLVED verify
sed 's/"some","n","n"/"some","x","x"/' "$sums" | refuse 'shadowed case binder' verify
sed 's/"none",null,"other"/"none",null,"n"/' "$sums" | refuse 'unbound variable' verify
sed 's/"none",null,"other"/"none","bad","bad"/' "$sums" | refuse 'wrong case binder' verify
sed 's/"make","Maybe","none",null/"make","Maybe","none",["literal","u32","0"]/' "$sums" |
    refuse 'wrong constructor payload' verify
sed 's/"make","Maybe","some","n"/"make","Maybe","some",["literal","bool","0"]/' "$sums" |
    refuse 'constructor payload type' verify
sed 's/"make","Maybe","some","n"/"literal","Maybe","1"/' "$sums" | refuse 'constructor' verify
sed 's/,\["valueless",null,\["literal","u32","0"\]\]//' "$sums" | refuse 'non-exhaustive' verify
sed 's/"alternative<1>","right"/"alternative<0>","right"/' "$sums" | refuse 'duplicate sum arm' verify
sed 's/"alternative<1>","right"/"alternative<2>","right"/' "$sums" | refuse 'unknown sum case' verify
sed 's/"alternatives":\["u32","u32"\]/"alternatives":["u32","u32","u32"]/' "$sums" |
    refuse 'non-exhaustive' verify
nested="$examples/nested.json"
"$tool" verify < "$nested" > "$work/nested.result"
grep -Fq '"name":"cycles/nested"' "$work/nested.result"
grep -Fq '"origin":"loop measure descent"' "$work/nested.result"
grep -Fq '"total":true' "$work/nested.result"
if grep -Fq '"total":false' "$work/nested.result"; then exit 1; fi
"$tool" canonical < "$nested" > "$work/nested.canonical"
"$tool" bundle < "$work/nested.canonical" > "$work/nested.bundle"
"$tool" replay < "$work/nested.bundle" > "$work/nested.replay"
cmp "$work/nested.result" "$work/nested.replay"
"$tool" evidence < "$nested" > "$work/nested.proof"
"$(dirname "$1")/cppl-recheck" "$work/nested.proof"
# Break exits on a true condition. It cannot inherit the false edge.
sed 's/"le","result",\["literal","u32","1"\]/"eq","result",["literal","u32","0"]/' "$nested" |
    refuse UNRESOLVED verify
# Both normal and break exits of the inner loop must preserve the outer state.
sed 's/"values":\[\["literal","u32","0"\]\]/"values":[["literal","u32","1"]]/' "$nested" |
    refuse UNRESOLVED verify
sed 's/"values":\[\["literal","u32","0"\]\]/"values":[["div","j",["literal","u32","0"]]]/' "$nested" |
    refuse UNRESOLVED verify
sed 's/\["sub","j",\["literal","u32","1"\]\]/"j"/' "$nested" | refuse UNRESOLVED verify
sed 's/\["sub","i",\["literal","u32","1"\]\]/"i"/' "$nested" | refuse UNRESOLVED verify
sed 's/"decreases":"j"/"decreases":null/' "$nested" | "$tool" verify > "$work/nested.partial"
grep -Fq '"total":false' "$work/nested.partial"
sed 's/,"loopControl"//' "$nested" | refuse 'missing frontend capability loopControl' verify
sed 's/"j","u32","i"/"i","u32","i"/' "$nested" | refuse 'shadowed loop state' verify
sed 's/"value":"last"/"value":"j"/' "$nested" | refuse 'unbound variable' verify
sed 's/"kind":"return","at":\["stop.src","6","3"\],"value":"k"/"kind":"continue","at":["stop.src","6","3"]/' "$nested" |
    refuse 'jump outside loop' verify
sed 's/"values":\[\["literal","u32","0"\]\]/"values":[]/' "$nested" | refuse 'jump state arity' verify
sed 's/"values":\[\["literal","u32","0"\]\]/"values":[["literal","bool","0"]]/' "$nested" |
    refuse 'jump state type mismatch' verify
loop="$examples/countdown.json"
"$tool" verify < "$loop" > "$work/loop-result"
grep -Fq '"origin":"loop invariant on entry"' "$work/loop-result"
grep -Fq '"origin":"loop invariant preservation"' "$work/loop-result"
grep -Fq '"origin":"loop measure descent"' "$work/loop-result"
grep -Fq '"total":true' "$work/loop-result"
"$tool" evidence < "$loop" > "$work/loop-evidence"
"$(dirname "$1")/cppl-recheck" "$work/loop-evidence"
refuse 'MEM-021' resources --evidence "$work/loop-evidence" < "$work/nothing.certificate"
sed 's/"decreases": "i"/"decreases": null/' "$loop" | "$tool" verify > "$work/partial"
grep -Fq '"total":false' "$work/partial"
sed 's/"loops",//' "$loop" | refuse 'missing frontend capability loops' verify
sed 's/"decreases": "i"/"decreases": "n"/' "$loop" | refuse 'UNRESOLVED' verify
sed 's/"le","i","n"/"lt","i","n"/' "$loop" | refuse 'UNRESOLVED' verify
sed 's/"previous"/"i"/' "$loop" | refuse 'duplicate loop state' verify
sed 's/"previous"/"n"/' "$loop" | refuse 'shadowed loop state' verify
sed 's/"previous","u32","n"/"previous","u32","i"/' "$loop" | refuse 'unbound variable' verify
sed 's/"n","i"/"n",["literal","u32","0"]/' "$loop" | "$tool" canonical > "$work/unused"
sed 's/"n","i"/"n",["eq","i","i"]/' "$loop" | refuse 'loop update type' verify
# Even a value the invariant and result never read must be defined when evaluated.
sed 's/"n","i"/"n",["div","i",["literal","u32","0"]]/' "$loop" | refuse 'UNRESOLVED' verify
sed 's/"previous","u32","n"/"previous","u32",["div","n",["literal","u32","0"]]/' "$loop" | refuse 'UNRESOLVED' verify
"$tool" canonical < "$2/vir/trust.json" > "$work/trust"
"$tool" verify < "$work/trust" > "$work/report"
grep -Fq '"status":"TRUSTED"' "$work/report"
grep -Fq '"floatingEnvironment":false,"assumptions":[{"name":"portable/promise"' "$work/report"
grep -Fq '"direct":false,"at":["algebra.cpp","1","1"]}],"dependencies":["portable/relative"]' "$work/report"
sed 's/"by":"[^"]*"/"by":null/g' "$work/trust" > "$work/unsupported"
refuse 'UNRESOLVED' verify < "$work/unsupported"
sed 's/"claim":\["eq","x","y"\]/"claim":["eq","x","x"]/g' "$work/unsupported" | refuse 'only laws' pack
"$tool" verify < "$2/vir/numbers.json" > "$work/report"
sed 's/1065353216/2143289344/g' "$2/vir/numbers.json" | refuse 'UNRESOLVED' verify
refuse 'origin.ts' verify < "$examples/rejected.json"
grep -Fq '"at":["origin.ts","14","6"]' "$work/error"
grep -Fq '"counterexample":[{' "$work/error"

if [[ ${4:-} == --standalone ]]; then
    grep -Fq '"sourceAdapters":[]' "$work/info"
    refuse 'unknown command' bind-c a.c spec.json model.json proof a.o < "$examples/minimum.c"
    refuse 'unknown command' ffi-c api.h "$examples/ffi.json" < "$examples/ffi.h"
    refuse 'unknown command' ffi-cpp api.hpp "$examples/ffi.json" < "$examples/ffi.h"
    refuse 'unknown command' lower-cppl original.cpp test < "$examples/algebra.cpp"
    exit 0
fi
grep -Fq '"sourceAdapters":["lower-c","lower-cpp","lower-cppl","archive-cppl","bind-c","bind-cpp","bind-cppl","ffi-c","ffi-cpp"]' "$work/info"
# The C++L source adapter still rejects this combination of loop and written proof.
sed -n '1,15p' "$2/verified_loops.cpp" > "$work/loop.cpp"
sed -n '6,21p' "$2/written_proof.cpp" >> "$work/loop.cpp"
"$tool" archive-cppl loop.cpp < "$work/loop.cpp" > "$work/loop.vir"
"$tool" inspect-archive < "$work/loop.vir" > "$work/summary"
grep -Fq '"laws":"1","proofs":"1"' "$work/summary"
refuse 'standalone scalar' lower-cppl loop.cpp loop < "$work/loop.cpp"

# Exercise C++L through recognition, Clang, elaboration and the same wire decoder.
printf '%s\n' 'verified unsigned identity(unsigned x) ensures (result == x) { return x; }' > "$work/id.cpp"
"$tool" lower-cppl original.cpp test < "$work/id.cpp" | "$tool" verify > "$work/report"
grep -Fq '"at":["original.cpp","1",' "$work/report"
"$1" -std=c++20 -fsyntax-only "$work/id.cpp" --cppl-emit-projection="$work/erased.cpp"
grep -Fq 'return x;' "$work/erased.cpp"
if grep -Eq 'verified|ensures' "$work/erased.cpp"; then exit 1; fi
"$tool" lower-cppl algebra.cpp algebra < "$examples/algebra.cpp" > "$work/algebra"
"$1" -std=c++20 -fsyntax-only "$examples/algebra.cpp" --cppl-emit-evidence="$work/original"
"$tool" export-goals algebra < "$work/original" > "$work/projected"
"$tool" prove-goals < "$work/projected" > "$work/independent"
grep -Fq 'algebra/sum_commutes' "$work/independent"
"$tool" pack --evidence "$work/original" < "$work/algebra" > "$work/closed"
sed "s/PACKAGE_DIGEST/$(digest "$work/closed")/" "$examples/discount.json" |
    "$tool" verify --import "$work/closed" > "$work/discount"
grep -Fq '"dependencies":["algebra/sum_commutes"]' "$work/discount"
grep -Fq "\"inputEvidence\":\"$(cmake -E sha256sum "$work/original" | cut -d' ' -f1)\"" "$work/closed"
sed 's/(refl)/(hyp 0)/' "$work/original" > "$work/forged-original"
refuse 'failed recheck' pack --evidence "$work/forged-original" < "$work/algebra"
sed 's/"add"/"sub"/g' "$work/algebra" | refuse 'rejected portable proof' pack --evidence "$work/original"
sed 's/sum_commutes/other/' "$work/algebra" | refuse 'missing portable proof' pack --evidence "$work/original"
refuse 'Law-only' pack --evidence "$work/original" < "$seed"
# Two providers expose the same Law. Only the qualified selection may
# supply this proof. Reversing CLI package order preserves the whole report.
sed -e "s/\"portable\":/\"algebra\":\"$(digest "$work/closed")\",\"portable\":/" \
    -e 's|portable/sum_commutes|algebra/sum_commutes|' "$work/client" > "$work/linked"
"$tool" verify --import "$work/provider" --import "$work/closed" < "$work/linked" > "$work/forward"
"$tool" verify --import "$work/closed" --import "$work/provider" < "$work/linked" > "$work/reverse"
cmp "$work/forward" "$work/reverse"
grep -Fq '"dependencies":["algebra/sum_commutes"]' "$work/forward"
grep -Fq '"dependencies":["portable/identity"]' "$work/forward"
sed "s/PACKAGE_DIGEST/$(digest "$work/closed")/" "$examples/minimum.json" > "$work/spec"
"$tool" lower-c --import "$work/closed" minimum.c "$work/spec" < "$examples/minimum.c" > "$work/native"
"$tool" verify --import "$work/closed" < "$work/native" > "$work/report"
grep -Fq 'portable algebra/sum_commutes' "$work/report"
grep -Fq '"name":"native/minimum"' "$work/report"
grep -Fq '"dependencies":["algebra/sum_commutes"]' "$work/report"
grep -Fq '"providers":[{"module":"algebra","frontend":"cppl"' "$work/report"
grep -Fq "\"inputEvidence\":\"$(cmake -E sha256sum "$work/original" | cut -d' ' -f1)\"" "$work/report"
sed 's/x < y/x > y/' "$examples/minimum.c" | "$tool" lower-c --import "$work/closed" minimum.c "$work/spec" > "$work/bad"
refuse UNRESOLVED verify --import "$work/closed" < "$work/bad"
sed 's/return x/return ++x/' "$examples/minimum.c" | refuse unsupported lower-c --import "$work/closed" minimum.c "$work/spec"
# Node is optional. When available, run the actual producer with both languages.
if command -v node >/dev/null && node -e 'process.exit(process.features.typescript ? 0 : 1)'; then
    node -e '
        const spec = JSON.parse(require("node:fs").readFileSync(0, "utf8"));
        console.log(JSON.stringify({...spec, imports: {}, obligations: []}));
    ' < "$examples/minimum.json" > "$work/standalone"
    "$tool" lower-c minimum.c "$work/standalone" < "$examples/minimum.c" | "$tool" pack > "$work/minimum"
    node "$examples/billing.ts" "$(digest "$work/closed")" "$(digest "$work/minimum")" > "$work/billing"
    packages=(--import "$work/closed" --import "$work/minimum")
    "$tool" verify "${packages[@]}" < "$work/billing" > "$work/report"
    grep -Fq '"dependencies":["native/minimum"]' "$work/report"
    grep -Fq '"dependencies":["algebra/sum_commutes"]' "$work/report"
    "$tool" evidence "${packages[@]}" < "$work/billing" > "$work/combined"
    "$(dirname "$1")/cppl-recheck" "$work/combined"
fi
"$tool" lower-cpp decl.cpp "$examples/decl.json" < "$examples/decl.cpp" > "$work/foreign"
"$tool" verify < "$work/foreign" > "$work/report"
grep -Fq '"implementation":"UNVERIFIED","contract":"TRUSTED"' "$work/report"
grep -Fq '"implementation":"UNVERIFIED","contract":"UNVERIFIED"' "$work/report"
grep -Fq '"claims":[]' "$work/report"
refuse 'without foreign' pack < "$work/foreign"
refuse 'standalone VIR' archive < "$work/foreign"
sed 's/"abi":"C++"/"abi":"unspecified"/' "$work/foreign" | refuse 'unknown foreign ABI' verify
# Reporting a trusted contract must never make that implementation callable.
sed -e 's/"machine"/"calls","machine"/' -e 's/"memory","calls"/"memory"/' \
    -e 's/}],"format"/},{"kind":"function","name":"call","at":["x","1","1"],"params":[["n","i32"]],"returns":"i32","requires":[],"ensures":["eq","n","n"],"body":["call","read_price",["n"]]}],"format"/' \
    "$work/foreign" | refuse 'preceding checked body' verify
sed 's/"trusted"/"verified"/' "$examples/decl.json" > "$work/bad-contract"
refuse 'external contract status' lower-cpp decl.cpp "$work/bad-contract" < "$examples/decl.cpp"
sed 's/int item/volatile int item/' "$examples/decl.cpp" | refuse 'volatile' lower-c decl.c "$examples/decl.json"
sed 's/int item/int *item/' "$examples/decl.cpp" | refuse 'by-value' lower-c decl.c "$examples/decl.json"
sed 's/read_price/other/' "$examples/decl.cpp" | refuse 'does not match' lower-c decl.c "$examples/decl.json"
sed 's/int item/int item = 0/' "$examples/decl.cpp" | refuse 'defaults' lower-cpp decl.cpp "$examples/decl.json"
printf '#include <stdint.h>\n' | refuse 'preprocessing' lower-c decl.c "$examples/decl.json"
