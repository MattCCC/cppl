#!/usr/bin/env bash
# Each archived certificate still gets its own independent kernel process.
# Amortize shell setup and check the complete inventory in one pass.
set -euo pipefail
export LC_ALL=C
[[ $# == 2 ]] || { echo 'recheck-batches.sh PROOFS RECHECK' >&2; exit 2; }
proofs=$(realpath -e "$1")
checker=$(realpath -e "$2")
jobs=${CPPL_MATH_RECHECK_JOBS:-2}
[[ $jobs =~ ^[1-8]$ ]]
cd "$proofs"
shopt -s nullglob
batches=(*)
(( ${#batches[@]} > 0 ))
for batch in "${batches[@]}"; do
    [[ $batch =~ ^[a-f0-9]{64}$ && -d $batch && ! -L $batch && -s $batch/names && -s $batch/batch.ev ]]
done
printf '%s\0' "${batches[@]}" | xargs -0 -P "$jobs" -n 16 bash -euc '
    checker=$1
    shift
    for batch do
        cd "$batch"
        "$checker" batch.ev > independent
        cd ..
    done
' recheck "$checker"
printf '%s\n' "${batches[@]}" | awk -F "'" '
    function fail(msg) {print "Invalid replay in " $0 ": " msg > "/dev/stderr";exit 2}
    {
        names=$0 "/names"
        report=$0 "/independent"
        n=0
        summary=0
        prev=""
        while((rc=getline name < names)>0){
            if(name !~ /^math_[[:alnum:]_]+$/ || name<=prev)fail("invalid or duplicate expected name")
            wanted[name]=1
            prev=name
            n++
        }
        close(names)
        if(rc<0 || !n)fail("missing names")
        prefix="cppl-recheck: " n " proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of " n " obligations,"
        while((rc=getline line < report)>0){
            if(summary)fail("extra checker output")
            if(index(line,prefix)==1){summary=1;continue}
            if(split(line,fields)!=3 || fields[1]!~/^PROVEN obligation [^[:space:]]+: law proposition $/ ||
               !(fields[2] in wanted))fail("unmatched obligation")
            delete wanted[fields[2]]
        }
        close(report)
        if(rc<0 || !summary || length(wanted))fail("missing successful replay")
    }
    END {if(!NR)exit 2}'
