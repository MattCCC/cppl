# Select unmodified C++L statements only. The D1 references control
# ordering, never evidence. Keep one reason per candidate, including holds.
BEGIN { FS=OFS="\t" }
function stop(reason) { print reason,FILENAME,FNR > "/dev/stderr"; bad=1; exit 2 }
function reason(k,short,old,law,part) {
    if (old=="published" || old=="unchanged") return old
    if (!(k in first) || !(k in second)) stop("missing decision")
    if (first[k]!="review") return first[k]
    if (second[k]!="review") return second[k]
    # The finite-witness prover changed. Do not retry every unrelated
    # diagnostic or burn the same timeout budget on unchanged searches.
    if (old=="kernel-rejection" && index(law,"exists (@N ") && index(law," < ")) return "witness"
    if (old!="review" && old!="decode" && old!="translate" && old!="new") return "prior-" old
    # Avoid counting families of width instantiations and encodings of
    # propositional constants as new mathematical results.
    if (part=="bitvec") return "machine-instance"
    if (short~/^GenericBool[.]/ || part=="boolean") return "boolean-instance"
    if (short~/^MC[.]add[0-9]+n$/ || short~/[.]eq_[0-9]+$/) return "numeral-instance"
    if (short~/(^|[._])(nil|empty|none)(_|$)/ && law!~/ expects /) return "empty-instance"
    if (law~/[ (](false|true)([ )]|$)/ && law!~/ expects / && law!~/@Bool/) return "constant-observation"
    if (old=="review") return "unpublished"
    return "new"
}
FILENAME==ARGV[1] {
    if (NF!=7 || ($2,$3) in live) stop("invalid library")
    live[$2,$3];next
}
FILENAME==ARGV[2] {
    if (NF!=5 || ($1,$2) in names)stop("invalid origin")
    names[$1,$2]=$3;partition[$1,$2]=$4;stage[$1,$2]=$5
    requested[$1=="lean"?"lean":"rocq",$3]=$1 SUBSEP $2
    next
}
FILENAME==ARGV[3] || FILENAME==ARGV[4] {
    if (NF!=4 || !(($1,$2) in names) || seen[FILENAME,$1,$2]++)stop("invalid comparison")
    if (FILENAME==ARGV[3])first[$1,$2]=$3
    else second[$1,$2]=$3
    next
}
FILENAME!=ARGV[ARGC-1] {
    if (NF!=7 || $1!="D1")stop("invalid declaration")
    if (!(($2,$3) in requested))next
    k=requested[$2,$3]
    if (found[k]++)stop("repeated declaration")
    n=split($7,edges,",")
    for(i=1;i<=n;i++)if(edges[i]!="-"){
        count[k]++
        if(($2,edges[i]) in live) {
            support[k]++
            print $2,$3,edges[i] > "references.tsv"
        }
    }
    next
}
{
    k=$1 SUBSEP $2
    if (NF!=3 || !found[k] || !(k in names))stop("wrong candidate")
    old=stage[k]
    result=reason(k,$2,old,$3,partition[k])
    print $1,$2,names[k],partition[k],old,result,support[k]+0,count[k]+0 > "plan.tsv"
    if(result=="new" || result=="unpublished" || result=="witness") {
        # More published direct references first. Use the complete key
        # as the final tiebreaker, independent of the worker count.
        print (result=="witness"?2:result=="new"?0:1),-support[k],length($3),$0
    }
    delete names[k]
}
END{if(!bad && length(names))stop("unaccounted candidates")}
