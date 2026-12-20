# Preserve scheduling and final disposition independently. Any missing
# intermediate decision is a hard error, including for unsuccessful runs.
BEGIN { FS=OFS="\t"; printf "" > "accepted.tsv" }
function stop() { print "inconsistent batch",FILENAME,FNR > "/dev/stderr"; bad=1; exit 2 }
{ k=$1 SUBSEP $2 }
FILENAME==ARGV[1] {
    if (NF!=4 || ($4!="kernel-rejection" && $4!="resource-limit" && $4!="replayed"))stop()
    if ($3=="slow") {
        if (phase[k]!="fresh-run" || outcome[k]!="resource-limit")stop()
    } else {
        if (k in phase || ($3!="fresh-run" && $3!="witness-run"))stop()
        phase[k]=$3
    }
    outcome[k]=$4;next
}
FILENAME==ARGV[2] || FILENAME==ARGV[3] {
    if (outcome[k]!="replayed")stop()
    if (FILENAME==ARGV[2]) {
        if (NF!=3 || $3!="specialization")stop()
    } else {
        if (NF!=5 || $3=="replayed")stop()
        matchId[k]=$4;hash[k]=$5
    }
    outcome[k]=$3;next
}
FILENAME==ARGV[4] {
    if (NF!=3 || outcome[k]!="candidate" || ($3!="contradictory" && $3!="probe-limit"))stop()
    outcome[k]=$3;next
}
FILENAME==ARGV[5] {
    if (NF!=4 || k in text || (k in hash && hash[k]!=$4))stop()
    text[k]=$4;next
}
{
    if (NF!=8 || !(k in text))stop()
    expected=($6=="new" || $6=="unpublished" || $6=="witness")
    if (expected!=(k in phase) || outcome[k]=="replayed")stop()
    if (expected && (phase[k]=="witness-run")!=($6=="witness"))stop()
    result=expected?outcome[k]:$6
    if (result=="candidate") {
        if (!(k in hash))stop()
        print $3,$2,$1,text[k] > "accepted.tsv"
        result="selected"
    }
    print $0,result,(k in matchId?matchId[k]:"-")
    delete text[k];delete outcome[k]
}
END { if(!bad && (length(text) || length(outcome)))stop() }
