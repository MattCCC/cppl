# Rebuild the comparison view which existed when the earlier release
# was selected. The recovery manifest lists exact short IDs, not prefixes.
BEGIN { FS=OFS="\t" }
FILENAME!=ARGV[ARGC-1] {
    if (NF!=4 || $2 in added) exit 2
    added[$2]
    next
}
NF!=2 {exit 2}
$1 in added {delete added[$1]; next}
$2 ~ /^law math_Lean(Esc)?_/ {next}
schema && $2 ~ /^law math_Rocq_/ {next}
{print}
END {if (length(added)) exit 2}
