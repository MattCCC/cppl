#!/usr/bin/env bash
# Run in a private render directory. Every mutation must be refused.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
awk -F '\t' '
    $3~/^U?Int8\./ {
        original=$5
        for(i=1;i<=7;i++){
            $5=original
            if (i==1) $5=$5 " v:0"
            if (i==2 && !sub(/v:[0-9]+/,"v:999",$5))continue
            if (i==3 && !sub(/c:inst(Add|Sub|Mul|Div|Mod|Complement)U?Int8 /,"c:instAddUInt16 ",$5))continue
            if (i==4 && !sub(/c:U?Int8 /,"c:Int16 ",$5))continue
            if (i==5 && !sub(/c:U?Int8.instOfNat n:[0-9]+/,"c:Int8.instOfNat n:987654",$5))continue
            if (i==6 && !sub(/c:Int8.ofIntLE v:[0-9]+ v:[0-9]+/,"c:Int8.ofIntLE v:0 v:0",$5))continue
            if (i==7 && !sub(/c:instLTUInt8 /,"c:instLTInt8 ",$5))continue
            used[i]++
            print
        }
    }
    END {for(i=1;i<=7;i++)if(!used[i])exit 1}
' OFS='\t' bitvec.ir > words.invalid
awk -v rejected=words.refused -f "$here/word.awk" words.invalid > words.accepted
test ! -s words.accepted
test "$(wc -l < words.refused)" = "$(wc -l < words.invalid)"
