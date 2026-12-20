BEGIN {
    split("Int8 UInt8 Int16 UInt16 Int32 UInt32 Int64 UInt64",types," ")
    for(i in types){
        t=types[i]
        for(op in wop)print t,op,warith("x","y",op,t)
        for(j in types)print t,types[j],wcast("x",t,types[j])
    }
    exit
}
