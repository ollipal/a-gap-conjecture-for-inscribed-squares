#!/bin/sh
# one line per rechecked polygon of recheck_RUN.txt
awk -F'\t' '/^RECHECK/{ if (hdr) print hdr; split($0,a," "); hdr=a[4]" "a[6]" "$0; sub(/.*: /,"",hdr); hdr=a[4]" "a[6]" | "hdr; next }
/class test/{ hdr=hdr (($0 ~ /passes/)?" | class passes":" | CLASS FAILS") }
/rho\(M\) in/{ hdr=hdr (($0 ~ /overlap/)?", rho overlap":", RHO(P)>RHO(M)") }
/in the open door/{ hdr=hdr (($0 ~ /: true$/)?", corner in door":", CORNER NOT IN DOOR") }
/CARRIER forward/{ match($0,/corners on walls of M [0-9]/); cf=substr($0,RSTART+22,1); match($0,/side\/rho [0-9.]+/); sf=substr($0,RSTART+9,RLENGTH-9) }
/CARRIER backward/{ match($0,/corners on walls of M [0-9]/); cb=substr($0,RSTART+22,1); match($0,/side\/rho [0-9.]+/); sb=substr($0,RSTART+9,RLENGTH-9) }
$1=="ROW"{ hdr=hdr sprintf(" | n %s squares %s families %s cyclic %s big %s large %s/%s undecided %s | phi_f >= %s phi_b >= %s | carrier f: side %s, %s on M; b: side %s, %s on M | %s", $3,$4,$5,$6,$7,$10,$11,$12+$13+$8,$14,$15,sf,cf,sb,cb,$22) }
/^rlarge:/{ hdr=hdr " | " $0 }
/^Lf/{ split($0,b," "); hdr=hdr sprintf(" max theta/rho_lo %.5f/%.5f", b[2]+1, b[4]+1) }
/^inscribed squares/ && !/sliding families [0-9]+ \(/{ split($0,c," "); hdr=hdr " | rlarge squares " c[3] " families " c[6] }
END{ if (hdr) print hdr }' "$1"
