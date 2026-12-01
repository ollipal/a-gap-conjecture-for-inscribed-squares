#!/bin/bash
# one collection line "name|polygon": both directions, one summary line each
line="$1"; nm="${line%%|*}"; P="${line#*|}"; R=results/zset
n=$(echo "$P" | tr ';' '\n' | grep -c .)
[ "$n" -gt 46 ] && { echo "SKIP|$nm|n=$n"; exit; }
rho=$(timeout 60 rust/target/release/search gap "$P" 2>/dev/null | grep -o "rho [0-9.e+-]*" | head -1 | cut -d' ' -f2)
[ -z "$rho" ] && { echo "NORHO|$nm"; exit; }
for f in "" rev; do
  o=$(timeout ${TMO:-120} rust/target/release/zset "$P" $rho $f seeds=${SEEDS:-20000} 2>&1)
  lab=$(echo "$o" | grep '^# labelled' | sed 's/.*M: \([0-9]*\) distinct.*so \([0-9]*\) lab.*/\1\/\2/')
  sat=$(echo "$o" | grep '^# saturation: max' | sed 's/.*first exit \([0-9.]*\); of the saturated loop \([0-9.]*\); its reach\/rho \([0-9.]*\); reaches the top: \(.*\)/\1|\2|\3|\4/')
  low=$(echo "$o" | grep '^# saturation: arcs' | tr -cd ',' | wc -c)
  res=$(echo "$o" | grep -c 'RESULT admissible')
  slack=$(echo "$o" | grep '^# pair' | grep -o 'slack [-0-9.]*' | cut -d' ' -f2)
  echo "ROW|$nm|n=$n|${f:-fwd}|lab=$lab|$sat|lowcommas=$low|slack=$slack|ok=$res"
done
