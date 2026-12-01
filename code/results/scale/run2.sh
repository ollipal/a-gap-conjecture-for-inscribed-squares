#!/bin/bash
# Exact bridge counts (bridgex) at the radius r = 0.999 * g_float and at r = min(2 g, 0.999 rho),
# both orientations.  g_float and rho_float are read from raw/<id>.gap (search gap, FLOATING POINT);
# the radius actually used is printed by bridgex and r <= rho is certified there.
T=${T:-$(cd "$(dirname "$0")/../.." && pwd)/rust/target/release}   # the binaries of this repository
D=$(dirname "$0")
one(){ i="$1"; line=$(sed -n "$((i+1))p" $D/polys_nohdr.txt); name="${line%%|*}"; id=$(echo "$name" | tr -c 'A-Za-z0-9\n' '_')
  g=$(grep -o " g [0-9.]*" $D/raw/$id.gap 2>/dev/null | tail -1 | awk '{print $2}'); rho=$(grep -o " rho [0-9.]*" $D/raw/$id.gap 2>/dev/null | tail -1 | awk '{print $2}')
  [ -z "$g" ] && { echo "NOGAP	$name"; return; }
  f1=$(awk -v g=$g -v r=$rho 'BEGIN{printf "%.10f", 0.999*g/r}'); f2=$(awk -v g=$g -v r=$rho 'BEGIN{x=2*g/r; if(x>0.999)x=0.999; printf "%.10f", x}')
  for f in $f1 $f2; do timeout 240 $T/bridgex $D/polys_nohdr.txt $i $f 2>&1 | grep "^ROW" > $D/raw/$id.bx_$f || echo "TIMEOUT	$name	$f"; done
}
export -f one; export T D
n=$(grep -c "" $D/polys_nohdr.txt); seq 0 $((n-1)) | xargs -P 8 -I{} bash -c 'one {}'
