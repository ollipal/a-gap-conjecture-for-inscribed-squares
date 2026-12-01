#!/bin/bash
# Exact actions, largeness and winding W of all squares of the spiral polygons (actionx w, exact).
cd "$(dirname "$0")/../.."
B=${ACTIONX:-rust/target/release/actionx}
O=results/slope/spiral
for f in $O/*.poly; do n=$(basename $f .poly); (timeout 840 $B w $n "$(cat $f)" 1/10000 > $O/${n}_actions.txt 2>&1 || echo "TIMEOUT or ERROR (exit $?)" >> $O/${n}_actions.txt) & done
wait
