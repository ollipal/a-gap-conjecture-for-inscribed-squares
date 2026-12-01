#!/bin/bash
# Spiral truncations: polygons from spiralgen (FLOAT proposals, 6 decimals, re-read as exact rationals).
cd "$(dirname "$0")/../.."
B=${SLOPE:-rust/target/release/slope}
O=results/slope/spiral
for f in $O/*.poly; do n=$(basename $f .poly); (timeout 840 $B --k ${K:-6} --file $f --name $n > $O/$n.txt 2>&1 || echo "TIMEOUT or ERROR (exit $?)" >> $O/$n.txt) & done
wait
