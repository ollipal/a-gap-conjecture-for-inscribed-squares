#!/bin/bash
# Batch 2: as batch 1, with horns aimed along the line on which the corner moves when the other
# three corners stay on their walls, and mouths shifted along the wall when the corner is near its end.
cd "$(dirname "$0")/../.."   # the directory code/
R=results; B=rust/target/release/pockets
for nm in g24 g52 unbal_r5 g85; do
  P=$(grep "^$nm|" $R/pockets2/starts.txt | cut -d'|' -f2)
  taskset -c 0-7 timeout 420 $B deepscan "$P" $nm 14 > $R/pockets2/scan2_$nm.txt 2>&1
done
