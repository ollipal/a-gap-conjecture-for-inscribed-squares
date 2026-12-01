#!/bin/bash
# Batch 3: greedy iteration (up to 6 rounds) of deep pockets under the corners of the single
# non-small square of the `repel push` end polygons (side about 2.2 rho, incentre on a side) and of g52.
# Candidates ranked by the number of rho-large cyclic squares first, then by L.
cd "$(dirname "$0")/../.."   # the directory code/
R=results; B=rust/target/release/pockets
for nm in push_fwd_s0 push_fwd_s3 push_rev_s2 push_fwd_s2; do
  P=$(grep "^$nm|" $R/pockets2/starts_push.txt | cut -d'|' -f2)
  taskset -c 0-7 timeout 170 $B deep "$P" $nm 6 8 > $R/pockets2/deep3_$nm.txt 2>&1
done
P=$(grep "^g52|" $R/pockets2/starts.txt | cut -d'|' -f2)
taskset -c 0-7 timeout 170 $B deep "$P" g52 6 8 > $R/pockets2/deep3_g52.txt 2>&1
