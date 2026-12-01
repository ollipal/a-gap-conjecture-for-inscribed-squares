#!/bin/bash
# Batch 4: pockets of one kind under all four corners of the single large square at once.
cd "$(dirname "$0")/../.."   # the directory code/
R=results; B=rust/target/release/pockets
for nm in push_fwd_s0 push_fwd_s3 push_rev_s2; do P=$(grep "^$nm|" $R/pockets2/starts_push.txt | cut -d'|' -f2); taskset -c 0-7 timeout 150 $B all4 "$P" $nm > $R/pockets2/all4_$nm.txt 2>&1; done
for nm in g52 g24 unbal_r5; do P=$(grep "^$nm|" $R/pockets2/starts.txt | cut -d'|' -f2); taskset -c 0-7 timeout 120 $B all4 "$P" $nm > $R/pockets2/all4_$nm.txt 2>&1; done
