#!/bin/bash
# Batch 1: one round of deep pockets under each corner of the single large square of each start.
cd "$(dirname "$0")/../.."   # the directory code/
R=results; B=rust/target/release/pockets
P85=$(cat $R/greedy/best_r.poly); P52=$(cat $R/rlarge/best_C1.poly)
PG=$(grep "^sharp_g24_best|" data/polygons.txt | cut -d'|' -f2)
PU=$(sed -n 21p $R/pockets/starts_ratio.txt | cut -d'|' -f2)
PS=$(awk -F'\t' '$2=="snail_t2.25_w0.1_s2"{print $5}' $R/pockets/screen_snail.txt)
printf 'g85|%s\ng52|%s\ng24|%s\nunbal_r5|%s\nsnail|%s\n' "$P85" "$P52" "$PG" "$PU" "$PS" > $R/pockets2/starts.txt
taskset -c 0-7 $B deepscan "$PG" g24 14 > $R/pockets2/scan_g24.txt 2>&1
taskset -c 0-7 $B deepscan "$PU" unbal_r5 14 > $R/pockets2/scan_unbal_r5.txt 2>&1
taskset -c 0-7 $B deepscan "$P52" g52 14 > $R/pockets2/scan_g52.txt 2>&1
taskset -c 0-7 timeout 700 $B deepscan "$P85" g85 10 > $R/pockets2/scan_g85.txt 2>&1
