#!/bin/sh
# Regenerates results/action/exact2 (run from the directory code/; single thread, sequential; rho enclosed with eps 1/10000).
R=results/action/exact2
B=rust/target/release/actionx
H=rust/target/release/handover
$B wvalidate > $R/validation.txt
: > $R/wrows.tsv
cat $R/polygons_old16.txt $R/polygons_new.txt | while IFS='|' read -r name poly; do
  f=$R/reports/$(echo "$name" | tr -c 'A-Za-z0-9\n' '_').txt
  $B w "$name" "$poly" 1/10000 > "$f"
  grep -E '^(WROW|WPOLY|ERROR)' "$f" >> $R/wrows.tsv
done
$B wsum $R/wrows.tsv > $R/summary.txt
# handover family: P(40), room 0 scaled by k
: > $R/family_rows.tsv
for k in 1 101/100 27/25 5/4 3/2 2 5/2 3 16/5 17/5 87/25 88/25 89/25 18/5 19/5 4 9/2 117/25 119/25 143/25; do
  poly=$($H poly P 40 0 $k)
  name="P40_room0_k=$k"
  f=$R/reports/family_$(echo "$k" | tr '/' '_').txt
  $B w "$name" "$poly" 1/10000 > "$f"
  grep -E '^(WROW|WPOLY|ERROR)' "$f" >> $R/family_rows.tsv
done
$B wsum $R/family_rows.tsv > $R/family_summary.txt
