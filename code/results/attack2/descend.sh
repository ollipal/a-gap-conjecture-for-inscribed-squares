#!/bin/sh
# descend.sh START_POLY ROUNDS COUNT AMP0 TAG : greedy descent of the float S/g by random perturbations
B=${B:-$(cd "$(dirname "$0")/../.." && pwd)/rust/target/release}   # the binaries of this repository
cur="$1"; amp="$4"; best=999
for r in $(seq 1 "$2"); do
  $B/attack2 perturb "$cur" "$3" "$amp" "$r" 2>/dev/null | tr '\n' '\0' | xargs -0 -P 12 -n 1 ./eval_one.sh 2>/dev/null | awk -F'\t' '$3!="FAIL"' | sort -t"$(printf '\t')" -k10 -g | head -1 > .best_$5
  val=$(cut -f10 .best_$5)
  if [ -n "$val" ] && [ "$(echo "$val < $best" | bc -l)" = 1 ]; then best=$val; cur=$(cut -f11 .best_$5); else amp=$(echo "$amp * 0.7" | bc -l); fi
  echo "round $r amp $amp best $best"
done
echo "FINAL $best $cur"
