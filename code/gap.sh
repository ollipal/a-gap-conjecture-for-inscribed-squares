#!/bin/sh
# Proved enclosures of the gap g (see rust/src/bin/gapx.rs) for the collected polygons.
#   cargo build --release --manifest-path rust/Cargo.toml && ./gap.sh [jobs=4]
# One report per polygon in results/gap/, then results/gap/TABLE.md and table.tex.
# Sources: the collection data/polygons.txt (a copy of quasicircles/data/polygons.txt of the
# repository of [small]; polygons with at most 60 corners), H(135) and H(1000) from data/hub16.txt,
# and the 40-gon results/gap/best_gap_40.poly found by search.
set -e
cd "$(dirname "$0")"
POLYGONS=${POLYGONS:-data/polygons.txt}   # relative to the directory code/; both can be overridden
HUB16=${HUB16:-data/hub16.txt}
E=rust/target/release/gapx
OUT=results/gap
mkdir -p $OUT
LIST=$OUT/polygons.list
: > $LIST
grep -v '^#' $POLYGONS | grep '|' | while IFS='|' read -r name poly; do
  n=$(printf '%s' "$poly" | tr ';' '\n' | grep -c .)
  [ "$n" -le 60 ] && printf '%s\t%s\n' "$name" "$poly" >> $LIST
done
for m in 135 1000; do
  poly=$(grep -v '^#' $HUB16 | awk -v m=$m 'NF==4{printf "%s%d,%d", (c++?";":""), m*$1+$3, m*$2+$4}')
  printf 'H(%s)\t%s\n' "$m" "$poly" >> $LIST
done
printf 'rectangle 10 x 1\t0,0;10,0;10,1;0,1\n' >> $LIST
[ -f $OUT/best_gap_40.poly ] && printf 'search 40-gon\t%s\n' "$(cat $OUT/best_gap_40.poly)" >> $LIST
cat $LIST | xargs -P "${1:-4}" -d '\n' -n 1 sh -c '
  name=$(printf "%s" "$1" | cut -f1); poly=$(printf "%s" "$1" | cut -f2)
  slug=$(printf "%s" "$name" | tr -c "A-Za-z0-9._-" "_")
  for tol in "1/10000" "1/1000" "1/100"; do
    if timeout 1500 '"$E"' "$poly" --name "$name" --rho-eps $tol > '"$OUT"'/$slug.txt 2>&1; then break; fi
  done
' _
grep -h '^ROW' $OUT/*.txt | sort -t "$(printf '\t')" -k10 -g > $OUT/rows.tsv
grep -L '^ROW' $OUT/*.txt | grep -v 'TABLE\|rows\|polygons.list' > $OUT/failed.list || true
echo "rows $(wc -l < $OUT/rows.tsv), failed $(wc -l < $OUT/failed.list)"
