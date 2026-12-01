#!/bin/bash
# certified arc tracing: listed polygons, then collection polygons with at most 20 vertices
cd "$(dirname "$0")/../.."   # the directory code/
R=results/ztrace
for i in 12 3 4 5 6 8 7 9 10 11; do
  timeout 2400 rust/target/release/ztrace $R/polys.txt $i --threads 3 > $R/log_$i.txt 2>&1 || echo "polys.txt index $i: timeout or failure" >> $R/progress.txt
done
C=data/polygons.txt
k=0
grep -v '^#' $C | grep '|' | while IFS= read -r line; do
  nv=$(echo "$line" | cut -d'|' -f2 | tr ';' '\n' | grep -c ,)
  if [ "$nv" -le 20 ]; then
    timeout 900 rust/target/release/ztrace $C $k --threads 3 --out $R/collection > $R/collection_log_$k.txt 2>&1 || echo "collection index $k: timeout or failure" >> $R/collection/progress.txt
  fi
  k=$((k+1))
done
echo done > $R/DONE
