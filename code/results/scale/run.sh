#!/bin/bash
# Scale study: for each polygon of polys.txt (name|poly) compute exact squares/thresholds
# (rlarge check: exact squares, proved inradius, exact thresholds) and the gap g and g_g
# (search gap: FLOATING POINT, 400 samples per edge).  One row per polygon in rows.tsv.
T=${T:-$(cd "$(dirname "$0")/../.." && pwd)/rust/target/release}   # the binaries of this repository
D=$(dirname "$0"); mkdir -p $D/raw
one(){ line="$1"; name="${line%%|*}"; poly="${line#*|}"; id=$(echo "$name" | tr -c 'A-Za-z0-9\n' '_')
  timeout 300 $T/rlarge check "$poly" "$id" > $D/raw/$id.rl 2>&1
  timeout 300 $T/search gap "$poly" > $D/raw/$id.gap 2>&1
  g=$(grep -o " g [0-9.]*" $D/raw/$id.gap | tail -1 | awk '{print $2}')
  if [ -n "$g" ]; then timeout 300 $T/search gap "$poly" $g > $D/raw/$id.gg 2>&1; fi
}
export -f one; export T D
grep -v "^#" $D/polys.txt | xargs -d '\n' -P 8 -I{} bash -c 'one "$@"' _ {}
