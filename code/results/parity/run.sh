#!/bin/sh
# Parity of r-large uncrossed squares for every polygon of polygons.txt (name|x,y;x,y;...).
# g and rho are floating point, from `search gap` (200 samples per edge); everything else is exact.
#   cargo build --release --manifest-path rust/Cargo.toml && results/parity/run.sh [jobs=12]
cd "$(dirname "$0")"
BIN=../../rust/target/release
grep '|' polygons.txt | xargs -P "${1:-12}" -d '\n' -n 1 sh -c '
  name=$(printf "%s" "$1" | cut -d"|" -f1); poly=$(printf "%s" "$1" | cut -d"|" -f2)
  slug=$(printf "%s" "$name" | tr -c "A-Za-z0-9._-" "_")
  gl=$('"$BIN"'/search gap "$poly" 2>/dev/null)
  g=$(printf "%s" "$gl" | sed -n "s/.* g \([0-9.]*\) .*/\1/p"); rho=$(printf "%s" "$gl" | sed -n "s/.*  rho \([0-9.]*\)  g .*/\1/p")
  '"$BIN"'/parity "$poly" "$name" $g $rho > reports/$slug.txt 2>&1
' _
grep -h "^SUMMARY" reports/*.txt > summary.raw
echo "wrote $(ls reports | wc -l) reports"
