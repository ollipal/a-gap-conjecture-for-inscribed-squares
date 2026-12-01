#!/bin/bash
# usage: run.sh <name> "<polygon>"   (from the directory code/); writes results/zset/<name>_{fwd,rev}.txt
R=results/zset
nm="$1"; P="$2"
rho=$(rust/target/release/search gap "$P" 2>/dev/null | grep -o "rho [0-9.e+-]*" | head -1 | cut -d' ' -f2)
for d in fwd rev; do
  f=$([ $d = rev ] && echo rev)
  timeout ${TMO:-600} rust/target/release/zset "$P" $rho $f seeds=${SEEDS:-40000} > $R/${nm}_$d.txt 2>&1
  echo "== $nm $d rho $rho | arcs $(grep -c '^Z-arc' $R/${nm}_$d.txt) | $(grep '^# labelled' $R/${nm}_$d.txt | cut -c31-) | $(grep '^# saturation: max' $R/${nm}_$d.txt | cut -c15-) | $(grep '^# pair' $R/${nm}_$d.txt | cut -c38-) | $(grep RESULT $R/${nm}_$d.txt | cut -c8-)"
done
