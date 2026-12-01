#!/bin/bash
# usage: step.sh PREV NEXT secs   (run from the directory code/)
# 1. exact check (rlarge check) of the six end polygons of run PREV;  2. run NEXT continues each chain in its own mode and variant.
D=results/nsmall/chain69; B=rust/target/release; P=$1; N=$2; S=$3
for v in v1 v2; do for m in sum fwd bwd; do
  poly=$(grep ":$m" $D/${P}_$v/progress.txt | tail -1 | cut -f5)
  echo "$poly" > $D/${P}_${v}_$m.poly
  $B/rlarge check "$poly" ${P}_${v}_$m > $D/check_${P}_${v}_$m.txt
  if [ -n "$N" ]; then echo "mix_69_$N|$poly" > $D/starts_${N}_${v}_$m.txt; fi
done; done
if [ -n "$N" ]; then
  for m in sum fwd bwd; do
    ( time $B/nsmall run $D/starts_${N}_v1_$m.txt $D/${N}_v1 $S 1 $m 1 90 >> $D/${N}_v1.stdout.txt ) 2>> $D/${N}_v1.time.txt &
    ( time NS_VARIANT=2 $B/nsmall run $D/starts_${N}_v2_$m.txt $D/${N}_v2 $S 1 $m 1 90 >> $D/${N}_v2.stdout.txt ) 2>> $D/${N}_v2.time.txt &
  done; wait
  cat $D/${N}_v1.stdout.txt $D/${N}_v2.stdout.txt | grep count
fi
