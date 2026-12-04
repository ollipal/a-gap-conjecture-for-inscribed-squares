#!/bin/bash
# Round 3: repair i = 8 near misses (penalty anneal, floor i >= 8); violators checked exactly.
cd "$(dirname "$0")/../.."  # the directory code/
D=results/tvcells; END=$(( $(date +%s) + ${MINUTES:-30} * 60 ))
worker() { w=$1; r=0
  while [ $(date +%s) -lt $END ]; do r=$((r+1))
    st=$(ls $D/seeds8/*.txt | shuf -n1); lam=$(shuf -n1 -e 1 2 5 10); t=$(shuf -n1 -e 2 5 10 20); it=$(shuf -n1 -e 2000000 5000000)
    o=$D/runs/r3/w${w}_r${r}.txt
    res=$(rust/target/release/tvrooms anneal $st $it $((w*1000+r)) $lam $t 8 $o | tail -1)
    echo "$(date +%FT%T) w$w r$r $st lam $lam T0 $t it $it :: ${res#*: }" >> $D/runs/r3/log.txt
    if [ -f $o ]; then rust/target/release/tverberg check $o > ${o%.txt}.check
      if grep -q "(C) FAILS" <(sed -n '/^CURVE/,$p' ${o%.txt}.check); then cp $o ${o%.txt}.check $D/records/; echo "$(date +%FT%T) VIOLATOR $(grep -o 'cells [0-9]* |.*S^2 [0-9]*' ${o%.txt}.check | tail -1) : $o" >> $D/runs/records.txt; fi
    elif [ -f $o.end ]; then mv $o.end $D/seeds8/w${w}_r${r}_end.txt; fi
    ls $D/seeds8/*_end.txt 2>/dev/null | head -n -30 | xargs -r rm -f
  done; }
for w in $(seq 1 14); do worker $w & done; wait
