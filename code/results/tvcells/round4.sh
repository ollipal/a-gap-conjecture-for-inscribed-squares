#!/bin/bash
# Round 4: odd workers: `tverberg sa` from the 227 (feasible walk, or weak penalty), long runs;
# even workers: `tvrooms anneal` strong penalty (lambda 20-100), floor i >= 8, from the 227
# and the i = 8 near misses.  Every violator is checked exactly and copied to records/.
cd "$(dirname "$0")/../.."  # the directory code/
D=results/tvcells; END=$(( $(date +%s) + ${MINUTES:-60} * 60 ))
worker() { w=$1; r=0
  while [ $(date +%s) -lt $END ]; do r=$((r+1)); o=$D/runs/r4/w${w}_r${r}.txt
    if (( w % 2 )); then
      lam=$(shuf -n1 -e 0 0 0.3 1); t=$(shuf -n1 -e 1 3 6); it=$(shuf -n1 -e 3000000 10000000)
      res=$(TV_LAMBDA=$lam TV_T0=$t rust/target/release/tverberg sa $D/records/n227_i9.txt cells $it $((w*1000+r)) $o | grep ^SA)
    else
      st=$(ls $D/records/n227_i9.txt $D/seeds8/shr_22_0*.txt $D/seeds8/end185.txt | shuf -n1)
      lam=$(shuf -n1 -e 20 50 100); t=$(shuf -n1 -e 5 20 50); it=$(shuf -n1 -e 2000000 5000000)
      res=$(rust/target/release/tvrooms anneal $st $it $((w*1000+r)) $lam $t 8 $o | tail -1); rm -f $o.end
    fi
    echo "$(date +%FT%T) w$w r$r lam $lam T0 $t it $it :: ${res#*: }" >> $D/runs/r4/log.txt
    if [ -f $o ]; then rust/target/release/tverberg check $o > ${o%.txt}.check
      n=$(sed -n '/^CURVE/,$p' ${o%.txt}.check | grep -o 'cells [0-9]*' | head -1 | cut -d' ' -f2)
      if sed -n '/^CURVE/,$p' ${o%.txt}.check | grep -q "(C) FAILS" && [ "$n" -lt 227 ]; then cp $o ${o%.txt}.check $D/records/; echo "$(date +%FT%T) RECORD $n: $o" >> $D/runs/records.txt; fi
    fi
  done; }
for w in $(seq 1 13); do worker $w & done; wait
echo "$(date +%FT%T) round 4 finished" >> $D/runs/records.txt
