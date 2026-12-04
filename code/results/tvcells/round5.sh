#!/bin/bash
# Round 5: penalty descents (tverberg sa, lambda 0.3-2) from each i = 10 starting shape; every
# distinct violator (canonical form, 8 symmetries) kept in r5/keep; records (< 227) checked exactly.
cd "$(dirname "$0")/../.."  # the directory code/
D=results/tvcells; K=$D/runs/r5/keep; END=$(( $(date +%s) + ${MINUTES:-45} * 60 ))
worker() { w=$1; r=0
  while [ $(date +%s) -lt $END ]; do r=$((r+1)); o=$D/runs/r5/w${w}_r${r}.txt
    st=$(ls $D/runs/r5/s*.txt | shuf -n1); lam=$(shuf -n1 -e 0.3 0.5 1 2); t=$(shuf -n1 -e 1 2 4); it=$(shuf -n1 -e 1000000 3000000)
    res=$(TV_LAMBDA=$lam TV_T0=$t rust/target/release/tverberg sa $st cells $it $((w*1000+r+500000)) $o | grep ^SA)
    echo "$(date +%FT%T) w$w r$r $(basename $st) lam $lam T0 $t it $it :: ${res#*: }" >> $D/runs/r5/log.txt
    [ -f $o ] || continue
    cf=$(rust/target/release/tvrooms canon $o | tail -1); case "$cf" in *VALIDATION*|"") rm -f $o; continue;; esac
    h=$(echo "$cf" | md5sum | cut -c1-12); n=$(grep -o 'cells [0-9]* perim' $o | head -1 | cut -d' ' -f2)
    if ls $K/*_$h.txt >/dev/null 2>&1; then rm -f $o; continue; fi
    mv $o $K/n${n}_$h.txt
    if [ "$n" -lt 227 ]; then rust/target/release/tverberg check $K/n${n}_$h.txt > $K/n${n}_$h.check
      sed -n '/^CURVE/,$p' $K/n${n}_$h.check | grep -q "(C) FAILS" && { cp $K/n${n}_$h.* $D/records/; echo "$(date +%FT%T) RECORD $n: keep/n${n}_$h" >> $D/runs/records.txt; }
    fi
  done; }
for w in $(seq 1 14); do worker $w & done; wait
echo "$(date +%FT%T) round 5 finished" >> $D/runs/records.txt
