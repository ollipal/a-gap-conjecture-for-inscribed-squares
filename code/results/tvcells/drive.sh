#!/bin/bash
# 6-hour pool annealing: 14 workers; each picks a start from the pool (mostly the 6 smallest),
# runs `tverberg sa` (exact acceptance, exact re-verification of the result), and adds every
# violator it returns to the pool.  New overall records are checked with `tverberg check`.
cd "$(dirname "$0")/../.."  # the directory code/
D=results/tvcells; T=rust/target/release/tverberg; R=rust/target/release/tvrooms
END=$(( $(date +%s) + ${MINUTES:-30} * 60 ))
worker() {
  w=$1; r=${ROUND:-0}000
  while [ $(date +%s) -lt $END ]; do
    r=$((r+1)); seed=$(( w * 100000 + r ))
    if (( RANDOM % 10 < 8 )); then st=$(ls $D/pool | sort -t_ -k1.2 -n | head -6 | shuf -n1); else st=$(ls $D/pool | shuf -n1); fi
    it=$(shuf -n1 -e 300000 1000000 3000000); t0=$(shuf -n1 -e 0.5 1 2 4)
    out=$D/runs/w${w}_r${r}.txt
    lam=0; if (( w % 2 == 0 )); then lam=$(shuf -n1 -e 0.5 1 2); fi
    res=$(TV_LAMBDA=$lam TV_T0=$t0 $T sa $D/pool/$st cells $it $seed $out 2>/dev/null | grep '^SA')
    echo "$(date +%FT%T) w$w r$r start $st iters $it T0 $t0 lambda $lam :: $res" >> $D/runs/log.txt
    if [ -f $out ]; then
      n=$(grep -o 'cells [0-9]* perim' $out | head -1 | cut -d' ' -f2)
      best=$(ls $D/pool | sed 's/^n\([0-9]*\)_.*/\1/' | sort -n | head -1)
      cf=$($R canon $out | tail -1); case "$cf" in *VALIDATION*|"") echo "canon failed on $out" >> $D/runs/records.txt; h=$(date +%s%N);; *) h=$(echo "$cf" | md5sum | cut -c1-12);; esac
      if grep -qx "$h" $D/runs/hashes.txt 2>/dev/null; then rm -f $out; continue; fi
      echo "$h" >> $D/runs/hashes.txt
      mv $out $D/pool/n${n}_w${w}_r${r}.txt
      if [ "$n" -lt "$best" ]; then
        $T check $D/pool/n${n}_w${w}_r${r}.txt > $D/pool/n${n}_w${w}_r${r}.check
        cp $D/pool/n${n}_w${w}_r${r}.txt $D/pool/n${n}_w${w}_r${r}.check $D/records/
        echo "$(date +%FT%T) RECORD $n cells: pool/n${n}_w${w}_r${r}.txt ($(grep -c FAILS $D/pool/n${n}_w${w}_r${r}.check) FAILS lines in exact check)" >> $D/runs/records.txt
      fi
      # keep the pool small: at most 40 files
      ls $D/pool/*.txt | sort -t/ -k4 | awk -F'/n' '{print}' >/dev/null
      ls $D/pool/*.txt | sed 's#.*/n\([0-9]*\)_#\1 &#' | sort -n | awk 'NR>40{print $2}' | sed 's#^[0-9]* ##' | while read f; do rm -f "$f" "${f%.txt}.check"; done
    fi
  done
}
for w in $(seq 1 14); do worker $w & done
wait
echo "$(date +%FT%T) finished" >> $D/runs/records.txt
