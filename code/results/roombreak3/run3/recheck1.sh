#!/bin/sh
# recheck1.sh LABEL POLYFILE BIN : exact recheck of one polygon of run 3 (room r13a) with both programs (format of recheck3.sh)
L=$1; f=$2; BIN=$3; D=results/roombreak3/run3; rf=results/roombreak2/r13a.poly
echo "RECHECK extra room $L, lowest named (chosen by hand): $(basename $f .poly), search value -"
$BIN/roombreak3 check $rf $f > $D/check_extra_$L.txt 2>&1
grep -E "simple|class test|rho\(M\)|door width|in the open door|inscribed squares|CARRIER|COUNT|VERDICT|^ROW\s[^n]" $D/check_extra_$L.txt | cut -c1-420
$BIN/rlarge check "$(head -1 $f)" extra_$L > $D/rlarge_extra_$L.txt 2>&1
grep -E "^inscribed|^inradius|^VERDICT|^\(R" $D/rlarge_extra_$L.txt
awk '/cyclic/ && /theta_f/ { n++; if ($0 ~ /theta_f [0-9.]+ \(LARGE\)/) f++; if ($0 ~ /theta_b [0-9.]+ \(LARGE\)/) b++ } END { printf "rlarge: cyclic %d, large forward %d, backward %d\n", n, f, b }' $D/rlarge_extra_$L.txt
grep -E "^Lf" $D/rlarge_extra_$L.txt
