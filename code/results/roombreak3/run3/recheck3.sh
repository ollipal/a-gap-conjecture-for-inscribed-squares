#!/bin/sh
# recheck3.sh RUN BIN : run 3 (room r13a only).  For every door group (tags r13_w50*, r13_w20*, r13_w10*), the
# chain polygons with the lowest min(phi_f, phi_b) and the lowest max(phi_f, phi_b) among the LOWEST polygons of
# the END lines of RUN_end.txt are rechecked exactly: `roombreak3 check` (eps 1e-7) and, independently,
# `rlarge check`.  Same greps as run2/recheck.sh.  run from the directory code/.
RUN=$1; BIN=$2; D=results/roombreak3/run3; rf=results/roombreak2/r13a.poly
for room in r13_w50 r13_w20 r13_w10; do
  for kind in any both; do
    sel=$(awk -F'\t' -v room="$room" -v kind="$kind" '$1=="END" && index($3, room)==1 { split($5, a, " "); for (i=1;i<=30;i++){ if(a[i]=="phi_f")pf=a[i+1]; if(a[i]=="phi_b")pb=a[i+1] } v=(kind=="any")?((pf<pb)?pf:pb):((pf>pb)?pf:pb); if(best==""||v<best){best=v; o=$4; sub("objective ","",o); c=$2; sub("chain ","",c); who=$3"_"o"_c"c} } END{ if(best!="") print who, best }' $D/${RUN}_end.txt)
    [ -z "$sel" ] && continue
    who=${sel% *}; val=${sel#* }
    f=$D/${RUN}_${who}_best.poly
    echo "RECHECK $RUN room $room, lowest $kind ($( [ $kind = any ] && echo 'min of the two directions' || echo 'max of the two directions' )): $who, search value $val"
    $BIN/roombreak3 check $rf $f > $D/check_${RUN}_${room}_${kind}.txt 2>&1
    grep -E "simple|class test|rho\(M\)|door width|in the open door|inscribed squares|CARRIER|COUNT|VERDICT|^ROW\s[^n]" $D/check_${RUN}_${room}_${kind}.txt | cut -c1-420
    $BIN/rlarge check "$(head -1 $f)" ${RUN}_${who} > $D/rlarge_${RUN}_${room}_${kind}.txt 2>&1
    grep -E "^inscribed|^inradius|^VERDICT|^\(R" $D/rlarge_${RUN}_${room}_${kind}.txt
    awk '/cyclic/ && /theta_f/ { n++; if ($0 ~ /theta_f [0-9.]+ \(LARGE\)/) f++; if ($0 ~ /theta_b [0-9.]+ \(LARGE\)/) b++ } END { printf "rlarge: cyclic %d, large forward %d, backward %d\n", n, f, b }' $D/rlarge_${RUN}_${room}_${kind}.txt
    grep -E "^Lf" $D/rlarge_${RUN}_${room}_${kind}.txt | head -3
  done
done
