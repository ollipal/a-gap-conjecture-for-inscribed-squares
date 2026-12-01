#!/bin/bash
# Runs rectpath on the polygon list, one process per polygon, 14 minutes each at most.
# RECTPATH = path of the binary (default rust/target/release/rectpath).
cd "$(dirname "$0")/../.."
B=${RECTPATH:-rust/target/release/rectpath}
O=results/rectpath
run() { timeout 840 $B "${@:2}" --name "$1" > "$O/$1.txt" 2>&1 || echo "TIMEOUT or ERROR (exit $?)" >> "$O/$1.txt"; }
near() { RECTPATH_NEAR=1 run "$@"; }   # only the thin chords of length <= 3 g are traced
timeout 840 $B validate > $O/validate.txt 2>&1 &
run integer_41gon --file results/gap/descent_41.poly &
near decimal_41gon --file results/gap/best_gap_41.poly &
run nonarrow_26b --file results/gap/nonarrow_26b.poly &
run nonarrow_25 --file results/gap/nonarrow_25.poly &
run H135 "$(grep '^H(135) published' results/depthg/polys.txt | cut -d'|' -f2)" &
run P40 "$(grep '^P(40) published' results/depthg/polys.txt | cut -d'|' -f2)" &
run cand_c1 --file results/reconnect/cand_c1.poly &
run cand_c3 --file results/reconnect/cand_c3.poly &
near best_badarc_59 --file results/badarc/best_badarc_59.poly &
near record_b3 --file results/depthg/record_b3.poly &
near greedy_best_r --file results/greedy/best_r.poly &
run onesq_broken1 --file results/onesq/broken1.poly &
run random_1_7 random 1 7 &
run random_2_9 random 2 9 &
run random_3_11 random 3 11 &
run random_4_8 random 4 8 &
run random_5_10 random 5 10 &
wait
grep -h "^ROW" $O/*.txt | grep -v validation > $O/table.tsv
