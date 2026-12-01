#!/bin/bash
# Runs slope on the polygon list, one process per polygon, 14 minutes each at most.
# SLOPE = path of the binary (default rust/target/release/slope); K = samples per stretch.
cd "$(dirname "$0")/../.."
B=${SLOPE:-rust/target/release/slope}
O=results/slope
run() { timeout 840 $B --k "$1" "${@:3}" --name "$2" > "$O/$2.txt" 2>&1 || echo "TIMEOUT or ERROR (exit $?)" >> "$O/$2.txt"; }
poly() { grep "^$1" results/depthg/polys.txt | cut -d'|' -f2; }
# ellipse-like convex 12-gon: regular 12-gon stretched to 2 x 1, turned by 0.1 rad, vertices moved by hand by up to 0.03 to remove the parallel edges (FLOAT proposal re-read as rationals)
E12="1.990008,0.199667;1.693574,0.577849;0.908724,0.818479;-0.129667,0.829776;-1.081351,0.618728;-1.753289,0.261896;-1.990008,-0.199667;-1.643574,-0.607849;-0.908724,-0.818479;0.079667,-0.829776;1.081351,-0.618728;1.793289,-0.221896"
run 48 ellipse12 "$E12" &
run 48 pent2 "2.15,0;5.45,0.01;5.545,1.4;3,2.2;2.045,1.5" &
run 48 hept1 "-3,-1;3,-1.1;3.7,-0.2;3.1,0.95;0.2,1.12;-3.2,0.9;-3.8,-0.1" &
run 32 P40 "$(poly 'P(40) published')" &
run 32 P171 "$(poly 'P(171) published')" &
run 32 P1000 "$(poly 'P(1000) published')" &
run 24 H135 "$(poly 'H(135) published')" &
run 24 H200 "$(poly 'H(200) published')" &
run 24 H1000 "$(poly 'H(1000) published')" &
run 16 cand_c1 --file results/reconnect/cand_c1.poly &
run 12 nonarrow_26b --file results/gap/nonarrow_26b.poly &
run 12 onesq_broken1 --file results/onesq/broken1.poly &
run 8 integer_41gon --file results/gap/descent_41.poly &
wait
grep -h "^SROW" $O/*.txt $O/spiral/*.txt | grep -v validation > $O/table.tsv
