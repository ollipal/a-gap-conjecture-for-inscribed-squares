#!/bin/sh
# mkjobs.sh SEED COPIES RUN [RUN ...] : for every room and objective (f, b, max) the COPIES lowest LOWEST polygons
# of the END lines of the given runs become starts.  run from the directory code/.
seed=$1; copies=$2; shift 2
D=results/roombreak3/run2
for pair in "b1:results/onesq/broken1.poly" "b2:results/onesq/broken2.poly" "b3:results/onesq/broken3.poly" "r13:results/roombreak2/r13a.poly" "p2:results/roombreak2/pent2.poly"; do room=${pair%%:*}; rf=${pair#*:}; for obj in f b max; do
 for run in "$@"; do awk -F'\t' -v run="$run" '$1=="END"{print run "\t" $0}' $D/${run}_end.txt; done | awk -F'\t' -v room="$room" -v obj="$obj" -v rf="$rf" -v D="$D" -v seed="$seed" -v copies="$copies" 'index($4, room"_")==1 { split($6, a, " "); for (i=1;i<=30;i++){ if(a[i]=="phi_f")pf=a[i+1]; if(a[i]=="phi_b")pb=a[i+1] } v=(obj=="f")?pf:(obj=="b")?pb:((pf>pb)?pf:pb); o=$5; sub("objective ","",o); c=$3; sub("chain ","",c); n++; val[n]=v; who[n]=$1"_"$4"_"o"_c"c } END{ for(r=1;r<=copies;r++){ best=""; for(i=1;i<=n;i++) if(!(i in used) && (best==""||val[i]<val[best])) best=i; if(best=="")break; used[best]=1; printf "%s_%s%d %s %s/%s_best.poly %s %d\n", room, toupper(substr(obj,1,1)), r, rf, D, who[best], obj, seed+r; } }'
done; done
