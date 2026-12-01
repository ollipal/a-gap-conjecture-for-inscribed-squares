#!/bin/sh
# per room: number of chains and the ranges of the effort counters of RUN_end.txt
awk -F'\t' '$1=="END"{ split($3,t,"_"); r=t[1]; split($7,b," "); n[r]++; for(k=1;k<=5;k++){ i=(k==1)?2:(k==2)?4:(k==3)?8:(k==4)?11:13; x=b[i]+0; if(!((r,k) in lo)||x<lo[r,k])lo[r,k]=x; if(x>hi[r,k])hi[r,k]=x; sum[r,k]+=x } cm[r]+=b[16] }
END{ for(r in n) printf "%s: %d chains; proposals %d-%d; floating-point evaluations %d-%d; accepted moves (exact class test and rho witness) %d-%d; exact evaluations (checkpoints) %d-%d; reverts %d in all; cyclic-count mismatches %d\n", r, n[r], lo[r,1],hi[r,1], lo[r,2],hi[r,2], lo[r,3],hi[r,3], lo[r,4],hi[r,4], sum[r,5], cm[r] }' "$1" | sort
