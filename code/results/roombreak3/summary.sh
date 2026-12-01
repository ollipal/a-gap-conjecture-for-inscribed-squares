#!/bin/sh
# one block per room from the ROW lines of doors_*.txt (columns as in the header line)
for f in "$@"; do
awk -F'\t' -v f="$f" '$1=="ROW" && $2!="name" { n++; if(nmin==""||$3<nmin)nmin=$3; if($3>nmax)nmax=$3; if(smin==""||$4<smin)smin=$4; if($4>smax)smax=$4; if(cmin==""||$6<cmin)cmin=$6; if($6>cmax)cmax=$6; if(bmin==""||$7<bmin)bmin=$7; if($7>bmax)bmax=$7; bu+=$8; if($9>m4)m4=$9;
 if(fmin==""||$10<fmin)fmin=$10; if($10>fmax)fmax=$10; if(gmin==""||$11<gmin)gmin=$11; if($11>gmax)gmax=$11; lu+=$12+$13; p=($14<$15)?$14:$15; if($5>0)fam++; cls[$21]++; ver[$22]++; car[$17]++; has[$20]++; if($7==1)one++; if($10==1&&$11==1)onel++;
 if(csmin==""||$16<csmin){csmin=$16; cswho=$2}
 if($21=="in class" && $20=="true" && (phi==""||p<phi)){phi=p; who=$2} if($21!="in class" && (pho==""||p<pho)){pho=p; whoo=$2} if($20!="true" && (phn==""||p<phn)){phn=p; whon=$2}
 k=$2; sub(/_x[0-9.]+/,"",k); sub(/_seg[0-9]+/,"",k); m=split(k,a,"_"); t=a[m]; if(!(t in ka)||p<ka[t])ka[t]=p }
 $1=="SKIP"{sk++}
 END{ printf "%s: polygons %d (n %d-%d), skipped %d, with a sliding family %d; squares %d-%d; cyclic %d-%d; cyclic big %d-%d (undecided comparisons %d); big with 4 corners on M: max %d; large fwd %d-%d bwd %d-%d (undecided comparisons %d); rows with exactly one cyclic big square %d; rows with exactly one large square each way %d\n", f, n, nmin, nmax, sk, fam, smin, smax, cmin, cmax, bmin, bmax, bu, m4, fmin, fmax, gmin, gmax, lu, one, onel;
 printf "   lowest phi (proved lower bound, min of the two directions), in class, door contains the corner: %s (%s)\n   lowest phi outside the class: %s (%s)\n   lowest phi, door not containing the corner: %s (%s)\n   smallest carrier side/rho: %s (%s)\n", phi, who, pho, whoo, phn, whon, csmin, cswho;
 for(k in cls) printf "   class: %s: %d\n", k, cls[k]; for(k in ver) printf "   rho(P)-large cyclic square both directions: %s: %d\n", k, ver[k]; for(k in car) printf "   carrier has %s corners on M: %d\n", k, car[k]; for(k in has) printf "   door contains the corner: %s: %d\n", k, has[k];
 printf "   lowest phi by attachment:"; for(k in ka) printf " %s %s;", k, ka[k]; printf "\n" }' "$f"
done
