#!/bin/sh
# one line per room from the ROW lines of doors_*.txt (columns as in the header)
for f in "$@"; do
awk -F'\t' -v f="$f" '$1=="ROW" && $2!="name" { n++; if(nmin==""||$3<nmin)nmin=$3; if($3>nmax)nmax=$3; if(cmin==""||$6<cmin)cmin=$6; if($6>cmax)cmax=$6; if(bmin==""||$7<bmin)bmin=$7; if($7>bmax)bmax=$7; if($8>m4)m4=$8;
 if(fmin==""||$9<fmin)fmin=$9; if($9>fmax)fmax=$9; if(gmin==""||$10<gmin)gmin=$10; if($10>gmax)gmax=$10; p=($11<$12)?$11:$12; if($5>0)fam++; cls[$19]++; ver[$20]++; car[$15]++; has[$18]++;
 if($19=="in class" && (phi==""||p<phi)){phi=p; who=$2} if($19!="in class" && (pho==""||p<pho)){pho=p; whoo=$2} }
 $1=="SKIP"{sk++}
 END{ printf "%s: polygons %d (n %d-%d), skipped %d, with a sliding family %d; cyclic %d-%d; cyclic big %d-%d; big with 4 corners on M: max %d; large fwd %d-%d bwd %d-%d; lowest phi in class %s (%s); lowest phi outside class %s (%s)\n", f, n, nmin, nmax, sk, fam, cmin, cmax, bmin, bmax, m4, fmin, fmax, gmin, gmax, phi, who, pho, whoo;
 for(k in cls) printf "   class: %s: %d\n", k, cls[k]; for(k in ver) printf "   rho(P)-large cyclic square: %s: %d\n", k, ver[k]; for(k in car) printf "   carrier has %s corners on M: %d\n", k, car[k]; for(k in has) printf "   door contains the corner: %s: %d\n", k, has[k]; }' "$f"
done
