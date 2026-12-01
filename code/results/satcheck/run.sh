#!/bin/bash
# satcheck: (K-min) data for every arc from a rho-small labelling, then the search of the raised
# region (true saturation) and the data for Theorem 7.  One line KMIN and one line SAT per
# polygon and direction are appended to progress.txt; full reports in <name>_<dir>.txt.
cd "$(dirname "$0")/../.."   # the directory code/
R=results
O=$R/satcheck
for i in 0 1 2 12 7 8 9 11 3 4 5 6; do
  timeout 1500 rust/target/release/satcheck $R/ztrace/polys.txt $i --threads 3 --out $O > $O/log_polys_$i.txt 2>&1 || echo "TIMEOUT-OR-FAIL	polys.txt $i" >> $O/progress.txt
done
for i in 0 1 2 3 5 6 7 8; do
  timeout 1800 rust/target/release/satcheck $O/polys_extra.txt $i --threads 3 --out $O > $O/log_extra_$i.txt 2>&1 || echo "TIMEOUT-OR-FAIL	polys_extra.txt $i" >> $O/progress.txt
done
C=data/polygons.txt
for k in 0 2 3 4 5 6 7 8 9 10 11 13 14 15 16 18 19 26 27 28 29 30 31 32 47; do
  timeout 900 rust/target/release/satcheck $C $k --threads 3 --out $O > $O/log_coll_$k.txt 2>&1 || echo "TIMEOUT-OR-FAIL	collection $k" >> $O/progress.txt
done
# polygons with extreme ranges of scale, last
timeout 1800 rust/target/release/satcheck $O/polys_extra.txt 4 --threads 3 --out $O > $O/log_extra_4.txt 2>&1 || echo "TIMEOUT-OR-FAIL	polys_extra.txt 4 (H(1000))" >> $O/progress.txt
timeout 1800 rust/target/release/satcheck $R/ztrace/polys.txt 10 --threads 3 --out $O > $O/log_polys_10.txt 2>&1 || echo "TIMEOUT-OR-FAIL	polys.txt 10 (long-arm 16-gon)" >> $O/progress.txt
timeout 900 rust/target/release/satcheck $C 33 --threads 3 --out $O > $O/log_coll_33.txt 2>&1 || echo "TIMEOUT-OR-FAIL	collection 33" >> $O/progress.txt
timeout 900 rust/target/release/satcheck $C 34 --threads 3 --out $O > $O/log_coll_34.txt 2>&1 || echo "TIMEOUT-OR-FAIL	collection 34" >> $O/progress.txt
echo done > $O/DONE
