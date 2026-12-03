#!/bin/bash
# exact certification (rectx sweep, R = rho_hi and rho_lo, aspects [1, 1.1]) of the search's best polygons; run from code/
for f in H1000_cap20_a1_best P100_cap5_a0_pareto4 P400_cap10_a05_best P100_cap5_a0_best; do
  /usr/bin/time -f "%e s" rust/target/release/rectx sweep results/nearsq/runs/$f.fam 1 1.1 1 > results/nearsq/cert_$f.txt 2>&1
done
