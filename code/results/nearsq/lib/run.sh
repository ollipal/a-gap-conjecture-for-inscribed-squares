#!/bin/bash
# certified k0(rho) sweeps of the library's S<rho polygons (rectx, exact); run from code/
for n in best_P300; do   # only this one was run (9 min per 13-gon); the full list was stopped for the thread budget
  /usr/bin/time -f "%e s" rust/target/release/rectx sweep results/nearsq/lib/$n.fam 1 2 1 > results/nearsq/lib/sweep_$n.txt 2>&1
done
