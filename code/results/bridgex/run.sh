#!/bin/bash
# bridgex over the list of the float scan (results/parity/polygons.txt and results/prove2/polygons_germs.txt),
# one process per polygon, 12 at a time, 90 minutes each.  run from the directory code/.
B=rust/target/release/bridgex
( for i in $(seq 0 142); do echo "parity $i results/parity/polygons.txt"; done
  for i in $(seq 0 36); do echo "germs $i results/prove2/polygons_germs.txt"; done ) |
xargs -P 12 -L 1 bash -c 'timeout 5400 '$B' "$2" "$1" > results/bridgex/raw/$0_$1.txt 2> results/bridgex/raw/$0_$1.err; echo "$0 $1 exit $?" >> results/bridgex/raw/exits.log'
