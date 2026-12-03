#!/bin/bash
# floating scan (proposal only) of the library polygons with S < rho_lo; run from code/
# usage: scan.sh LISTFILE   (list of .poly paths)
echo "# library scan: polygons of results/refined/library.txt with S < rho_lo (S, rho_lo from the library: PROVED);"
echo "# k0f - 1 and rho_f below: FLOATING POINT, UNCONFIRMED (nearsq eval)"
while read p; do
  n=$(echo $p | tr '/' '_' | sed 's/.poly$//')
  tr ';' '\n' < $p | grep , | awk -F, '{print "0 0 "$1" "$2}' > results/nearsq/lib/$n.fam
  rust/target/release/nearsq eval results/nearsq/lib/$n.fam 1 | grep ^EVAL
done < $1
