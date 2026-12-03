#!/bin/bash
# one polygon: recompute the core (corecensus, as in the core note), then follow every door.
# Kept as a record of the census run. To rerun: build results/core/src/corecensus.rs and
# results/transfer/src/transfer.rs as small Cargo projects depending on code/rust (crate
# "doorways"), and set S to a work directory where corecensus is at $S/corebuild/target/release/
# and transfer at $S/transfer/target/release/ (and create $S/transfer/cores/). Run from anywhere.
S="${S:-$PWD/work}"
cd "$(dirname "$0")/../.."   # the code/ directory of this repository
name="$1"; id=$(echo "$name" | tr '/.' '__')
glo=$(grep -P "^\Q$name\E\t" results/jcensus/residual.list | head -1 | cut -f3)
out=$S/transfer/cores/$id
$S/corebuild/target/release/corecensus --gapj rust/target/release/gapj --file $name --glo $glo --secs 100 --out $out.core.poly --tmp $out.tmp.poly | grep "^ROW" > $out.row
grep -q CORE_GOOD $out.row || { echo "NOCORE $name" > $out.transfer.txt; exit 0; }
: > $out.transfer.txt
for i in 0 1 2 3; do
  $S/transfer/target/release/transfer --k $out.core.poly --door auto:$i --jref $name --name "$name door$i" --list 2>/dev/null | grep -v "^validation\|^PATH" >> $out.transfer.txt || break
done
